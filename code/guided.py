"""Guided generator: cross-entropy method over blow-up structures.

The generator is a product distribution over
  * template edges           P[i,j]  (Bernoulli)
  * clique flags             q[i]    (Bernoulli)
  * part sizes               log s_i ~ Normal(mu_i, sigma_i)
Each generation samples graphs, scores them by the relative margin (LHS-RHS)/(1+|LHS|+|RHS|),
moves the distribution towards the elite fraction, and polishes the best sample's sizes.
Targets: Table 1 rows ("t<row>") or corpus ids ("c<id>").
Usage: python3 guided.py SECONDS_PER_TARGET SEED OUT.json TARGET [TARGET ...]"""
import sys, json, time, numpy as np, multiprocessing as mp, csv
from scipy.sparse.csgraph import connected_components
sys.path.insert(0, '/home/claude/cj')
from bu import blowup_invariants, parse, margin
from table1 import margins as t1margins

SECS, SEED, OUT = float(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
TARGETS = sys.argv[4:]
INDEX = '/home/claude/corpus/x/preuves_spectrales/index_conjectures.csv'
NCAP, POP, ELITE, ALPHA = 5000, 256, 0.1, 0.3
import os; REG = json.load(open(os.environ['REGIME'])) if os.environ.get('REGIME') else {}
FORM = {}
if any(t.startswith('c') for t in TARGETS):
    want = {t[1:] for t in TARGETS if t.startswith('c')}
    for r in csv.DictReader(open(INDEX, encoding='utf-8')):
        if r['id'] in want: FORM[r['id']] = (r['enonce'], parse(r['formule_prefixe']))

def score(target, H, C, S):
    b = blowup_invariants(np.ascontiguousarray(H), C, S)
    if target[0] == 't': a, r = t1margins(b, int(target[1:]))
    else:
        with np.errstate(all='ignore'):
            a, L, R = margin(FORM[target[1:]][1], b)
            r = np.where(np.isfinite(a), a / (1 + np.abs(L) + np.abs(R)), -np.inf)
    if target in REG:                                       # counter-model guidance: steer to the model's (rad, diam) regime
        rr, dd = REG[target]; mis = np.abs(b['rad'] - rr) + np.abs(b['dia'] - dd)
        r = np.where(np.isfinite(r), r - 0.05 * mis, r)
        a = np.where(mis > 0, np.minimum(a, -1e-3), a)           # only regime-matching graphs may count as hits
    eq = np.abs(a) < 1e-9                                  # exact equality = trivial, skip
    return np.where(eq, -np.inf, a), np.where(eq, -np.inf, r)

def polish(rng, target, H, c, s, iters=40):
    a, r = score(target, H, c[None], s[None]); best = (a[0], r[0], c, s)
    for _ in range(iters):
        N, h = 32, len(s)
        S = np.repeat(best[3][None], N, 0).astype(float)
        m = rng.random((N, h)) < 0.4
        S = np.clip(np.rint(np.where(m, S * np.exp(rng.normal(0, .3, (N, h))) + rng.integers(-1, 2, (N, h)), S)), 1, None).astype(int)
        S[S.sum(1) > NCAP] = best[3]
        C = np.where(rng.random((N, h)) < 0.03, 1 - best[2], best[2])
        a, r = score(target, H, C, S); j = int(np.argmax(r))
        if r[j] > best[1]: best = (a[j], r[j], C[j], S[j])
    return best

def run(target):
    rng = np.random.default_rng(SEED * 7919 + hash(target) % 10007); t_end = time.time() + SECS
    best = dict(margin=-np.inf, rel=-np.inf); gens = 0; samples = 0
    while time.time() < t_end:
        h = int(rng.integers(4, 9))
        P = np.full((h, h), 0.5); q = np.full(h, 0.5); mu = np.full(h, 2.0); sg = np.full(h, 1.5)
        for g in range(60):
            if time.time() > t_end: break
            gens += 1
            U = rng.random((POP, h, h)); E = np.triu(U < P, 1); E = E | E.transpose(0, 2, 1)
            C = (rng.random((POP, h)) < q).astype(int)
            S = np.clip(np.rint(np.exp(mu + sg * rng.normal(size=(POP, h)))), 1, NCAP).astype(int)
            S[S.sum(1) > NCAP] = 1
            rel = np.full(POP, -np.inf); ab = np.full(POP, -np.inf)
            keys = {}
            for k in range(POP):
                if connected_components(E[k].astype(float), directed=False)[0] == 1:
                    keys.setdefault(E[k].tobytes(), []).append(k)
            for key, ks in keys.items():                    # one batched call per distinct template
                a, r = score(target, E[ks[0]].astype(float), C[ks], S[ks]); rel[ks] = r; ab[ks] = a
            samples += POP
            ok = np.isfinite(rel)
            if ok.sum() < 5: P = 0.7 * P + 0.3 * 0.6; continue    # push towards denser (connected) templates
            el = np.argsort(-np.where(ok, rel, -np.inf))[:max(5, int(ELITE * ok.sum()))]
            P = (1 - ALPHA) * P + ALPHA * E[el].mean(0); np.fill_diagonal(P, 0); P = np.clip(P, .02, .98)
            q = np.clip((1 - ALPHA) * q + ALPHA * C[el].mean(0), .02, .98)
            ls = np.log(S[el]); mu = (1 - ALPHA) * mu + ALPHA * ls.mean(0); sg = np.maximum(.15, (1 - ALPHA) * sg + ALPHA * ls.std(0))
            k = el[0]
            if rel[k] > best['rel'] - 0.05 or g % 10 == 0:
                a, r, c2, s2 = polish(rng, target, E[k].astype(float), C[k], S[k])
            else:
                a, r, c2, s2 = ab[k], rel[k], C[k], S[k]
            if r > best['rel']:
                best = dict(margin=float(a), rel=float(r), H=E[k].astype(int).tolist(), c=np.asarray(c2).tolist(), s=np.asarray(s2).tolist())
            if best['margin'] > 1e-6: break
        if best['margin'] > 1e-6: break
    best.update(target=target, gens=gens, samples=samples)
    return best

if __name__ == '__main__':
    with mp.get_context('fork').Pool(2) as P:
        res = P.map(run, TARGETS, chunksize=1)
    json.dump(res, open(OUT, 'w'))
    hits = [r for r in res if r['margin'] > 1e-6]
    print(f'{len(hits)} of {len(res)} targets refuted')
    for r in res:
        if r['margin'] > 1e-6 or r['target'][0] == 't':
            print(f"  {r['target']}: {'HIT' if r['margin'] > 1e-6 else 'holds'} best LHS-RHS={r['margin']:+.6f} rel={r['rel']:+.2e} n={sum(r.get('s', [0]))}")
