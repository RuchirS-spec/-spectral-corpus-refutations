"""Hill-climb blow-up parameters for near-miss conjectures.
For each conjecture with -GAP < relative score <= 1e-6 after the sweep, start from its best
blow-up and from random templates, and repeatedly try batches of perturbed size/flag vectors.
Total vertices capped at NCAP so hits stay verifiable on the explicit graph.
Usage: python3 climb.py SWEEP.pkl GAP SECONDS OUT.pkl"""
import sys, pickle, time, numpy as np, multiprocessing as mp
sys.path.insert(0, '/home/claude/cj')
from bu import blowup_invariants, templates, parse, margin

PKL, GAP, SECS, OUT = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), sys.argv[4]
NCAP, BATCH = 3000, 256
res = pickle.load(open(PKL, 'rb'))
near = [r for r in res if -GAP < r[4] <= 1e-6 and r[5] is not None]
T = templates(7)

def relscore(f, H, c, s):
    b = blowup_invariants(H, c, s)
    d, L, R = margin(f, b)
    with np.errstate(all='ignore'):
        rel = np.where(np.isfinite(d), d / (1 + np.abs(L) + np.abs(R)), -np.inf)
    return d, rel

def perturb(rng, c, s):
    N, h = BATCH, len(s)
    S = np.repeat(s[None], N, 0).astype(float); C = np.repeat(c[None], N, 0)
    mask = rng.random((N, h)) < 0.5
    S = np.where(mask, S * np.exp(rng.normal(0, 0.4, (N, h))), S)
    S = np.where(rng.random((N, h)) < 0.05, 1, S)
    S = np.clip(np.rint(S), 1, None).astype(int)
    C = np.where(rng.random((N, h)) < 0.05, 1 - C, C)
    over = S.sum(1) > NCAP
    S[over] = np.maximum(1, (S[over] * (NCAP / S[over].sum(1))[:, None]).astype(int))
    return C, S

def work(k):
    cid, txt, pre, v, rel0, (H0, c0, s0) = near[k]
    f = parse(pre); rng = np.random.default_rng(k); deadline = time.time() + SECS / max(1, len(near)) * 2
    starts = [(H0, c0, s0)] + [(T[i], rng.integers(0, 2, len(T[i])), np.exp(rng.uniform(0, 5, len(T[i]))).astype(int) + 1)
                               for i in rng.integers(0, len(T), 3)]
    best = (v, rel0, H0, c0, s0)
    for H, c, s in starts:
        cur_rel = relscore(f, H, c[None], s[None])[1][0]
        for _ in range(60):
            if time.time() > deadline: break
            C, S = perturb(rng, c, s); d, rl = relscore(f, H, C, S); j = int(np.argmax(rl))
            if rl[j] > cur_rel: cur_rel, c, s = rl[j], C[j], S[j]
            if d[j] > 1e-6 and d[j] > best[0]: best = (float(d[j]), float(rl[j]), H, C[j], S[j])
            elif best[0] <= 1e-6 and rl[j] > best[1]: best = (float(d[j]), float(rl[j]), H, C[j], S[j])
        if best[0] > 1e-6: break
    return cid, txt, pre, best[0], best[1], (best[2], best[3], best[4])

if __name__ == '__main__':
    t0 = time.time(); print(len(near), 'near-miss conjectures', flush=True)
    with mp.get_context('fork').Pool(2) as P:
        out = P.map(work, range(len(near)), chunksize=4)
    pickle.dump(out, open(OUT, 'wb'))
    hits = [r for r in out if r[3] > 1e-6]
    print(f'{time.time()-t0:.0f}s: newly refuted {len(hits)} of {len(near)}')
    for r in hits[:30]: print(f'  #{r[0]} {r[1]}  LHS-RHS={r[3]:+.6g}  n={int(r[5][2].sum())}')
