"""Evaluate every open conjecture on a random pool of blow-ups.
Usage: python3 sweep.py INDEX_CSV SEED OUT.pkl"""
import sys, pickle, time, numpy as np, multiprocessing as mp
sys.path.insert(0, '/home/claude/cj')
from bu import blowup_invariants, templates, load_open, margin

INDEX, SEED, OUT = sys.argv[1], int(sys.argv[2]), sys.argv[3]
rng = np.random.default_rng(SEED)
PER_H = {2: 10000, 3: 16000, 4: 24000, 5: 31000, 6: 34000, 7: 51000}

def make_pool():
    T = templates(7); pool = {}
    for h, total in PER_H.items():
        Th = [H for H in T if len(H) == h]; per = max(1, total // len(Th))
        parts = []
        for H in Th:
            c = rng.integers(0, 2, (per, h))
            s = np.exp(rng.uniform(0, np.log(300), (per, h))).astype(int)
            s[rng.random((per, h)) < 0.3] = 1
            b = blowup_invariants(H, c, s); b['H'] = np.repeat(H[None], per, 0); b['c'] = c; b['s'] = s
            parts.append(b)
        Tm = max(p['du'].shape[1] for p in parts)
        for p in parts:
            pad = Tm - p['du'].shape[1]
            if pad:
                for k in ('du', 'dv'): p[k] = np.pad(p[k], ((0, 0), (0, pad)), constant_values=np.nan)
        pool[h] = {k: np.concatenate([p[k] for p in parts]) for k in parts[0]}
    return pool

POOL = make_pool()
FORMS = load_open(INDEX)

def work(i):
    cid, txt, pre, f = FORMS[i]; best = (-np.inf, None, None, None)
    for h, b in POOL.items():
        d, L, R = margin(f, b)
        j = int(np.argmax(d))
        if d[j] > best[0]:
            best = (float(d[j]), h, j, float(d[j] / (1 + abs(L[j]) + abs(R[j]))))
    v, h, j, rel = best
    g = None if h is None else (POOL[h]['H'][j], POOL[h]['c'][j], POOL[h]['s'][j])
    return cid, txt, pre, v, rel, g

if __name__ == '__main__':
    t0 = time.time(); print('pool', sum(len(b['n']) for b in POOL.values()), 'graphs;', len(FORMS), 'open conjectures', flush=True)
    with mp.get_context('fork').Pool(2) as P:
        res = P.map(work, range(len(FORMS)), chunksize=50)
    pickle.dump(res, open(OUT, 'wb'))
    hits = [r for r in res if r[3] > 1e-6]
    print(f'done in {time.time()-t0:.0f}s; candidate refutations (margin > 1e-6): {len(hits)}')
    for r in sorted(hits, key=lambda r: -r[4])[:25]:
        print(f'  #{r[0]}  {r[1]}   LHS-RHS={r[3]:+.6g}  rel={r[4]:+.3g}  h={len(r[5][2])} sizes={r[5][2].tolist()} clique={r[5][1].tolist()}')
