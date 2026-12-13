"""Per-conjecture simulated annealing over generalized blow-ups.
State = (template H, clique flags c, part sizes s). Structural moves change H itself, so the
search reaches long path-like graphs (large rad/diam) as well as dense blow-ups.
Usage: python3 anneal.py SECONDS_PER_ROW SEED OUT.json ROW [ROW ...]"""
import sys, json, time, math, numpy as np, networkx as nx, multiprocessing as mp
from scipy.sparse.csgraph import connected_components
sys.path.insert(0, '/home/claude/cj')
from bu import blowup_invariants, templates
from table1 import margins

SECS, SEED, OUT = float(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
ROWLIST = [int(x) for x in sys.argv[4:]]
HMAX, NCAP, BATCH = 80, 5000, 24
import os; DOM = os.environ.get('DOM') == '1'
SMALL = templates(6)

def connected(H): return connected_components(H, directed=False)[0] == 1

def evaluate(row, H, C, S):
    if DOM:                                   # force a dominating vertex: append a universal singleton part
        h = len(H); H = np.pad(H, ((0, 1), (0, 1))); H[h, :h] = H[:h, h] = 1
        C = np.pad(C, ((0, 0), (0, 1))); S = np.pad(S, ((0, 0), (0, 1)), constant_values=1)
    b = blowup_invariants(np.ascontiguousarray(H), C, S); a, r = margins(b, row)
    eq = np.abs(a) < 1e-9                     # rule: exact-equality graphs are trivial, skip them
    return np.where(eq, -np.inf, a), np.where(eq, -np.inf, r)

def seeds(rng):
    out = []
    for _ in range(3):                                   # random small blow-ups
        H = SMALL[rng.integers(len(SMALL))]; h = len(H)
        out.append((H, rng.integers(0, 2, h), np.exp(rng.uniform(0, 4, h)).astype(int) + 1))
    for L in (8, 15, 30):                                # paths / caterpillars, all singletons
        H = nx.to_numpy_array(nx.path_graph(L)); out.append((H, np.zeros(L, int), np.ones(L, int)))
    L = 12; G = nx.path_graph(L)                         # caterpillar with fat ends
    H = nx.to_numpy_array(G); s = np.ones(L, int); s[0] = s[-1] = 20; c = np.zeros(L, int); c[0] = c[-1] = 1
    out.append((H, c, s))
    H = nx.to_numpy_array(nx.path_graph(4)); out.append((H, np.array([1, 0, 0, 1]), np.array([9, 1, 1, 9])))  # two K10 + edge
    return out

def struct_move(rng, H, c, s):
    H = H.copy(); c = c.copy(); s = s.copy(); h = len(H); k = rng.integers(5)
    if k == 0 and h < HMAX:                              # pendant vertex
        i = rng.integers(h); H = np.pad(H, ((0, 1), (0, 1))); H[i, h] = H[h, i] = 1
        c = np.append(c, rng.integers(2)); s = np.append(s, 1 if rng.random() < .7 else rng.integers(1, 20))
    elif k == 1 and h < HMAX:                            # subdivide an edge
        e = np.argwhere(np.triu(H));
        if len(e) == 0: return None
        i, j = e[rng.integers(len(e))]; H = np.pad(H, ((0, 1), (0, 1)))
        H[i, j] = H[j, i] = 0; H[i, h] = H[h, i] = H[j, h] = H[h, j] = 1
        c = np.append(c, 0); s = np.append(s, 1)
    elif k == 2:                                         # add template edge
        i, j = rng.integers(h, size=2)
        if i == j or H[i, j]: return None
        H[i, j] = H[j, i] = 1
    elif k == 3:                                         # remove template edge
        e = np.argwhere(np.triu(H))
        if len(e) == 0: return None
        i, j = e[rng.integers(len(e))]; H[i, j] = H[j, i] = 0
    else:                                                # delete a vertex
        if h <= 2: return None
        i = rng.integers(h); keep = np.arange(h) != i; H = H[keep][:, keep]; c = c[keep]; s = s[keep]
    if not connected(H) or s.sum() > NCAP: return None
    return H, c, s

def size_batch(rng, c, s):
    N, h = BATCH, len(s)
    S = np.repeat(s[None], N, 0).astype(float); C = np.repeat(c[None], N, 0)
    m = rng.random((N, h)) < min(1, 2 / h + .1)
    S = np.where(m, S * np.exp(rng.normal(0, .5, (N, h))) + rng.integers(-1, 2, (N, h)), S)
    S = np.clip(np.rint(S), 1, None).astype(int)
    C = np.where(rng.random((N, h)) < 1 / (2 * h), 1 - C, C)
    over = S.sum(1) > NCAP
    S[over] = np.maximum(1, (S[over] * (NCAP / S[over].sum(1))[:, None]).astype(int))
    return C, S

def run_row(row):
    rng = np.random.default_rng(SEED * 1000 + row); t_end = time.time() + SECS
    best = (-np.inf, -np.inf, None); evals = 0; restarts = 0
    while time.time() < t_end:
        for H, c, s in seeds(rng):
            if time.time() > t_end: break
            restarts += 1
            a, r = evaluate(row, H, c[None], s[None]); cur = r[0]; T = 0.02; t_seg = time.time() + SECS / 14
            while time.time() < min(t_seg, t_end):
                if rng.random() < 0.65:
                    C, S = size_batch(rng, c, s); a, r = evaluate(row, H, C, S); evals += BATCH
                    j = int(np.argmax(r)); cand = (H, C[j], S[j], a[j], r[j])
                else:
                    mv = struct_move(rng, H, c, s)
                    if mv is None: continue
                    a, r = evaluate(row, mv[0], mv[1][None], mv[2][None]); evals += 1
                    cand = (mv[0], mv[1], mv[2], a[0], r[0])
                if np.isfinite(cand[4]) and (cand[4] > cur or rng.random() < math.exp((cand[4] - cur) / T)):
                    H, c, s, cur = cand[0], cand[1], cand[2], cand[4]
                if cand[4] > best[1]:
                    best = (float(cand[3]), float(cand[4]), (cand[0].astype(int).tolist(), cand[1].tolist(), cand[2].tolist()))
                T = max(1e-5, T * 0.995)
                if best[0] > 1e-6: break
            if best[0] > 1e-6: break
        if best[0] > 1e-6: break
    return dict(row=row, margin=best[0], rel=best[1], evals=evals, restarts=restarts,
                H=best[2][0], c=best[2][1], s=best[2][2])

if __name__ == '__main__':
    with mp.get_context('fork').Pool(2) as P:
        res = P.map(run_row, ROWLIST, chunksize=1)
    json.dump(res, open(OUT, 'w'))
    for r in res:
        print(f"row {r['row']:2d}: {'HIT' if r['margin'] > 1e-6 else 'holds'}  best LHS-RHS={r['margin']:+.5f}  "
              f"template h={len(r['s'])} n={sum(r['s'])} evals={r['evals']}")
