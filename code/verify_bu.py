"""Verify sweep hits independently of the quotient shortcut and of my formula code:
explicit adjacency matrix -> full eigendecomposition, numpy rank (tol 1e-8), BFS distances ->
the authors' own parser (lang.parse) and evaluator (evalnum.ev).
Usage: python3 -I verify_bu.py SWEEP.pkl PROUVEUR_DIR OUT.csv"""
import sys, pickle, csv, numpy as np, networkx as nx
from scipy.sparse.csgraph import shortest_path
PKL, PROUVEUR, OUT = sys.argv[1:4]
sys.path.insert(0, PROUVEUR)
import lang, evalnum   # the authors' code (pure parser / evaluator, read before use)

def expand(H, c, s):
    lab = np.repeat(np.arange(len(s)), s)
    A = H[lab][:, lab] + ((lab[:, None] == lab[None, :]) & (c[lab][:, None] == 1))
    np.fill_diagonal(A, 0); return A.astype(float)

def full_invariants(A):
    n = len(A); deg = A.sum(1); L = np.diag(deg) - A
    ea = np.linalg.eigvalsh(A); el = np.linalg.eigvalsh(L)
    D = shortest_path(A, unweighted=True, directed=False); assert np.isfinite(D).all(), 'disconnected'
    ecc = D.max(1); s, t = np.nonzero(A); du, dv = deg[t], deg[s]
    one = lambda x: np.array([float(x)])
    return dict(n=one(n), m=one(deg.sum() / 2), rA=one(np.linalg.matrix_rank(A, tol=1e-8)),
                rL=one(np.linalg.matrix_rank(L, tol=1e-8)), l1=one(ea[-1]), l2=one(ea[-2]), mu1=one(el[-1]),
                mu2=one(el[-2]), sA=np.zeros(1), sL=one(deg.sum()), R=one((1 / np.sqrt(du * dv)).sum() / 2),
                rad=one(ecc.min()), dia=one(ecc.max()), Delta=one(deg.max()), delta=one(deg.min()),
                deg=deg[None], du=du[None].astype(float), dv=dv[None].astype(float))

res = [r for r in pickle.load(open(PKL, 'rb')) if r[3] > 1e-6]
cache = {}; rows = []; ok = 0
for cid, txt, pre, v, rel, (H, c, s) in res:
    key = (H.tobytes(), c.tobytes(), s.tobytes())
    if key not in cache:
        A = expand(H, c, s); cache[key] = (A, full_invariants(A))
    A, b = cache[key]
    sc, where, undef, tot = evalnum.score(lang.parse(pre), [('g', b)])
    good = undef == 0 and sc > evalnum.TOL and abs(sc - v) < 1e-6 * max(1, abs(v))
    ok += good
    G = nx.from_numpy_array(A)
    rows.append(dict(id=cid, statement=txt, prefix=pre, n=len(A), m=G.number_of_edges(),
                     margin_LHS_minus_RHS=f'{sc:.12g}', quotient_margin=f'{v:.12g}', verified=good,
                     template_edges=str([e for e in nx.from_numpy_array(H).edges()]),
                     part_sizes=str(s.tolist()), part_is_clique=str(c.tolist()),
                     graph6=nx.to_graph6_bytes(G, header=False).decode().strip()))
with open(OUT, 'w', newline='') as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
print(f'{len(res)} candidates, {len(cache)} distinct graphs, verified by the authors\' evaluator: {ok}')
