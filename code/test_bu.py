import sys, numpy as np, networkx as nx
sys.path.insert(0, '/home/claude/cj')
from bu import blowup_invariants, parse, margin, templates

def expand(H, c, s):
    h = len(s); parts = []; k = 0
    for i in range(h): parts.append(list(range(k, k + s[i]))); k += s[i]
    A = np.zeros((k, k))
    for i in range(h):
        if c[i]:
            for a in parts[i]:
                for b in parts[i]:
                    if a != b: A[a, b] = 1
        for j in range(h):
            if H[i, j]:
                for a in parts[i]:
                    for b in parts[j]: A[a, b] = 1
    return A

def full_invariants(A):
    """Direct re-implementation of graphs.invariants for one graph."""
    n = len(A); deg = A.sum(1); L = np.diag(deg) - A
    ea = np.linalg.eigvalsh(A); el = np.linalg.eigvalsh(L)
    D = nx.floyd_warshall_numpy(nx.from_numpy_array(A)); ecc = D.max(1)
    s, t = np.nonzero(A); du = deg[t]; dv = deg[s]
    return dict(n=np.array([n]), m=np.array([deg.sum() / 2]),
                rA=np.array([np.linalg.matrix_rank(A, tol=1e-8)]), rL=np.array([np.linalg.matrix_rank(L, tol=1e-8)]),
                l1=ea[-1:], l2=ea[-2:-1], mu1=el[-1:], mu2=el[-2:-1], sA=np.zeros(1), sL=np.array([deg.sum()]),
                R=np.array([(1 / np.sqrt(du * dv)).sum() / 2]), rad=np.array([ecc.min()]), dia=np.array([ecc.max()]),
                deg=deg[None], du=du[None].astype(float), dv=dv[None].astype(float))

rng = np.random.default_rng(0); T = templates(6); worst = 0
for trial in range(300):
    H = T[rng.integers(len(T))]; h = len(H)
    c = rng.integers(0, 2, (1, h)); s = rng.integers(1, 7, (1, h))
    b = blowup_invariants(H, c, s); f = full_invariants(expand(H, c[0], s[0]))
    for k in ['n', 'm', 'rA', 'rL', 'l1', 'l2', 'mu1', 'mu2', 'sL', 'R', 'rad', 'dia']:
        err = abs(float(np.ravel(b[k])[0]) - float(np.ravel(f[k])[0])); worst = max(worst, err)
        if err > 1e-7: print('MISMATCH', k, H.tolist(), c, s, b[k], f[k]); sys.exit(1)
    for k in ['deg']:
        assert abs(b[k].max() - f[k].max()) < 1e-9 and abs(b[k].min() - f[k].min()) < 1e-9
    # edge-type sets must match as multisets of (dv,du) pairs, ignoring multiplicity
    pe = {(round(x, 9), round(y, 9)) for x, y in zip(b['dv'][0], b['du'][0]) if not np.isnan(x)}
    pf = {(round(x, 9), round(y, 9)) for x, y in zip(f['dv'][0], f['du'][0])}
    assert pe == pf, (pe, pf)
    # a few formulas with binders
    for fs in ['<= max-v Adj temp v IndRand Adj', '<= max-v-u Adj * weight u v degree u sqrt large eigen Adj',
               '<= large-2 eigen laplac Adj + rank Adj dia Adj']:
        F = parse(fs); m1 = margin(F, b)[0][0]; m2 = margin(F, f)[0][0]
        assert (np.isinf(m1) and np.isinf(m2)) or abs(m1 - m2) < 1e-7, (fs, m1, m2)
print('300 random blow-ups: all invariants match full-matrix computation, worst error %.2e' % worst)

# published counterexample #710471 (Bakeas): P5 blow-up, independent parts 72,6,1,213,1, margin RHS-LHS = -0.008641689478144
H = nx.to_numpy_array(nx.path_graph(5)); F = parse('<= large-2 eigen Adj ^ rank Adj sqrt sqrt large eigen Adj')
b = blowup_invariants(H, np.zeros((1, 5)), np.array([[72, 6, 1, 213, 1]]))
print('#710471 LHS-RHS via quotients: %.12f (published +0.008641689478)' % margin(F, b)[0][0])
