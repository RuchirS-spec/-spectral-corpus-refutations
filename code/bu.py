"""Blow-up search over the open conjectures of the Duhamel-Cazenave corpus.

A blow-up of a connected template H (h vertices) replaces vertex i by a part of s_i vertices
that is a clique (c_i = 1) or an independent set (c_i = 0); parts i, j are completely joined
when ij is an edge of H. All invariants of the corpus are computed from h x h quotient
matrices plus the known twin eigenvalues, so a 2,000-vertex graph costs a 7x7 eigenproblem.

Semantics follow the authors' evaluator (prouveur/evalnum.py, graphs.py):
  refuted  <=>  LHS - RHS > 1e-6 with both sides finite, on a connected graph;
  l1, l2 / mu1, mu2 = two largest eigenvalues of A / L (with multiplicity);
  rank = numerical rank (tol 1e-8); tr(A) = 0, tr(L) = 2m; R = Randic index;
  max-v over vertices, max-v-u over directed edges (v = this endpoint, u = other endpoint).
"""
import csv, sys, math, itertools, pickle
import numpy as np, networkx as nx

TOL = 1e-6

# ------------------------------------------------------------------ formula parser
BIN = {'+', '-', '*', '/', '^'}; UN = {'log', 'sqrt'}
ATOM = {('rank', 'Adj'): 'rA', ('rank', 'laplac'): 'rL', ('large', 'Adj'): 'l1', ('large-2', 'Adj'): 'l2',
        ('large', 'laplac'): 'mu1', ('large-2', 'laplac'): 'mu2', ('sum', 'Adj'): 'sA', ('sum', 'laplac'): 'sL'}

def parse(s):
    t = s.split(); p = [0]
    def nxt(): p[0] += 1; return t[p[0] - 1]
    def mat():
        x = nxt()
        if x == 'Adj': return 'Adj'
        assert x == 'laplac' and nxt() == 'Adj'; return 'laplac'
    def ex():
        x = nxt()
        if x in BIN: return (x, ex(), ex())
        if x in UN: return (x, ex())
        if x in ('1', '2'): return ('c', float(x))
        if x == 'rank': return ('a', ATOM[('rank', mat())])
        if x in ('large', 'large-2', 'sum'): assert nxt() == 'eigen'; return ('a', ATOM[(x, mat())])
        if x in ('IndRand', 'rad', 'dia'): assert nxt() == 'Adj'; return ('a', {'IndRand': 'R'}.get(x, x))
        if x == 'max-v': assert nxt() == 'Adj'; return ('maxv', ex())
        if x == 'max-v-u': assert nxt() == 'Adj'; return ('maxe', ex())
        if x in ('degree', 'temp'):
            v = nxt(); return ('a', ('deg' if x == 'degree' else 'temp') + '_' + v)
        if x == 'weight': nxt(); nxt(); return ('a', 'w_uv')
        raise ValueError(x)
    assert nxt() == '<='
    a = ex(); b = ex(); assert p[0] == len(t); return a, b

def ev(e, b, ctx):
    k = e[0]
    if k == 'c': return np.float64(e[1])
    if k == 'a':
        a = e[1]
        if a in b: return b[a][:, None]
        if a == 'deg_v': return b['deg'] if ctx == 'v' else b['dv']
        if a == 'deg_u': return b['du']
        if a == 'temp_v':
            d = b['deg'] if ctx == 'v' else b['dv']; return d / (b['n'][:, None] - d)
        if a == 'temp_u': return b['du'] / (b['n'][:, None] - b['du'])
        if a == 'w_uv': return 1 / np.sqrt(b['du'] * b['dv'])
        raise KeyError(a)
    if k in ('maxv', 'maxe'):
        sub = ev(e[1], b, 'v' if k == 'maxv' else 'e')
        mask = ~np.isnan(b['deg'] if k == 'maxv' else b['du'])
        sub = np.broadcast_to(sub, mask.shape)
        bad = np.isnan(sub) & mask
        r = np.where(mask, sub, -np.inf).max(axis=1); r[bad.any(axis=1)] = np.nan
        return r[:, None]
    if k == 'log': return np.log(ev(e[1], b, ctx))
    if k == 'sqrt': return np.sqrt(ev(e[1], b, ctx))
    x, y = ev(e[1], b, ctx), ev(e[2], b, ctx)
    return {'+': np.add, '-': np.subtract, '*': np.multiply, '/': np.divide, '^': np.power}[k](x, y)

def margin(f, b):
    """LHS - RHS per graph, -inf where either side is undefined."""
    with np.errstate(all='ignore'):
        N = len(b['n'])
        L = np.broadcast_to(ev(f[0], b, None), (N, 1))[:, 0]
        R = np.broadcast_to(ev(f[1], b, None), (N, 1))[:, 0]
        ok = np.isfinite(L) & np.isfinite(R)
        return np.where(ok, L - R, -np.inf), L, R

# ------------------------------------------------------------------ blow-up invariants
def blowup_invariants(H, c, s):
    """H: (h,h) 0/1 template, c: (N,h) clique flags, s: (N,h) sizes >= 1. Returns atom dict."""
    H = H.astype(float); N, h = s.shape; s = s.astype(float); c = c.astype(float)
    n = s.sum(1)
    d = c * (s - 1) + s @ H                                    # vertex degree in part i
    m = (s * d).sum(1) / 2
    rt = np.sqrt(s)
    Q = H[None] * rt[:, :, None] * rt[:, None, :]
    idx = np.arange(h); Q[:, idx, idx] = c * (s - 1)
    q = np.linalg.eigvalsh(Q)                                  # ascending, (N,h)
    multi = s > 1
    # adjacency: twin eigenvalues -1 (clique parts) and 0 (independent parts), multiplicity s_i - 1
    l1 = q[:, -1]
    extra2 = np.full(N, -np.inf)
    extra2 = np.where((multi & (c == 0)).any(1), 0.0, np.where((multi & (c == 1)).any(1), -1.0, -np.inf))
    l2 = np.maximum(q[:, -2], extra2) if h >= 2 else extra2
    rA = (np.abs(q) > 1e-8).sum(1) + (c * (s - 1)).sum(1)
    # laplacian: quotient + twin eigenvalues d_i (independent) / d_i + 1 (clique), multiplicity s_i - 1
    QL = -Q.copy(); QL[:, idx, idx] = d - c * (s - 1)
    ql = np.linalg.eigvalsh(QL)
    tw = d + c                                                 # twin Laplacian eigenvalue of part i
    cand = [ql] + [np.where(s > 1, tw, -np.inf), np.where(s > 2, tw, -np.inf)]
    allL = np.sort(np.concatenate(cand, 1), 1)
    mu1, mu2 = allL[:, -1], allL[:, -2]
    rL = n - 1
    # Randic
    with np.errstate(divide='ignore', invalid='ignore'):
        Rin = np.where(s > 1, c * s * (s - 1) / 2 / d, 0).sum(1)
        iu = np.triu_indices(h, 1); mask = H[iu] > 0
        si, sj = s[:, iu[0][mask]], s[:, iu[1][mask]]; di, dj = d[:, iu[0][mask]], d[:, iu[1][mask]]
        R = Rin + (si * sj / np.sqrt(di * dj)).sum(1)
    # distances: template distances, intra-part distance 1 (clique) / 2 (independent), 0 if singleton
    from scipy.sparse.csgraph import shortest_path
    DH = shortest_path(np.ascontiguousarray(H), unweighted=True, directed=False)
    off = DH.copy(); np.fill_diagonal(off, 0); eo = off.max(1)
    intra = np.where(s > 1, np.where(c == 1, 1.0, 2.0), 0.0)
    ecc = np.maximum(eo[None, :], intra)
    rad, dia = ecc.min(1), ecc.max(1)
    # directed edge types: (this endpoint dv, other endpoint du)
    ed = list(zip(*np.nonzero(H)))
    dv = [d[:, i] for i, j in ed] + [np.where(s[:, i] > 1, d[:, i], np.nan) for i in range(h)]
    du = [d[:, j] for i, j in ed] + [np.where((s[:, i] > 1) & (c[:, i] == 1), d[:, i], np.nan) for i in range(h)]
    dv = np.stack(dv, 1); du = np.stack(du, 1)
    dv = np.where(np.isnan(du), np.nan, dv)                     # independent parts have no inner edges
    return dict(n=n, m=m, rA=rA, rL=rL, l1=l1, l2=l2, mu1=mu1, mu2=mu2, sA=np.zeros(N), sL=2 * m,
                R=R, rad=rad, dia=dia, deg=d, du=du, dv=dv)

def templates(hmax):
    out = []
    for G in nx.graph_atlas_g()[1:]:
        if 2 <= G.number_of_nodes() <= hmax and nx.is_connected(G):
            out.append(nx.to_numpy_array(G, nodelist=sorted(G.nodes())))
    return out

def load_open(path):
    rows = [r for r in csv.DictReader(open(path, encoding='utf-8')) if r['statut'] == 'ouverte']
    F = []
    for r in rows:
        try: F.append((int(r['id']), r['enonce'], r['formule_prefixe'], parse(r['formule_prefixe'])))
        except Exception as e: print('parse fail', r['id'], e, file=sys.stderr)
    return F
