"""Rank of the explicit adjacency matrix mod a large prime (a lower bound on the rational rank),
compared with numpy's numerical rank. Equality means rank(A) is certified."""
import sys, csv, numpy as np, networkx as nx
csv.field_size_limit(sys.maxsize)
P = 2147483629  # prime < 2^31
def rank_mod_p(A):
    M = (A.astype(np.int64) % P); n = len(M); r = 0
    for col in range(n):
        piv = np.nonzero(M[r:, col])[0]
        if len(piv) == 0: continue
        p = r + piv[0]; M[[r, p]] = M[[p, r]]
        inv = pow(int(M[r, col]), P - 2, P); M[r] = (M[r] * inv) % P
        rows = np.nonzero(M[:, col])[0]; rows = rows[rows != r]
        if len(rows): M[rows] = (M[rows] - (M[rows, col][:, None] * M[r][None, :]) % P) % P
        r += 1
        if r == n: break
    return r
want = set(sys.argv[2:])
for r in csv.DictReader(open(sys.argv[1])):
    if r['id'] not in want: continue
    A = nx.to_numpy_array(nx.from_graph6_bytes(r['graph6'].encode()))
    num = np.linalg.matrix_rank(A, tol=1e-8); ex = rank_mod_p(A)
    print(r['id'], 'n', len(A), 'numpy rank', num, 'rank mod p', ex, 'CERTIFIED' if num == ex else 'MISMATCH', flush=True)
