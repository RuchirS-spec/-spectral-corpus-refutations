"""SMT prover over graph invariants (z3), with the archive's proved lemmas + Theorem 31.

For a corpus conjecture LHS <= RHS, asks z3 whether
    facts  AND  (both sides defined)  AND  LHS > RHS
is satisfiable over real-valued invariants.
  unsat   -> PROVED from the fact base (no graph can violate it)
  sat     -> a COUNTER-MODEL: invariant values consistent with every known fact that violate it
  unknown -> undecided
Fragment: + - * /, sqrt, ^ with constant exponent, constants. log, variable exponents and
max-v/max-v-u binders are outside the fragment and skipped.
Usage: python3 prover.py OUT.pkl TIMEOUT_MS [MAXN]"""
import sys, csv, pickle, time, multiprocessing as mp
import z3
sys.path.insert(0, '/home/claude/cj')
from bu import parse

INDEX = '/home/claude/corpus/x/preuves_spectrales/index_conjectures.csv'
V = ['n', 'm', 'dl', 'Dl', 'rA', 'l1', 'l2', 'mu1', 'mu2', 'R', 'rad', 'dia']
INTS = {'n', 'm', 'dl', 'Dl', 'rA', 'rad', 'dia'}
S2 = 2 ** 0.5

def facts(x, thm31=True):
    n, m, dl, Dl, rA, l1, l2, mu1, mu2, R, rad, dia = (x[k] for k in V)
    s2 = x['s2']                                             # s2 = sqrt(2)
    F = [s2 > 0, s2 * s2 == 2,
         n >= 2,                                                        # n_ge_2
         1 <= dl, dl <= Dl, Dl <= n - 1,                                # deg_range
         2 <= rA, rA <= n,                                              # rank_range
         rad >= 1, dia >= 1,                                            # rad_dia_pos
         m >= 1, R > 0, 0 <= mu2, mu2 <= mu1, l2 <= l1,                 # m_pos R_pos mu_nonneg l_order
         n - 1 <= m, 2 * m <= n * (n - 1),                              # m_bounds
         n * dl <= 2 * m, 2 * m <= n * Dl,                              # handshake
         rad <= dia, dia <= 2 * rad, dia <= n - 1, 2 * rad <= n,        # rad_dia dia_n rad_n
         Dl <= n - dia + 1,                                             # maxdeg_dia
         z3.If(dia == 1, z3.And(2 * m == n * (n - 1), dl == n - 1, Dl == n - 1, rad == 1, l2 == -1, l1 == n - 1),
               z3.And(dia >= 2, dl <= n - 2, l2 >= 0)),                 # complete_char + l2_sign
         z3.If(rad == 1, Dl == n - 1, z3.And(rad >= 2, Dl <= n - 2)),   # rad1_char
         rA >= dia, z3.Implies(dia >= 3, rA >= 4),                      # rank_dia
         2 * m <= rA * l1 * l1,                                         # rank_l1
         l1 * l1 + l2 * l2 <= 2 * m,                                    # trace_sq
         mu1 + mu2 <= 2 * m, (n - 1) * mu1 >= 2 * m,                    # lap_trace
         m <= R * Dl, R * dl <= m,                                      # randic_m
         2 * m <= n * l1, l1 <= Dl, l1 * l1 >= Dl,                      # l1_deg l1_sqrtD
         l1 * l1 <= 2 * m - n + 1,                                      # hong
         l2 < l1, l2 <= n / 2 - 1,                                      # l1_l2_strict powers_l2
         Dl + 1 <= mu1, mu1 <= n, mu1 <= 2 * Dl, (n - 1) * mu1 >= n * Dl,   # mu1_deg
         z3.If(n >= 3, z3.And(mu2 >= 1, mu2 >= dl), mu2 == 0),          # mu2_deg
         R * R >= n - 1, R <= n / 2,                                    # randic_n
         R >= dia / 2 + s2 - 1,                                         # yang_lu
         mu2 >= l2 + 1,                                                 # mined_1
         rad <= rA / 2 + 1,                                             # mined_5
         R >= 2 * l2 / 3 + s2,                                          # mined_9
         R >= l1 / 2 + 0.5]                                             # mined_15
    if thm31: F.append(R > l2 + 1)                                     # Theorem 31 (Maskrey, #643)
    return F

class Unsupported(Exception): pass

def tr(e, x, side):
    """Translate a parsed corpus expression to z3, adding definedness side-conditions."""
    k = e[0]
    if k == 'c': return z3.RealVal(e[1])
    if k == 'a':
        a = e[1]
        if a == 'rL': return x['n'] - 1
        if a == 'sL': return 2 * x['m']
        if a == 'sA': return z3.RealVal(0)
        if a in x: return x[a]
        raise Unsupported(a)
    if k in ('maxv', 'maxe', 'log'): raise Unsupported(k)
    if k == 'sqrt':
        a = tr(e[1], x, side); y = z3.FreshReal('sq'); side += [a >= 0, y >= 0, y * y == a]; return y
    a, b = tr(e[1], x, side), tr(e[2], x, side)
    if k == '+': return a + b
    if k == '-': return a - b
    if k == '*': return a * b
    if k == '/':
        q = z3.FreshReal('q'); side += [b != 0, q * b == a]; return q
    if k == '^':
        if e[2][0] == 'c':
            p = e[2][1]
            if p == 1: return a
            if p == 2: return a * a
        if e[1][0] == 'c' and e[2][0] == 'c': return z3.RealVal(e[1][1] ** e[2][1])
        raise Unsupported('pow')
    raise Unsupported(k)

def decide(f, thm31, timeout):
    x = {k: (z3.Int(k) if k in INTS else z3.Real(k)) for k in V}; x['s2'] = z3.Real('s2')
    xr = {k: (z3.ToReal(v) if k in INTS else v) for k, v in x.items()}
    side = []; L = tr(f[0], xr, side); R = tr(f[1], xr, side)
    s = z3.Solver(); s.set('timeout', timeout)
    s.add(*facts(xr, thm31)); s.add(*side); s.add(L > R)
    r = s.check()
    if r == z3.unsat: return 'proved', None
    if r == z3.sat:
        mdl = s.model()
        val = lambda v: float(mdl.eval(v, model_completion=True).as_fraction()) if z3.is_rational_value(mdl.eval(v, model_completion=True)) else float(mdl.eval(v, model_completion=True).approx(12).as_fraction())
        return 'model', {k: val(xr[k]) for k in V}
    return 'unknown', None

def work(item):
    cid, txt, pre, TO = item
    try: f = parse(pre)
    except Exception: return cid, txt, pre, 'parse', None, None
    try:
        st, mdl = decide(f, True, TO)
    except Unsupported: return cid, txt, pre, 'fragment', None, None
    except Exception as ex: return cid, txt, pre, 'error:' + str(ex)[:40], None, None
    base = None
    if st == 'proved':
        try: base = decide(f, False, TO)[0]
        except Exception: base = 'error'
    return cid, txt, pre, st, mdl, base

if __name__ == '__main__':
    OUT, TO = sys.argv[1], int(sys.argv[2]); MAXN = int(sys.argv[3]) if len(sys.argv) > 3 else None
    rows = [r for r in csv.DictReader(open(INDEX, encoding='utf-8')) if r['statut'] == 'ouverte']
    items = [(int(r['id']), r['enonce'], r['formule_prefixe'], TO) for r in rows][:MAXN]
    t0 = time.time()
    with mp.get_context('fork').Pool(2) as P: res = P.map(work, items, chunksize=20)
    pickle.dump(res, open(OUT, 'wb'))
    import collections
    print(f'{time.time()-t0:.0f}s', collections.Counter(r[3] for r in res).most_common())
    pr = [r for r in res if r[3] == 'proved']
    print('proved:', len(pr), '| of which NOT provable without Theorem 31:', sum(r[5] != 'proved' for r in pr))
