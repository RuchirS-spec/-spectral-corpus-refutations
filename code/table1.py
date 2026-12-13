"""Table 1 of arXiv:2611.03879 (conjectures that resist AI), rows 1-39 in the corpus language,
plus row 42 (CH). Each row: (lhs(b), rhs(b)) over the atom dict of bu.blowup_invariants."""
import numpy as np
sq, lg = np.sqrt, np.log
def mx_v(b, f):   return np.max(f(b['deg']), axis=1)
def mx_e(b, f):
    with np.errstate(all='ignore'): v = f(b['du'], b['dv'])
    return np.nanmax(np.where(np.isnan(b['du']), np.nan, v), axis=1)
tau = lambda b, d: d / (b['n'][:, None] - d)
ROWS = {
 1: lambda b: (b['rL'], b['R'] ** 2 - b['l2']),
 2: lambda b: (b['l2'], b['R'] - sq(2 / b['rad'])),
 3: lambda b: (b['l2'], b['R'] - sq(2) / b['rad']),
 4: lambda b: (b['rad'], 1 + sq(b['rA']) ** b['l2']),
 5: lambda b: (b['rad'], b['dia'] - lg(b['dia'] / b['R'])),
 6: lambda b: (b['l2'], b['R'] - 2 / b['dia']),
 7: lambda b: (b['l2'], b['R'] - b['rad'] / b['dia']),
 8: lambda b: (b['l2'], b['R'] - b['dia'] / b['rA']),
 9: lambda b: (b['l2'], b['R'] - b['rad'] / b['rA']),
 10: lambda b: (b['l1'], 2 * b['R'] - lg(b['rad'])),
 11: lambda b: (b['rad'], 1 + (b['R'] - lg(b['l1']))),
 12: lambda b: (b['rad'], b['R'] + 1 / b['mu1']),
 13: lambda b: (b['rad'], b['R'] + 1 / b['l1']),
 14: lambda b: (b['rad'], b['R'] + 2 / b['mu1']),
 15: lambda b: (b['rA'], b['R'] * (1 + sq(b['l1']))),
 16: lambda b: (b['rad'], b['R'] + b['R'] / b['rL']),
 17: lambda b: (b['rad'], sq(b['rA'] * b['R'])),
 18: lambda b: (b['rad'], b['R'] + b['R'] / b['rA']),
 19: lambda b: (b['rad'], b['R'] + b['rA'] / b['rL']),
 20: lambda b: (b['rad'], 2 + sq(b['R']) ** b['l2']),
 21: lambda b: (b['rad'], b['R'] + b['rL'] / b['rA']),
 22: lambda b: (b['dia'], 2 * b['R'] - lg(b['l1'])),
 23: lambda b: (b['rad'], b['R'] * b['rL'] ** 0.125),
 24: lambda b: (b['l2'], 2 ** sq(b['mu2'])),
 25: lambda b: (b['rad'], b['R'] + b['dia'] / b['rL']),
 26: lambda b: (b['rad'], b['R'] + b['dia'] / b['rA']),
 27: lambda b: (b['rad'], b['R'] + b['dia'] / b['l1']),
 28: lambda b: (b['rad'], mx_e(b, lambda u, v: b['R'][:, None] + 1 / sq(u * v))),
 29: lambda b: (b['l2'], mx_v(b, lambda d: b['R'][:, None] + lg(tau(b, d)))),
 30: lambda b: (b['rad'], mx_e(b, lambda u, v: b['R'][:, None] + sq(1 / sq(u * v)))),
 31: lambda b: (b['rad'], b['R'] + lg(sq(sq(b['R'])))),
 32: lambda b: (b['rad'], sq(b['R'] * (1 + b['R']))),
 33: lambda b: (b['rad'], mx_v(b, lambda d: b['R'][:, None] + 1 / d)),
 34: lambda b: (b['rad'], mx_v(b, lambda d: b['R'][:, None] - lg(sq(tau(b, d))))),
 35: lambda b: (b['rad'], mx_v(b, lambda d: b['R'][:, None] + 2 / d)),
 36: lambda b: (b['rad'], mx_v(b, lambda d: b['R'][:, None] + sq(sq(tau(b, d))))),
 37: lambda b: (b['rad'], b['dia'] ** (b['R'] - b['l2'])),
 38: lambda b: (b['rL'], b['l1'] ** (2 + b['rad'])),
 39: lambda b: (b['R'], b['l1'] ** (1 + b['rad'])),
 42: lambda b: (b['rad'] + sq(2) - 1.5, b['R']),          # CH, not in the corpus language
}
def margins(b, row):
    with np.errstate(all='ignore'):
        L, R = ROWS[row](b); L = np.broadcast_to(L, b['n'].shape); R = np.broadcast_to(R, b['n'].shape)
        ok = np.isfinite(L) & np.isfinite(R)
        return np.where(ok, L - R, -np.inf), np.where(ok, (L - R) / (1 + abs(L) + abs(R)), -np.inf)
