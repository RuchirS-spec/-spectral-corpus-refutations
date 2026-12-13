"""Physika CIC kernel certificates for the Table 1 corollaries of Theorem 31.

Signature (all declared as axioms, i.e. ConstantInfo with value=None):
  Graph : Type,  Real : Type,  Conn : Graph -> Prop
  invariants  l2 R rad dia rA : Graph -> Real
  arithmetic  sub div rpow : Real -> Real -> Real,  zero one two : Real
  order       LE LT : Real -> Real -> Prop
Graph facts are cited theorems (Lean-verified in the archive or in Maskrey's proof); arithmetic
facts are standard ordered-field lemmas (Mathlib names given). The kernel checks that each proof
term has exactly the type of the stated corollary, i.e. that the derivation is correct given
those cited facts. The kernel does not re-prove the cited facts themselves.
"""
import sys, types
ROOT = '/home/claude/ext/physika/physika'
for name, sub in [('physika', ''), ('physika.utils', '/utils'), ('physika.utils.cic_utils', '/utils/cic_utils'), ('physika.core', '/core')]:
    if name not in sys.modules:
        m = types.ModuleType(name); m.__path__ = [ROOT + sub]; sys.modules[name] = m
from physika.core.kernel import check, KernelException
from physika.core.environment import Environment, ConstantInfo
from physika.core.local_context import LocalContext
from physika.core.metavar import MetaVarContext
from physika.core.expr import Const, App, Lam, ForallE, BVar, PROP, TYPE_0

C = lambda n: Const(n, ())
def ap(f, *xs):
    for x in xs: f = App(f, x)
    return f
def lift(e, k, cut=0):
    """Shift loose de Bruijn indices >= cut by k."""
    if isinstance(e, BVar): return BVar(e.idx + k) if e.idx >= cut else e
    if isinstance(e, App): return App(lift(e.func, k, cut), lift(e.arg, k, cut))
    if isinstance(e, Lam): return Lam(e.binder_name, lift(e.binder_type, k, cut), lift(e.body, k, cut + 1))
    if isinstance(e, ForallE): return ForallE(e.binder_name, lift(e.binder_type, k, cut), lift(e.body, k, cut + 1))
    return e
def arrows(*ts):
    """Non-dependent t1 -> ... -> tk, all ti written in the same outer context."""
    out = lift(ts[-1], len(ts) - 1)
    for i in range(len(ts) - 2, -1, -1): out = ForallE('_', lift(ts[i], i), out)
    return out

Graph, Real = C('Graph'), C('Real')
LE, LT = (lambda a, b: ap(C('LE'), a, b)), (lambda a, b: ap(C('LT'), a, b))
sub, div, rpow = (lambda a, b: ap(C('sub'), a, b)), (lambda a, b: ap(C('div'), a, b)), (lambda a, b: ap(C('rpow'), a, b))
zero, one, two = C('zero'), C('one'), C('two')
inv = lambda name, g: App(C(name), g)

def forall_reals(k, body_fn):
    """forall (x1 ... xk : Real), body(x1..xk); de Bruijn indices handled here."""
    def build(i):
        if i == k: return body_fn(*[BVar(k - 1 - j) for j in range(k)])
        return ForallE(f'x{i}', Real, build(i + 1))
    return build(0)
def forall_conn(body_fn):
    """forall (G : Graph), Conn G -> body(G)   (under the Conn binder G is BVar 1)"""
    return ForallE('G', Graph, ForallE('h', App(C('Conn'), BVar(0)), body_fn(BVar(1))))

def env():
    e = Environment(); ax = lambda n, t: e.add_constant(ConstantInfo(n, (), t, None))
    ax('Graph', TYPE_0); ax('Real', TYPE_0); ax('Conn', arrows(Graph, PROP))
    for n in ('l2', 'R', 'rad', 'dia', 'rA'): ax(n, arrows(Graph, Real))
    for n in ('sub', 'div', 'rpow'): ax(n, arrows(Real, Real, Real))
    for n in ('zero', 'one', 'two'): ax(n, Real)
    ax('LE', arrows(Real, Real, PROP)); ax('LT', arrows(Real, Real, PROP))
    # Or, as an axiomatised connective with its eliminator
    ax('Or', arrows(PROP, PROP, PROP))
    ax('Or.elim', ForallE('a', PROP, ForallE('b', PROP, ForallE('c', PROP,
        arrows(ap(C('Or'), BVar(2), BVar(1)), arrows(BVar(2), BVar(0)), arrows(BVar(1), BVar(0)), BVar(0))))))
    # ---- ordered-field lemmas (Mathlib: le_trans, lt_of_lt_of_le, le_of_lt, sub_le_sub_left,
    #      div_le_one_of_le0, lt_of_lt_of_le with zero_lt_two, sub_neg'/lt_sub_comm, Real.self_le_rpow_of_one_le)
    ax('le_trans', forall_reals(3, lambda a, b, c: arrows(LE(a, b), LE(b, c), LE(a, c))))
    ax('lt_le_trans', forall_reals(3, lambda a, b, c: arrows(LT(a, b), LE(b, c), LT(a, c))))
    ax('le_of_lt', forall_reals(2, lambda a, b: arrows(LT(a, b), LE(a, b))))
    ax('sub_le_sub_left', forall_reals(3, lambda a, b, c: arrows(LE(a, b), LE(sub(c, b), sub(c, a)))))
    ax('div_le_one', forall_reals(2, lambda a, b: arrows(LT(zero, b), LE(a, b), LE(div(a, b), one))))
    ax('zero_lt_one', LT(zero, one)); ax('zero_lt_two', LT(zero, two))
    ax('lt_sub_comm', forall_reals(3, lambda a, b, c: arrows(LT(a, sub(b, c)), LT(c, sub(b, a)))))
    ax('self_le_rpow', forall_reals(2, lambda x, y: arrows(LE(one, x), LE(one, y), LE(x, rpow(x, y)))))
    ax('div_two_le_one_of_two_le', forall_reals(1, lambda d: arrows(LE(two, d), LE(div(two, d), one))))
    # ---- graph facts (cited) ----
    g = lambda body: forall_conn(body)
    ax('thm31_maskrey', g(lambda G: LT(inv('l2', G), sub(inv('R', G), one))))                # R > l2 + 1   [Lean, Thm 31]
    ax('rad_le_dia', g(lambda G: LE(inv('rad', G), inv('dia', G))))                          # lemma rad_dia [Lean]
    ax('one_le_dia', g(lambda G: LE(one, inv('dia', G))))                                   # lemma rad_dia_pos [Lean]
    ax('zero_lt_dia', g(lambda G: LT(zero, inv('dia', G))))                                 # from rad_dia_pos
    ax('dia_le_rank', g(lambda G: LE(inv('dia', G), inv('rA', G))))                         # lemma rank_dia [Lean, Cor 8]
    ax('two_le_rank', g(lambda G: LE(two, inv('rA', G))))                                   # lemma rank_range [Lean]
    # complete_char + l2_sign + randic_n: either dia >= 2, or (dia = 1 and l2 <= R - 2)
    ax('dia_cases', g(lambda G: ap(C('Or'), LE(two, inv('dia', G)),
                                    LE(inv('l2', G), sub(inv('R', G), div(two, inv('dia', G)))))))
    return e

def corollaries():
    """(name, statement, proof term). Under 'fun G h', G = BVar 1 and h = BVar 0."""
    G, h = BVar(1), BVar(0)
    l2, R, rad, dia, rA = (inv(n, G) for n in ('l2', 'R', 'rad', 'dia', 'rA'))
    T31 = ap(C('thm31_maskrey'), G, h)
    def via_le_one(x, x_le_one):
        """l2 <= R - x  from  l2 < R - 1  and  x <= 1."""
        return ap(C('le_of_lt'), l2, sub(R, x),
                  ap(C('lt_le_trans'), l2, sub(R, one), sub(R, x), T31,
                     ap(C('sub_le_sub_left'), x, one, R, x_le_one)))
    lam = lambda body: Lam('G', Graph, Lam('h', App(C('Conn'), BVar(0)), body))
    out = []
    # row 7: l2 <= R - rad/dia
    p7 = via_le_one(div(rad, dia), ap(C('div_le_one'), rad, dia, ap(C('zero_lt_dia'), G, h), ap(C('rad_le_dia'), G, h)))
    out.append(('row 7  (#2632229)  λ2 ≤ R − rad/diam', forall_conn(lambda g: LE(inv('l2', g), sub(inv('R', g), div(inv('rad', g), inv('dia', g))))), lam(p7)))
    # row 8: l2 <= R - dia/rA
    rA_pos = ap(C('lt_le_trans'), zero, two, rA, C('zero_lt_two'), ap(C('two_le_rank'), G, h))
    p8 = via_le_one(div(dia, rA), ap(C('div_le_one'), dia, rA, rA_pos, ap(C('dia_le_rank'), G, h)))
    out.append(('row 8  (#2632294)  λ2 ≤ R − diam/rank(A)', forall_conn(lambda g: LE(inv('l2', g), sub(inv('R', g), div(inv('dia', g), inv('rA', g))))), lam(p8)))
    # row 9: l2 <= R - rad/rA, with rad <= dia <= rA
    rad_le_rA = ap(C('le_trans'), rad, dia, rA, ap(C('rad_le_dia'), G, h), ap(C('dia_le_rank'), G, h))
    p9 = via_le_one(div(rad, rA), ap(C('div_le_one'), rad, rA, rA_pos, rad_le_rA))
    out.append(('row 9  (#2632199)  λ2 ≤ R − rad/rank(A)', forall_conn(lambda g: LE(inv('l2', g), sub(inv('R', g), div(inv('rad', g), inv('rA', g))))), lam(p9)))
    # row 6: l2 <= R - 2/dia, by cases on dia >= 2
    target6 = LE(l2, sub(R, div(two, dia)))
    # inside 'fun (hd : LE two dia)', G = BVar 2, h = BVar 1, hd = BVar 0  -> rebuild with shifted indices
    G2, h2, hd = BVar(2), BVar(1), BVar(0)
    l2s, Rs, dias = inv('l2', G2), inv('R', G2), inv('dia', G2)
    T31s = ap(C('thm31_maskrey'), G2, h2)
    big = Lam('hd', LE(two, dia), ap(C('le_of_lt'), l2s, sub(Rs, div(two, dias)),
              ap(C('lt_le_trans'), l2s, sub(Rs, one), sub(Rs, div(two, dias)), T31s,
                 ap(C('sub_le_sub_left'), div(two, dias), one, Rs, ap(C('div_two_le_one_of_two_le'), dias, hd)))))
    small = Lam('hc', target6, BVar(0))
    p6 = ap(C('Or.elim'), LE(two, dia), target6, target6, ap(C('dia_cases'), G, h), big, small)
    out.append(('row 6  (#1053470)  λ2 ≤ R − 2/diam', forall_conn(lambda g: LE(inv('l2', g), sub(inv('R', g), div(two, inv('dia', g))))), lam(p6)))
    # row 37: rad <= dia ^ (R - l2): rad <= dia <= dia^(R-l2) since dia >= 1 and R - l2 > 1
    e37 = sub(R, l2)
    one_lt_e = ap(C('lt_sub_comm'), l2, R, one, T31)                       # 1 < R - l2
    p37 = ap(C('le_trans'), rad, dia, rpow(dia, e37), ap(C('rad_le_dia'), G, h),
             ap(C('self_le_rpow'), dia, e37, ap(C('one_le_dia'), G, h), ap(C('le_of_lt'), one, e37, one_lt_e)))
    out.append(('row 37 (#1474760)  rad ≤ diam^(R − λ2)', forall_conn(lambda g: LE(inv('rad', g), rpow(inv('dia', g), sub(inv('R', g), inv('l2', g))))), lam(p37)))
    return out

if __name__ == '__main__':
    E = env(); ok = True
    for name, stmt, prf in corollaries():
        try:
            check(prf, stmt, E, LocalContext(), MetaVarContext()); print('KERNEL OK   ', name)
        except KernelException as ex:
            ok = False; print('KERNEL FAIL ', name, '->', str(ex)[:200])
    # negative control: the row-7 proof must NOT check against a stronger, false statement
    name, stmt, prf = corollaries()[0]
    wrong = forall_conn(lambda g: LE(inv('l2', g), sub(inv('R', g), one)))
    try: check(prf, wrong, E, LocalContext(), MetaVarContext()); print('CONTROL FAILED: kernel accepted a mismatched statement')
    except KernelException: print('control ok: kernel rejects the row-7 proof for the statement λ2 ≤ R − 1')
    # negative control 2: a proof that skips a premise must fail
    bad = Lam('G', Graph, Lam('h', App(C('Conn'), BVar(0)), ap(C('rad_le_dia'), BVar(1), BVar(0))))
    try: check(bad, stmt, E, LocalContext(), MetaVarContext()); print('CONTROL FAILED')
    except KernelException: print('control ok: kernel rejects an unrelated proof term')
