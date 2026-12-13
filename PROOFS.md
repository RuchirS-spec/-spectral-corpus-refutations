# 1,021 open conjectures of the corpus follow from proved results

This file reports proofs of 1,021 conjectures marked open in the Duhamel–Cazenave corpus index. They
were derived with an SMT prover from the archive's proved lemmas plus Theorem 31 of the report.
986 of them were confirmed by a second, independent solver. Five of them were also certified as
proof terms in Physika's CIC kernel.

## Why they were still open

The archive's prover works from a library of 47 lemmas (`lemmes.csv`). Theorem 31 is #643,
R > λ2 + 1, proved by Maskrey and verified in Lean in the report. It was proved after the pipeline
ran, and it is **not in that library**. Adding it settles a large family of "λ2 ≤ R − …"
statements at once.

| | count |
|---|---|
| open conjectures in the index | 12,940 |
| inside the prover's fragment (+ − × ÷, √, constant powers; no log, no max-binders) | 1,972 |
| proved (z3: facts ∧ defined ∧ LHS > RHS is unsat) | 1,033 |
| … vacuous (undefined on every graph, e.g. division by √2² − 2 = 0), excluded | 12 |
| **proved and meaningful** | **1,021** |
| … that need Theorem 31 | 848 |
| … provable from the existing lemma library alone | 173 |
| **confirmed by cvc5 as well** (the other 35 timed out at 20 s; none came back sat) | **986** |

The full list is in `proved_open_conjectures.csv`, with id, statement, whether Theorem 31 is needed,
and both solvers' results.

## Fact base

The fact base contains only lemmas with status *théorème* in `lemmes.csv`, most of them verified in
Lean in the archive. It also contains Theorem 31 and integrality of n, m, δ, Δ, rank(A), rad and diam.
53 constraints in all (`code/prover.py`, function `facts`).

## Soundness checks

1. **Every fact holds on real graphs.** Each of 805 graphs (blow-ups, random graphs, trees) was
   checked against all 53 facts at once by z3, with a ±1e-7 tolerance on real invariants and exact
   integers. All were consistent.
2. **The prover proves no refuted conjecture.** On 6,000 random conjectures that the index marks
   refuted, it proved one, #1452675: rad ≤ rank(A) + rad/λ2. The index records a margin of 4.9e33
   for that refutation. This is a floating-point artifact: on that graph λ2 is 0, so the right side
   is undefined and the graph should not count. For non-complete graphs λ2 ≥ 0 and rank(A) ≥ diam ≥
   rad, so the statement holds wherever it is defined.
3. **No contradiction with known counterexamples.** None of the proved conjectures appears among our
   verified refutations, or among those claimed refuted in six public repositories.
4. **An independent solver agrees.** Every z3 problem was exported to SMT-LIB (`code/prover.py`)
   and re-solved with cvc5 (`code/cvc_check.py`). The result was 986 unsat, 35 timeouts, 0 sat.

## Kernel certificates in Physika's CIC (`code/cic_graph.py`)

Table 1 rows 6, 7, 8, 9 and 37 (ids 1053470, 2632229, 2632294, 2632199, 1474760) are encoded as
statements ∀ G, Conn G → … over an axiomatised signature: Graph, Real, the invariants, sub, div,
rpow, ≤, < and Or. Explicit proof terms for them are type-checked by the Physika CIC kernel
(`physika.core.kernel.check`).

- The cited graph facts are Theorem 31 and the lemmas rad_dia, rad_dia_pos, rank_dia and
  rank_range. They are axioms, each pointing to its Lean proof in the archive.
- The arithmetic steps are standard ordered-field lemmas, also axioms, each with a Mathlib
  counterpart.
- The kernel therefore certifies that each derivation is correct given the cited facts. It does
  not re-prove the cited facts.
- As negative controls, the kernel rejects a row-7 proof checked against a stronger, false
  statement, and rejects an unrelated proof term.

Reproduce with `python3 code/cic_graph.py`. This needs a clone of `deepforestsci/physika`; only the
`physika/core` kernel modules are loaded, and PyTorch is not needed.

## Guiding the generator

- **Skipping proved conjectures.** The 1,021 proved ones need no counterexample search.
- **Counter-models as targets.** For conjectures z3 cannot prove, it returns a profile of invariant
  values that satisfies all known facts but violates the conjecture. Steering the generator to the
  profile's (rad, diam) regime (`REGIME=… code/guided.py`) made no difference on 120 such
  conjectures: it came closer on 51 and further on 60. The profiles are mostly not realised by real
  graphs, which points to missing facts. Learning those facts from the generator's failures is the
  natural next step.
