# Table 1 of arXiv:2611.03879: five rows follow from Theorem 31, and rows 2–3 reduce to one sharp case

Table 1 of T. Cazenave, *Lemmas and Conjectures in Spectral Graph Theory* (v2) lists the
conjectures that "resist AI". In the corpus index (`index_conjectures.csv`, archive SHA-256
`1864d70e…`), all of the rows below are still marked `ouverte`.

Notation: G is connected with n ≥ 2 vertices. R is the Randić index, λ1 ≥ λ2 the two largest
adjacency eigenvalues, rad and diam the radius and diameter, rk(A) the rank of the adjacency matrix.

## Two results already in the report (both verified in Lean there)

- **Theorem 31** (Maskrey, #643): R > λ2 + 1 for every connected graph.
- **Corollary 8**: rk(A) ≥ diam. (A graph of diameter D has at least D + 1 distinct
  eigenvalues, at most one of which is 0.)

Also rad ≤ diam, and diam ≥ 1 because n ≥ 2.

## Five rows are corollaries

| Table 1 row | id | statement | proof |
|---|---|---|---|
| 6 | 1053470 | λ2 ≤ R − 2/diam | If diam ≥ 2, then 2/diam ≤ 1 < R − λ2. If diam = 1, then G = K_n with λ2 = −1 and R = n/2, so it holds for n ≥ 2. |
| 7 | 2632229 | λ2 ≤ R − rad/diam | rad/diam ≤ 1 < R − λ2. |
| 8 | 2632294 | λ2 ≤ R − diam/rk(A) | diam/rk(A) ≤ 1 by Corollary 8, and 1 < R − λ2. |
| 9 | 2632199 | λ2 ≤ R − rad/rk(A) | rad ≤ diam ≤ rk(A), and 1 < R − λ2. |
| 37 | 1474760 | rad ≤ diam^(R − λ2) | If diam = 1, both sides equal 1. If diam ≥ 2, the exponent is > 1, so the right side is > diam ≥ rad. |

## Rows 2 and 3 reduce to graphs with a dominating vertex

Row 2 (id 2632604) is λ2 ≤ R − √(2/rad), and row 3 (id 2632429) is λ2 ≤ R − √2/rad.
When rad ≥ 2, both subtracted terms are ≤ 1, so Theorem 31 settles both rows. When rad = 1, both
rows say the same thing:

> **Reduced statement.** If G has a dominating vertex, then R − λ2 ≥ √2.

**The constant √2 is sharp (numerically).** Take two copies of K_k joined by an edge, plus an apex
vertex adjacent to all 2k other vertices (n = 2k + 1). Then R − λ2 − √2 ≈ 1/k:

| k | n | R − λ2 | R − λ2 − √2 |
|---|---|---|---|
| 10 | 21 | 1.5064470 | +9.2e-2 |
| 100 | 201 | 1.4241200 | +9.9e-3 |
| 1,000 | 2,001 | 1.4152126 | +1.0e-3 |
| 10,000 | 20,001 | 1.4143136 | +1.0e-4 |
| 100,000 | 200,001 | 1.4142236 | +1.0e-5 |

These are exact quotient-matrix computations, checked against the explicit matrix at k = 10.
This mirrors Theorem 31, where the barbell gives inf (R − λ2) = 1. Adding an apex vertex moves the
infimum to √2.

**Search evidence.** Simulated annealing over generalized blow-ups with a forced dominating
vertex (`code/anneal.py`, `DOM=1`, up to 5,000 vertices, about 2.9 million evaluations per row) found
no counterexample. Its best graphs converge to the barbell-plus-apex family above.

So rows 2 and 3 appear to be true and tight. They would follow from the reduced statement, which
looks like the natural "apex" analogue of Theorem 31.

## The other rows

`code/anneal.py` was run on all 39 corpus rows of Table 1 and on CH (row 42), at 55 seconds per row
with templates of up to 80 vertices and up to 5,000 graph vertices. No counterexample was found.
The closest margins came from the same two-clique families, and their gaps shrink like 1/n.
