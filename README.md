# Counterexamples to 349 open conjectures in the Duhamel–Cazenave spectral graph corpus

The Duhamel–Cazenave corpus holds 305,755 machine-generated inequalities between spectral and metric
graph invariants (T. Cazenave, *Lemmas and Conjectures in Spectral Graph Theory*, arXiv:2611.03879).
In the authors' index used here, 12,940 are marked open (`ouverte`). This repository gives explicit
connected graphs that refute 349 of them. Each one was checked with the authors' own evaluator.

## Result

| | count |
|---|---|
| open conjectures in the index | 12,940 |
| refuted by the blow-up sweep | 357 |
| refuted after hill-climbing near misses | 3 |
| already in another public catalogue (Sulayman22S/gap-is-one) | 11 |
| **apparently new** | **349** |

All 349 are refuted by 13 distinct graphs with 372 to 3,000 vertices (`new_refutations.csv`, one row
per conjecture: statement, prefix formula, margin, the graph's blow-up description and graph6).

Most of them (345) bound λ2 by a function of rank(A), diam, rad, Randić and similar quantities.
They all fall to one observation: a blow-up of a fixed template with independent parts keeps
rank(A) at most the template size, while λ2 grows without bound. Four refutations fall outside
that family:

| id | inequality | n | LHS − RHS |
|---|---|---|---|
| 671641 | λ1 ≤ √2 · (rank(A) + Randić) | 769 | +14.17 |
| 681621 | λ1 ≤ (rank(A) + √Randić)² | 3000 | +258.6 |
| 2348128 | Randić ≤ λ1 + rank(A)^diam | 744 | +57.45 |
| 2348238 | Randić ≤ λ1 + diam^rank(A) | 573 | +27.15 |

## Proofs of 1,021 open conjectures

See [`PROOFS.md`](PROOFS.md). Adding the report's Theorem 31 (R > λ2 + 1, not in the archive's lemma
library) to the proved lemmas lets an SMT prover settle 1,021 open conjectures: 848 of them need
Theorem 31. 986 are confirmed by a second, independent solver (cvc5). Five are also certified as
proof terms by Physika's CIC kernel.

## Table 1 ("conjectures that resist AI")

See [`TABLE1_NOTE.md`](TABLE1_NOTE.md). Five rows of the report's Table 1 (ids 1053470, 2632229,
2632294, 2632199, 1474760) follow from the report's own Theorem 31 (R > λ2 + 1) and Corollary 8
(rk(A) ≥ diam). Rows 2 and 3 reduce to graphs with a dominating vertex, where the barbell-plus-apex
family shows that the constant √2 is sharp.

## Method

1. **Blow-up invariants from quotients.** Each vertex i of a connected template H (2–7 vertices, every
   connected graph from the graph atlas) becomes a part of s_i vertices, either a clique or an
   independent set. Adjacency and Laplacian spectra come from the h×h quotient matrix plus the
   twin eigenvalues (−1 or 0 for A, d_i+1 or d_i for L, each with multiplicity s_i − 1). Randić,
   rank, radius, diameter and the vertex/edge maxima follow in closed form. A 2,000-vertex graph
   therefore costs a 7×7 eigenproblem.
2. **Sweep.** 165,259 random blow-ups (part sizes log-uniform up to 300) were evaluated against all
   12,940 open formulas in 17 seconds on 2 CPU cores.
3. **Near misses.** The 4,491 conjectures within 2% (relative) of failing were hill-climbed over part
   sizes and clique flags, capped at 3,000 vertices.
4. **Rules.** These are the authors' rules from `prouveur/evalnum.py`. A conjecture is refuted when
   LHS − RHS > 1e-6, both sides are finite, and the graph is connected. Rank is numerical
   rank with tol 1e-8.

## Verification

- **Quotient formulas vs. brute force.** On 300 random blow-ups, every invariant matched the explicit
  matrix computation (worst error 4.6e-14). The code also reproduces the published margin of
  Bakeas's counterexample #710471 to 12 digits.
- **Every hit, independently.** Each graph was rebuilt as an explicit adjacency matrix. All invariants
  were recomputed from the full matrix (eigendecomposition, numpy rank, BFS distances), and the formula
  was scored with **the authors' own parser and evaluator** (`lang.parse`, `evalnum.score`).
  All 360 passed.
- **Exact rank.** rank(A) is the most fragile quantity, so for the four highlighted graphs it was
  recomputed mod a large prime. It agrees with numpy in every case. Every margin is at least 0.036,
  far above the 1e-6 tolerance.

## Also included

`code/mcs.cpp` is a nested Monte Carlo (NRPA) graph search for small counterexamples. It grows
graphs by attaching vertices, adding edges and cloning vertices, and skips trivial equality cases. It
rediscovers counterexamples to all five benchmark conjectures (Aouchiche, Hansen, Favaron et al.; all
known false) in 37 seconds or less each.

## Reproduce

```
python3 code/test_bu.py                                   # quotient formulas vs brute force
python3 code/sweep.py index_conjectures.csv 1 sweep1.pkl  # needs the authors' archive
python3 code/climb.py sweep1.pkl 0.02 520 climb1.pkl
python3 -I code/verify_bu.py sweep1.pkl <archive>/prouveur verified1.csv
python3 code/exact_rank.py verified1.csv 671641 2348128 2348238
```

The scripts import from `/home/claude/cj`; change that path in them to wherever `code/` lives.
The corpus archive belongs to its authors and is not redistributed here.
