# Variance bounds for statistics of a random independent set

**Sinity · 27 December 2026 · Research preprint**

> This paper is now part of [*Fluctuations of random independent sets and matchings*](../fluctuations/README.md). The open question on the critical ratio is answered there: it is 2. The files in this folder stay in place, and the new paper uses their Lean proofs.

[Paper (PDF)](statistics.pdf) · [LaTeX](statistics.tex) · Lean: [unit insertions](Statistics/Theorems.lean), [claw-free graphs](Statistics/ClawFree.lean) · [Exact examples](check_statistics.py)

Give each vertex $v$ of a finite graph an activity $x_v\ge0$. Draw an independent set $I$ with probability proportional to the product of its activities. Let $s_v$ be the sum of the activities in the closed neighborhood of $v$. The [main paper](../README.md) of this repository proves

$$\operatorname{Var}|I|\ \ge\ B=\sum_v\frac{x_v}{(1+s_v)^2}.$$

This companion asks which other functions of $I$ satisfy the bound.

## Results

1. **Every graph, unit insertions.** Suppose each vertex has a fixed direction in which inserting it always moves $f(I)$ by at least one. Then $\operatorname{Var}f(I)\ge B$. The function may be nonlinear and vector-valued. The paper finds all cases of equality, with zero activities allowed.
   - Example: sums of vertex scores $w_v$ with $|w_v|\ge1$ and any signs.
   - Example: the number of vertices that are in $I$ or have a neighbor in $I$.
2. **A diagonal below the covariance matrix.** On every graph some nonnegative diagonal matrix of trace $B$ lies below the covariance matrix of the indicators of $v\in I$.
3. **Insertions of different sizes $g_v$.** The bound $\sum_v x_vg_v^2/(1+s_v)^2$ holds for all real functions exactly when $G$ is a disjoint union of complete graphs. It holds for all sums of vertex scores exactly when $G$ has no induced claw $K_{1,3}$. In particular it holds for random matchings.

On the path with three vertices and unit activities, $B=41/144$. The size has variance $2/5$, the score $(1,-1,1)$ has variance $26/25$, and the number of covered vertices has variance $6/5$.

How unequal the scores may be on a general graph is open. The critical ratio of largest to smallest $w_v^2$ is between 1 and 2.

## What is checked, and how

| Statement in the paper | Lean, in namespace `HardCore` |
| --- | --- |
| Theorem 1, inequality and equality | `variance_statistic_lower_bound`, `variance_statistic_eq_iff` in [Theorems](Statistics/Theorems.lean) |
| Corollary 2, scores and covered vertices, with equality | `variance_score_unit_*`, `variance_covered_*` in [Theorems](Statistics/Theorems.lean) |
| Theorem 3, diagonal matrix | `covariance_diagonal_lower_bound` in [Matrix](Statistics/Matrix.lean) |
| Theorem 4(1), unions of complete graphs | `variance_unequal_iff` in [Unequal](Statistics/Unequal.lean) |
| Theorem 4(2), a claw breaks the bound | `claw_counterexample` in [Unequal](Statistics/Unequal.lean) |
| Theorem 4(2), exactly the claw-free graphs satisfy it | `clawFree_iff_variance`, `variance_clawFree_lower_bound` in [ClawFree](Statistics/ClawFree.lean) |
| Theorem 4(2), all cases of equality | `variance_clawFree_eq_iff` in [ClawFree](Statistics/ClawFree.lean) |
| The bound for random matchings | `variance_matching_lower_bound` in [Matching](Statistics/Matching.lean) |
| Proposition 5, a bound for all insertion sizes | `variance_insertion_lower_bound` in [Unequal](Statistics/Unequal.lean) |
| Proposition 6, unit insertions on part of the graph | `variance_local_lower_bound` in [LocalForm](Statistics/LocalForm.lean) |
| Proposition 13, the critical ratio is at most 2 | **Written proof only** |

The proof for claw-free graphs has three parts. [EvenCycle](Statistics/EvenCycle.lean) proves the bound on even cycles with activities that may vanish, which includes all paths. [Triangle](Statistics/Triangle.lean) treats every graph with a triangle, assuming the statement whenever some activity is zero. [Cyclic](Statistics/Cyclic.lean) reduces odd cycles to a cycle with one chord, which contains a triangle.

From the root of the repository:

```sh
lake exe cache get
lake env bash statistics/check.sh
python3 -I -B statistics/check_statistics.py
```

The shell script compiles these files and everything they import from this repository in a fresh temporary directory. It fails unless every listed statement depends exactly on the axioms `propext`, `Classical.choice` and `Quot.sound`. The Python script checks the examples and tests the statements on small graphs in exact rational arithmetic. It is not part of any proof. To use the library, run `lake build Statistics`.

## Provenance

The ordered comparison of squares and the test-function method are due to [OpenAI Codex and Cinna Davis](https://itsdavis.com/solved-conjectures/results/davies-kang-occupancy/). `Local.lean`, `Moves.lean` and `Induction.lean` adapt their Lean proofs and those of the main paper. `WeightedMoves.lean` extends the same moves to vertex weights. The [MIT notice](../LICENSE.upstream) applies to that material.

AI systems developed the arguments, formal proofs and text under Sinity's direction. There has been no independent human review, and we make no claim of priority. Original code is under [Apache 2.0](../LICENSE) and text under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
