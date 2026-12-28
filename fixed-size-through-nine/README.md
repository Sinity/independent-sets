# Extending independent sets of a fixed size through maximum degree nine

**Sinity · 28 December 2026 · Research preprint**

[Paper (PDF)](fixed-size-through-nine.pdf) · [LaTeX](fixed-size-through-nine.tex) · [Programs](programs/) · [Lean, degree nine](../fixed-size-nine/lean/FixedNine/Main.lean) · [Lean, two degrees](../fixed-size/FixedSize/TwoDegrees.lean)

Take a finite graph in which, for every $d$, the number of vertices of degree $d$ is divisible by $d+1$. Compare it with the disjoint union of complete graphs that has the same degrees. Let $a_k$ and $b_k$ count their independent sets with $k$ vertices. [Davies, Sandhu and Tan](https://arxiv.org/pdf/2505.13396v2#page=6) call it plausible that

$$a_{k+1}b_k\ \ge\ a_kb_{k+1}\qquad\text{for every }k.$$

In words, a random independent $k$-set of the graph has on average at least as many one-vertex extensions. The *core* consists of the components that are not complete graphs. The paper proves the inequality for every $k$

- if the maximum degree is at most nine and the graph has at least 51,780 vertices, or its core at least 1,950 (Theorem 1.1),
- if all degrees in the core are between four and nine (Theorem 1.2),
- if only two degrees occur in the core and they are at most nine, or the larger closed neighbourhood is at most twice the smaller one (Theorem 1.3).

Below these sizes, cases with at least three different degrees remain open.

This paper replaces two earlier ones: [maximum degree eight](../fixed-size/), now in Theorems 1.3 and 1.5, and [maximum degree nine](../fixed-size-nine/), now Theorems 1.1 and 1.5. Their folders stay, since they contain the Lean proofs.

## What is proved in Lean

| Paper | Declaration in `FixedSize` | Scope |
| --- | --- | --- |
| Theorem 1.5: maximum degree nine with 54,189 vertices, 2,136 in the core, or $k\ge100$ without complete components | `fixed_size_nine`, `fixed_size_nine_of_noncomplete`, `fixed_size_nine_of_rank` | complete |
| Theorem 1.3 for closed degrees $s'\le2s$ | `two_degrees` | complete |
| Theorem 1.4, small $k$ | `fixed_size_of_small_rank`, `fixed_size_of_low_rank` | two smaller ranges |

**Written proofs with exact programs, not in Lean:** the better numbers of Theorem 1.1, Theorem 1.2, and Theorem 1.3 for $s'>2s$. The programs `local.py`, `insert.py` and `pairs.py` belong to these proofs. They use exact arithmetic and the Python standard library. `spot.py` is only a test.

Two separate AI sessions of the same model family read the proofs, repeated the finite parts with programs of their own and rebuilt the Lean files. They read the Lean statements, not every Lean proof line by line. There was no human review, and we make no claim of priority.

## Reproduce

From the root of the repository:

```sh
bash fixed-size-through-nine/replay.sh           # the programs, about a minute
lake exe cache get
bash fixed-size-through-nine/replay.sh --lean    # also the Lean proofs
```

To typeset the paper, run `pdflatex fixed-size-through-nine.tex` three times in this folder.

AI systems developed the arguments, programs, formal proofs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under [Apache 2.0](../LICENSE).
