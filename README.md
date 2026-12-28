# Random independent sets: papers and Lean proofs

| Paper | Folder |
| --- | --- |
| *Fluctuations of random independent sets and matchings* ([PDF](fluctuations/fluctuations.pdf)) | [fluctuations](fluctuations/README.md) |
| *Extending independent sets of a fixed size through maximum degree nine* ([PDF](fixed-size-through-nine/fixed-size-through-nine.pdf)) | [fixed-size-through-nine](fixed-size-through-nine/README.md) |
| *Maximal independent sets in twin-free graphs* ([PDF](twin-free-graphs/twin-free-graphs.pdf)) | [twin-free-graphs](twin-free-graphs/README.md) |

*Fluctuations of random independent sets and matchings* replaces three earlier papers: the one below, [*Variance bounds for statistics of a random independent set*](statistics/README.md) and [*Score deficits of near-perfect matchings*](#score-deficits-of-near-perfect-matchings). Their files stay in place, and their Lean proofs are part of the new paper.

The other two papers also join earlier ones: the papers on maximum degree [eight](fixed-size/README.md) and [nine](fixed-size-nine/README.md), and those on [vertex covers](twin-free/README.md) and [small cliques](twin-free-cliques/README.md) in twin-free graphs. The earlier folders stay in place and contain the Lean proofs.

# A degree-sequence lower bound for hard-core variance

**Sinity · 27 December 2026 · Research preprint** · now Corollary 1.2 and Section 8 of [*Fluctuations of random independent sets and matchings*](fluctuations/README.md)

[Paper (PDF)](variance.pdf) · [LaTeX](variance.tex) · [Main theorem in Lean](IndependentSets/Variance.lean) · [Examples](check_examples.py)

The paper on independent sets of a [fixed size](fixed-size-through-nine/README.md) compares graphs with unions of complete graphs in another way. The paper on [twin-free graphs](twin-free-graphs/README.md) addresses two questions of Cambie and Wagner, and [Lean](twin-free/lean/Twin.lean) verifies the growth rate in Question 24.

How much must the size of a random independent set fluctuate? Give each vertex $v$ a nonnegative activity $x_v$. An independent set has probability proportional to the product of the activities of its vertices. The empty set has weight one. Write $s_v$ for the sum of the activities in the **closed** neighborhood of $v$.

$$
\operatorname{Var}|I|\ \ge\ \sum_{v\in V}\frac{x_v}{(1+s_v)^2}.
$$

Equality holds precisely when every connected component of the graph induced by the vertices of **positive** activity is complete. For common activity $\lambda>0$, the summand is $\lambda/(1+(d_v+1)\lambda)^2$.

On a three-vertex path at unit activity, all five independent sets are equally likely. The actual variance is $2/5$. Using the maximum degree gives $3/16$. Using the individual degrees raises the bound to $41/144$.

## The two largest sizes

For a nonempty graph, write $\alpha$ for its independence number and $i_k$ for its number of independent sets of size $k$. The paper also proves

$$
\frac{i_{\alpha-1}}{i_\alpha}\ \ge\ \sum_{v\in V}\frac1{(d_v+1)^2}.
$$

Equality again characterizes disjoint unions of complete graphs. The inequality follows by increasing the activity. Strictness needs a separate proof because a strict inequality can become equality in the limit. Proposition 8 also gives the weighted result.

## Proof map

| Question | Lean source |
| --- | --- |
| What is the theorem in terms of finite sums over independent sets? | [Variance](IndependentSets/Variance.lean), especially `variance_weighted` and `variance_common` |
| Which definitions and statements correspond to the paper? | [HardCoreVariance](IndependentSets/HardCoreVariance.lean) and [HardCoreTop](IndependentSets/HardCoreTop.lean) |
| What makes the variance argument work? | [Minimality](IndependentSets/Proof/Minimum.lean), [perturbing a path](IndependentSets/Proof/OpenPath.lean), [ordering](IndependentSets/Proof/Ordering.lean) and [assembly](IndependentSets/Proof/Assembly.lean) |
| How do the maximum degree and the mean enter? | [Maximum degree](IndependentSets/MaxDegree.lean) and [derivatives along an activity ray](IndependentSets/Ray.lean) |
| Where does equality for the two largest sizes come from? | [Top sizes](IndependentSets/Proof/TopSizes.lean) and [equality](IndependentSets/Proof/TopEquality.lean) |
| Which results are checked for axiom dependencies? | [Check.lean](Check.lean) |

Section 6 of the paper maps statements to declarations. Lean checks the inequalities, their stated equality cases, and the inequality for real vertex scores. The interpretations in terms of convexity and positive semidefinite matrices, and the numerical examples, are explained in the text. [Remainder](IndependentSets/Remainder.lean) records additional quantitative estimates with their own hypotheses.

## Reproduction

Use an elan installation with Lean 4.37.1. The Lake manifest pins Mathlib to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The first command downloads dependencies and the Mathlib cache.

```sh
lake exe cache get
lake env bash check.sh
python3 -I -B check_examples.py
```

The shell script compiles this repository's modules in order in a fresh temporary directory. It uses one Lean thread and fails on unexpected axiom reports. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. To use the library in Lean, run `lake build` and import `IndependentSets`. The Python script uses only the standard library. It checks the paper's examples exactly, exhausts the labelled five-vertex graphs for the top-size comparison, and performs additional numerical tests.

To typeset the paper, run `pdflatex -halt-on-error variance.tex` three times with a standard TeX Live installation.

## Prior work and provenance

[Davies, Sandhu and Tan](https://arxiv.org/pdf/2505.13396v2#page=5) suggested the common-activity degree-sequence bound in the discussion after Conjecture 1.6. [Zhang and Xu](https://arxiv.org/abs/2604.01717) proved the maximum-degree bound. The proof here adapts the minimal-counterexample method and uses the comparison of squares and the score argument from [OpenAI Codex and Cinna Davis](https://itsdavis.com/solved-conjectures/results/davies-kang-occupancy/) on the mean. Section 5 discusses their related weighted covariance bound.

The nine files under [Conjectures](Conjectures/DaviesKangOccupancy) come from [their Lean sources at 7321bdb](https://github.com/1337isnot1337/solved-conjectures/tree/7321bdbfad2d8114b73205d94ea99c337c31c0aa/lean/Conjectures/DaviesKangOccupancy). The port to Lean 4.37.1 makes two proof-only changes. `Scalar.lean` uses transitivity directly in the last contradiction and `SqLocal.lean` supplies the inequality between an empty set and a singleton. The [MIT notice](LICENSE.upstream) applies to that material and to the portions adapted from it.

AI systems developed the mathematical argument, formal proofs and text under Sinity's direction. This is a public preprint without independent human review. The original code is released under [Apache 2.0](LICENSE) and Sinity's original text under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Small cliques and distinct open neighbourhoods

This note is now Theorems 1.1 to 1.3 of [*Maximal independent sets in twin-free graphs*](twin-free-graphs/README.md).

[Preprint](twin-free-cliques/twin-free-cliques.pdf) · [LaTeX](twin-free-cliques/twin-free-cliques.tex) · [What Lean proves](twin-free-cliques/README.md) · [Finite checks](twin-free-cliques/check.py)

For triangle-free graphs without isolates or equal open neighbourhoods, the number of maximal independent sets is at least ⌈n/2⌉ + 1. Even-order equality forces bipartiteness. This proves both parts of Cambie and Wagner’s Conjecture 15. For Question 23 the paper gives the logarithmic order for graphs excluding a four-clique or a five-clique. The latter uses recent Ramsey bounds. The general sharpness statement is conditional.

[Lean](twin-free-cliques/Trace.lean) proves Conjecture 15 completely. For the four-clique case it proves both reductions, with two published estimates as [hypotheses](twin-free-cliques/README.md#what-lean-proves). The other results have written proofs. AI systems developed and checked all of this under Sinity’s direction. No human peer review. Run `python3 twin-free-cliques/check.py` for small examples and intermediate identities. Build the paper with three pdfLaTeX runs in its directory (TeX Live 2025).

## Score deficits of near-perfect matchings

This note is now Theorem 1.7 and Section 9 of [*Fluctuations of random independent sets and matchings*](fluctuations/README.md).

[Preprint](matching-scores/matching-scores.pdf) · [LaTeX](matching-scores/matching-scores.tex)

When all perfect matchings have the same score, a switch on a four-cycle gives a bound for the sum of squared deficits one edge below perfection. Its dependence on maximum degree is optimal up to a constant. The weighted high-activity limit in Section 1 applies more generally when the score is constant on maximum matchings.

AI systems developed and checked these written proofs under Sinity’s direction. No human peer review or Lean verification of this paper. Build with three pdfLaTeX runs in the paper directory using TeX Live 2025.
