# Extending independent sets of a fixed size

**Sinity · 27 December 2026 · Research preprint**

[Paper (PDF)](fixed-size.pdf) · [LaTeX](fixed-size.tex) · [Scalar check](check_scalars.py) · [Exchange tests](check_exchange.py)

Let $a_k$ count the independent $k$-sets of a finite graph in which, for every $d$, the number of vertices of degree $d$ is divisible by $d+1$. Let $b_k$ count them in the disjoint union of complete graphs with the same degree sequence. [Davies, Sandhu and Tan](https://arxiv.org/pdf/2505.13396v2#page=6) call it plausible that

$$a_{k+1}b_k\ \ge\ a_kb_{k+1}\qquad\text{for every }k.$$

In words, a uniformly random independent $k$-set of the graph has on average at least as many one-vertex extensions as one of the union of complete graphs.

**Theorem.** This holds at every $k$ for all sufficiently large graphs of maximum degree at most eight. It also holds whenever the components that are not complete graphs have at least $5\cdot10^9$ vertices in total. The first threshold is not explicit. Small graphs and higher degrees remain open here.

## What is checked, and how

| Part | Evidence |
| --- | --- |
| The theorem | Written proof, no human review. It is not verified in a proof assistant. |
| Lemma 10, inequalities between rational functions | [check_scalars.py](check_scalars.py), 88,323 exact comparisons. This is part of the proof. |
| Exchanges, circuits and multiplicities | [check_exchange.py](check_exchange.py), exact tests on 260 random graphs. Not part of the proof. |

```sh
python3 -I -B check_scalars.py
python3 -I -B check_exchange.py
```

Both use only the Python standard library. The second takes about half a minute.

## Prior work and provenance

The question is due to Davies, Sandhu and Tan. The regular case follows from [Cutler and Radcliffe, Lemma 2.2](https://arxiv.org/pdf/1306.1803v1#page=4). One step uses the strict comparison of mean sizes proved by [OpenAI Codex and Cinna Davis](https://itsdavis.com/solved-conjectures/results/davies-kang-occupancy/). A search on 27 December 2026 found no earlier proof of the mixed-degree case, which is not a claim of priority.

AI systems developed the argument, programs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under [Apache 2.0](../LICENSE).
