# A tournament weighting whose occupied vertices outrank unused capacity

## Original statement

Given a tournament, vertex capacities in $[0,1]$, and $0<L$ at most the total capacity, there is a probability weighting $p$ that satisfies $Lp(z)\leq f(z)$ everywhere. A vertex of positive weight has score at least that of every vertex with unused capacity.

## Source or original work

Ai, Shi and Yuster state the result and give its context in the cited edition.

## Definitions and assumptions

Vertex sets are finite, and weights and capacities are real-valued. The ordered tournament, capacity, and candidate conditions are those stated at the cited locator.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Subdivided acyclic digraphs have linear oriented Ramsey numbers

https://arxiv.org/pdf/2612.22807v1

File SHA-256: 484dcde89600e6d0ef464a5fce612385cf99e00fb916ecfb420e864c913d3c17

Section 2.2, Lemma 2.4

Let $f$ be a capacity function on $T$ and let $L>0$ be a real number such that $f(V)\geq L$. Then there exists a weighting $p\in\mathcal{P}(f,L)$ with the following property: if $x,y\in V$ satisfy $p(x)>0$ and $L\,p(y)<f(y)$, then $\sigma_{p}(x)\geq\sigma_{p}(y)$.
