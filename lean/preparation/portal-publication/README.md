# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Intermediate values of orientable total domination

## Original statement

    Let $G$ be a finite connected simple graph containing a cycle. For every integer $c$ satisfying $\operatorname{dom}_t(G)\le c\le\operatorname{DOM}_t(G)$, there exists a valid orientation $f$ of $G$ such that $\gamma_t(G^f)=c$.

## Source or original work

    Holley, Lai and Yue posed the conjecture in Orientable step domination in graphs. Anderson, Dravec, Johnston and Kuenzel reproduce it as Conjecture 3.1 in Section 3 on page 9 of Orientable total domination in graphs, arXiv 2311.16307v1. The definitions appear in Section 1.1 on pages 3 and 4.

## Definitions and assumptions

    An orientation $f$ assigns one of the two possible directions to every edge of $G$, producing the digraph $G^f$. The orientation is valid if every vertex has at least one in-neighbor. A subset $S\subseteq V(G)$ is a total dominating set of $G^f$ if every vertex of $G^f$, including each vertex in $S$, has an in-neighbor in $S$. The number $\gamma_t(G^f)$ is the minimum cardinality of such a set. The lower orientable total domination number $\operatorname{dom}_t(G)$ and the upper orientable total domination number $\operatorname{DOM}_t(G)$ are respectively the minimum and maximum of $\gamma_t(G^f)$ over the valid orientations of $G$.
