# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Weakly admissible augmented bipartite graphs with unbounded two-edge counts

## Original statement

    For every natural number $K$, does there exist a weakly admissible augmented bipartite graph with dimensions $m\ge n\ge2$ and at least $K$ two-edges that violates the original admissibility conditions?

## Source or original work

    Liqun Qi, Chunfeng Cui, Yi Xu. A Weak Condition for Limited Augmented Zarankiewicz Numbers. Fourth arXiv version, 2026. Section Nine, Open Problem One, Infinite families with larger gaps, page thirty-two.

## Definitions and assumptions

    The row and column vertex sets are $[m]$ and $[n]$. A one-edge is a cell $(i,j)$. A two-edge consists of two distinct cells $(i,j)$ and $(k,\ell)$, called its halves. It is nondegenerate when $i\ne k$ and $j\ne\ell$. A cell is occupied if it is a one-edge or a half of a two-edge.
    
    Weak admissibility requires all of the following.
    
    - Simplicity. No half of a two-edge is a one-edge or a half of a different two-edge.
    - Condition $\mathrm{W1}$. The one-edge graph contains no $C_4$.
    - Condition $\mathrm{W2}$. The dependency graph has the nondegenerate two-edges as vertices. There is an arc from $e$ to a distinct two-edge $f$ in this graph if both opposite cells of $e$ are occupied and at least one is a half of $f$. The opposite cells of $e=((i,j),(k,\ell))$ are $(i,\ell)$ and $(k,j)$. Every directed cycle must have length two and consist of a complementary pair, whose halves are exactly each other's opposite cells.
    - Condition $\mathrm{W2}^{\prime}$. The two opposite cells of a nondegenerate two-edge cannot both be one-edges.
    - Condition $\mathrm{W3}$. For every vertex-disjoint pair consisting of a one-edge and a two-edge or of two two-edges, at least one cross cell is unoccupied. The cross cells pair a row of either edge with a column of the other.
    
    With the one-edge graph free of $C_4$ and simplicity in force, violation of the original conditions means at least one of the following occurs.
    
    - Original Condition Two. A nondegenerate two-edge has both its opposite cells occupied.
    - Original Condition Three. A two-edge $e$ and an occupied cell $(a,b)$ use disjoint row and column vertices, and all cells in row $a$ at the columns of $e$ and in column $b$ at the rows of $e$ are occupied.
