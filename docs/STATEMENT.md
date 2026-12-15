# What the theorem says

The exported Lean theorem has type:

```lean
MelissenStatement.melissen_four_totalStrong_verified :
  MelissenStatement.MelissenFourTotalStrong
```

## Domain and objective

A triangle is the closed convex hull of three affinely independent points of the real Euclidean plane. A disc has strictly positive radius; its closed ball lies inside the triangle. Distinct discs may be tangent, but their open balls are disjoint. The objective for four discs is the sum of their areas, $\sum_i \pi r_i^2$.

For an ordered prefix $P$ of earlier placements, let $F(T,P)$ denote the discs which are contained in the triangle and have open interiors disjoint from each disc in $P$. (A prefix is an ordered list, not a prechosen set of centres.) A choice $d$ is step-maximal precisely when $d\in F(T,P)$ and $r(c)\le r(d)$ for **every** $c\in F(T,P)$. This compares with all feasible discs, not only discs tangent to sides or other discs. The rule does not choose a preferred centre when the maximum is tied.

## Three consequences

For every such triangle:

1. **Existence.** There is a sequence of four step-maximal choices.
2. **Optimality on all branches.** Every sequence of four step-maximal choices is a feasible packing and its area is at least that of every feasible four-disc packing.
3. **Continuation on all branches.** For each $0\le k<4$, every step-maximal prefix of length $k$ has at least one next step-maximal choice. Thus the previous consequence does not hide any dead-end tie branches.

The upper-bound dependency also handles nonnegative radii. The adapter only restricts that upper bound to positive-radius configurations for this statement; it does not turn a zero-radius disc into a greedy choice. The result is about the listed Euclidean assumptions, the sum of disc areas, and four discs only.

[Statement.lean](../Proof/Statement.lean) contains the definitions; [Audit.lean](../Audit.lean) verifies the result against separately written feasibility, maximality, and objective expressions. Contact patterns and corner chains are proof tools, not assumptions of the result.
