# Related work and scope

The comparison concerns theorem statements and the origins of the growth argument. No independent verification of the cited proofs is implied. The relevant combination here is the global edge expansion bound $1/L^3$, up to $n/10$ vertices of degree two, a set meeting all four-cycles and a simultaneous packing budget. Individual features have substantial precedents.

## Nostos and the Erdős-64 archive

The following links fix [revision 3d7dbb25](https://github.com/Prixkuri/Erdos-64/tree/3d7dbb25bd097990361d79d4498d298ed2d31fc8). The archive distinguishes written arguments from formal declarations.

- [N118](https://github.com/Prixkuri/Erdos-64/blob/3d7dbb25bd097990361d79d4498d298ed2d31fc8/docs/notes/eg64-even-cycle-lengths-in-expanders-with-deletions.en.md) already treats deficient vertices, deletions, prescribed orders and common powers. Its expansion constant is fixed, and the allowable fraction of deficient vertices depends on that constant. In its setting it gives a linear upper endpoint.
- [N404](https://github.com/Prixkuri/Erdos-64/blob/3d7dbb25bd097990361d79d4498d298ed2d31fc8/docs/notes/polynomial-expansion-cycles.zh.md) and [N413](https://github.com/Prixkuri/Erdos-64/blob/3d7dbb25bd097990361d79d4498d298ed2d31fc8/docs/notes/robust-expansion-lengths.zh.md) require minimum degree three and allow weaker vertex expansion. They give an even-length interval from $n^{0.18}$ to $n^{0.19}$, and N413 permits prescribed deletions. For a cubic graph in our class the external vertex expansion is at least $1/(3L^3)$, which eventually exceeds $n^{-1/100}$. The basic power-of-two conclusion in that subclass therefore overlaps directly.
- [N127](https://github.com/Prixkuri/Erdos-64/blob/3d7dbb25bd097990361d79d4498d298ed2d31fc8/docs/notes/eg64-expander-profile-cycles.en.md) considers expansion depending on the size of each set, with minimum degree three and additional short-cycle coverage in the interval theorem. Here the expansion bound uses the original order even on small sets.
- [N126](https://github.com/Prixkuri/Erdos-64/blob/3d7dbb25bd097990361d79d4498d298ed2d31fc8/docs/notes/eg64-expander-linear-exact-even-cycles.en.md) extends an adjustable path under fixed expansion and short-cycle coverage. N118 and N126 are precedents for keeping a large expanding graph available while growing a path.

## Other comparisons

- [RA fangtang, Theorem 1.4 and §6](https://hexagonmath.org/pdf/2612.04340v1#page=3) obtains every integer length in a range for a graph built by replacing each base vertex by a triangle, with a condition on link endpoints. Its path growth in the quotient motivated the question addressed here. We reserve an adjustable section, move both ends in the original graph and use the original edge boundary to pay for a second attempt. The conclusion concerns even lengths and requires no triangle replacement.
- [Friedman and Krivelevich, Cycle lengths in expanding graphs](https://arxiv.org/abs/1912.11011) give important background on expansion and approximate length control.

A different hypothesis alone does not establish novelty. In particular this comparison leaves open implications obtainable by combining or adapting earlier arguments.
