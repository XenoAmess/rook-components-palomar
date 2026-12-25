# Connected Components of Rook Equivalence Graphs

Partial Lean formalization of [Jin Xu's preprint, v2](https://doi.org/10.5281/zenodo.25632121).
The problem concerns nonnegative root vectors of a prescribed multiset.
Exchanges are allowed exactly when both words obey the rise bound.

The main target Rook.components characterizes unrestricted reachability
by a quotient on adjacent pairs of values. Other targets include the
singleton cut, two forced positions, the width-four fixed-content sorting
argument, doubled-run classification, Johnson fibre sizes and adjacencies,
the least layout criterion, sorted slices, the classification of short
runs including adjacent interior twos, doubled-run weights
by coefficient extraction, and the component censuses for selected examples.

See [the statement index](targets.md) and Challenge.lean for exact scope.
The short-run orders include summation over all possible residual
contents. Run factorization includes the tuple bijection, component counts
and component orders. Consecutive singletons give trivial factors.
The source of Solution.lean consolidates the original proof modules and
subsequent proofs, replacing file imports with a module header and public section.
The Challenge contains statement placeholders for the comparison only.

Run lake build Solution with Lean 4.37.1. The dependency is bundled Std.
AI assistance included proof development. The proof code is MIT licensed.

## Second edition

This snapshot compares 167 declarations from the revised manuscript.
The [corresponding earlier proof tree](https://github.com/XenoAmess/rook-components-palomar/tree/8b89c115c2456b05c86035f1e4e34377307e8dfc)
has identical Lean files and comparator configuration. See the archive
on Zenodo for the full index across all comparisons.
