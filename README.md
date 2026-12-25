# Connected Components of Rook Equivalence Graphs

Partial Lean formalization of [Jin Xu's preprint, v2](https://doi.org/10.5281/zenodo.25632121).
The problem concerns nonnegative root vectors of a prescribed multiset.
Exchanges are allowed exactly when both words obey the rise bound.

This comparison covers run factorization, lower bounds in arbitrary width
and the mixed direct test. The [previous comparison](https://github.com/XenoAmess/rook-components-palomar/tree/7115585f20dc2e056942ddf9d15af152fc9c6e12)
also covers the unrestricted reachability theorem, both short-run
classifications, doubled-run enumeration and component orders.

See [the statement index](targets.md) and Challenge.lean for exact scope.
Run factorization includes the tuple bijection, component counts
and component orders. Consecutive singletons give trivial factors.
Foundation.lean and Solution.lean consolidate the original proof modules and
subsequent proofs, replacing file imports with a module header and public section.
The Challenge contains statement placeholders for the comparison only.

Run lake build Solution with Lean 4.37.1. The dependency is bundled Std.
AI assistance included proof development. The proof code is MIT licensed.

## Second edition

This snapshot compares 61 declarations from the revised manuscript.
The [corresponding earlier proof tree](https://github.com/XenoAmess/rook-components-palomar/tree/0f55f7384a49f05de53f3d16eee0a9effb8c8e22)
has identical Lean files and comparator configuration. See the archive
on Zenodo for the full index across all comparisons.
