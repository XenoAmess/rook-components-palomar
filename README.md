# Connected Components of Rook Equivalence Graphs

Lean formalization of [Jin Xu's preprint, v2](https://doi.org/10.5281/zenodo.25632121).
The problem concerns nonnegative root vectors of a prescribed multiset.
Exchanges are allowed exactly when both words obey the rise bound.

This comparison covers run factorization, lower bounds in arbitrary width
and the mixed direct test, enumeration costs and the verification tables.
It also checks padding, the board-to-word map and least-index repairs.
The [previous comparison](https://github.com/XenoAmess/rook-components-palomar/tree/7115585f20dc2e056942ddf9d15af152fc9c6e12)
also covers the unrestricted reachability theorem, both short-run
classifications, doubled-run enumeration and component orders.

Theorem 12 is checked with explicit lists. Route records all arrivals after
the initial vertex. For any two fixed legal words of equal content,
Rook.Trace.exact_route characterizes an arbitrary list of layout arrivals
by the existence of a route between the prescribed words. Deleting precisely
the steps that stay in one layout gives the original list, including repeats.
The earlier statement Rook.lift alone only records reachability.
Rook.Tiles.unequal_five checks two weights in the full doubled run of
width five by specializing the preprint's formula in Theorem 8.

The last paragraph of Section 2 gives a polynomial bound for bounded
run mass. Rook.Runs.component_bits bounds the product in equation (5)
by n! and strictly below 2^(n*n+1). This bounds the binary storage of
the answer, independently of the enumeration cost Rook.Runs.job_bound.

See [the statement index](targets.md) and Challenge.lean for exact scope.
Run factorization includes the tuple bijection, component counts
and component orders. Consecutive singletons give trivial factors.
The finite census uses exact counts derived in Lean. It evaluates a
recurrence for layouts with their even multiplicities and checks spanning
lists and all cross-class edges for the five exceptional width-five profiles.
The comparisons concern mathematical results. The Python implementations
used for the original experiments are separate programs.
Foundation.lean and Solution.lean consolidate the original proof modules and
subsequent proofs, replacing file imports with a module header and public section.
The Challenge contains statement placeholders for the comparison only.

Run lake build Solution with Lean 4.37.1. The dependency is bundled Std.
AI assistance included proof development. The proof code is MIT licensed.

## Second edition

This snapshot compares 125 declarations from the revised manuscript.
The [corresponding earlier proof tree](https://github.com/XenoAmess/rook-components-palomar/tree/ab85212fe86edb6fdbb3af34d91a8c58358d6f2c)
has identical Lean files and comparator configuration. See the archive
on Zenodo for the full index across all comparisons.
