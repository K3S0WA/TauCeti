# WFS §5.1.3: primary-source formulation and acceptance boundary

Checked 2026-12-18T16:50Z. Active proof run `smxt8b2qm`: exactly two Kimi/200 steps/360 min,
member-local focused builds only. This is a source/design audit, not a result or a completed proof.

## Authoritative reading

- Current roadmap: `ModelCategoryTheory/WeakFactorizationSystems/README.md` lines 347–349:
  define double categories of coalgebras and of algebras of an AlgebraicWFS over the double category
  of commutative squares, with composition of vertical maps.
- GKR, *Lifting accessible model structures*, [official arXiv HTML](https://arxiv.org/html/1802.09889v1),
  §3.2 at `S3.SS2` and Proposition 4.2. The source's double categories have objects and horizontal
  arrows of `C`, full comonad coalgebras / monad algebras as vertical arrows, and compatible
  commutative squares as cells. They have genuine source/target/composition functors, not just an
  ordinary Eilenberg–Moore category.
- GKR Proposition 4.2 uses lifting operations, with composite lifts first obtained using the first
  factor and then the second, and an identity lifting structure obtained from the given map `u`.
  It explicitly warns not to confuse an `L`-map/`R`-map with the retract-closed class used in the
  underlying WFS. Associativity and unitality need proof rather than a merely existential closure.
- Local `TauCeti.StrictDoubleCategory.commutativeSquares C` has ordinary `C` for both edge
  categories and `PLift (CommSq ...)` cells. Its structure-forgetting consumer must be an actual
  `StrictDoubleFunctor` with object, horizontal-arrow, vertical-arrow and cell projections.

## Required proof responsibilities

1. Indexed vertical-arrow data with exact ordinary underlying map and all counit/coassoc (or
   unit/assoc) equations. Do not substitute only copointed/pointed structures, arbitrary retracts,
   or a chosen non-commuting diagonal lift.
2. A vertical category with actual unit and composition; proof of coalgebra/algebra identity,
   composition and associativity under the source operations. The full AWFS can be used but no
   additional `IsWeakFactorizationSystem`, local-presentability, accessibility, or cardinal is in scope.
3. Cells as ordinary compatible commutative squares, with both horizontal and vertical pasting and
   the strict interchange/identity compatibilities of `StrictDoubleCategory`. Any discussion of a
   transposed construction must establish the edge orientations rather than infer them from names.
4. Named strict-double-category values and structure-forgetting strict double functors to
   `commutativeSquares C`, with public field/underlying-arrow/structure computations and
   introduction/elimination of the meaning-carrying definitions. Keep public import/module boundaries
   honest and avoid `eqToHom`, `HEq`, `erw` or transport accumulations in the formulation.
5. Public nonvacuity on identity-left AWFS and the existing exposed Bool→PUnit arrow: left side
   cofree/first-factor vertical structure and identity composition; right side actual free algebra
   on that arrow with identity composition, underlying map evaluations, and a compatible square
   whose cell is forgotten correctly. Named generic values and ordinary-import consumers, not opaque
   existence alone. A standalone Eilenberg–Moore category, an `Arrow` category, or a Clov wrapper
   without square/cell and vertical composition is explicitly insufficient for `statement checked`.

The architecture leaves direct indexed carrier forms as an option to avoid endpoint transports;
it does not declare a definition complete merely because positional endpoint equalities are hidden
inside structure fields. Every composition law and cell equation remains an independently checked
mathematical obligation. Reports must give Q1–Q5, exact hashes, ordinary public API witnesses and
external axiom reports (only the standard three), or explicitly identify the remaining gap.

## Live work check

Worker claims in ModelCategoryTheory were [] at 2026-12-18T16:50Z. Open TauCeti search for double
categories of coalgebras returned zero with `incomplete_results:false`. Unresolved roadmap draft
PR #6357 is not an implementation claim and is not merged; previous reading of its actual review
recommended retaining the original WFS targets. No repository or GitHub escalation was initiated.

The previous completed work is §5.1.1 (full AWFS) and §5.1.2 (the retract-class WFS with named
realization). These do not discharge this section's double-category obligations. `smxt8b2qm` has
`coalgebra-double-category` and `algebra-double-category` as its two registered directions.
