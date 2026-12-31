# State: relative unoriented bordism (TangentialBordism 2.5 and 3.3)

Main at 9a5cc9ccf8. The absolute groups are used from `claude/bordism-group` (100303362d). All statements are for
an arbitrary subset A of an arbitrary space X, and unoriented smooth compact Hausdorff manifolds in `Type u`.

## Definition

A relative cycle is a compact manifold M with boundary and a map (M, dM) -> (X, A). A relative bordism from s to t is
a compact manifold W with smooth boundary, a map W -> X, and a smooth embedding of the disjoint union of s.M and t.M
with codimension zero in dW, compatible with the maps, such that the rest of dW goes to A. This is the relation of
Conner-Floyd, Differentiable Periodic Maps, Chapter I, section 4, p. 10 (oriented) and section 8, p. 18 (unoriented),
where two cycles are bordant if their disjoint union bounds. The corner between the cycles and the free face is
rounded, so no manifolds with corners occur. Section 2.5 asks for the free face to go to A, for face intersections
and for map restrictions: `mapsTo_freeFace`, `freeFace_inter_range_incl` and the fields of the structure.

## Proved (branch, commit, based on: content)

- `claude/rel-bordism-basic` (911e01af2c; on origin/main): `RelBordismCycle`, `RelBordism`, free face, operations; `borderedModel n` (half-space, or a point model in dimension 0).
- `claude/collar-extend` (b65cc5121e; on origin/main): maps prescribed on a collar; push of a collar to the boundary; function with regular value 1 whose levels are collar slices.
- `claude/codim-zero-embedding` (96a79c7893; on origin/main): smooth embeddings of codimension zero: local diffeomorphism on the interior, extension of functions by zero and of homotopies by the identity.
- `claude/glue-regular-value` (53d073343b; on origin/main): functions with a regular value glue along a boundary diffeomorphism.
- `claude/sublevel-embedding` (86f9811359; on origin/main): the inclusion of a regular sublevel is a smooth embedding, also at the boundary.
- `claude/rel-bordism-sublevel` (102fd3a854; on rel-bordism-basic): a compact regular sublevel with two cycles in its level is a relative bordism.
- `claude/rel-bordism-cylinder` (e29df6c2fb; on rel-bordism-sublevel, collar-extend, codim-zero-embedding, glue-regular-value): homotopic cycles are relatively bordant; reflexivity.
- `claude/rel-bordism-end` (375ad8894a; on rel-bordism-cylinder): `GluingEnd`: function and map on one side of a gluing.
- `claude/rel-bordism-trans` (d104bf1c3c; on rel-bordism-end): gluing along a common end; `RelBordant` is an equivalence relation.
- `claude/rel-bordism-group` (7caf39b2a6; on rel-bordism-trans, bordism-group): `RelBordismGroup n X A`, abelian of exponent two; functor; homotopy invariance; `ofAbsolute`.
- `claude/rel-bordism-boundary` (f70f788192; on rel-bordism-group): the free face as a closed manifold or as a null-bordism; closing up a cycle with null-bordant boundary.
- `claude/rel-bordism-exact` (9aaeb55172; on rel-bordism-boundary): `boundary`, natural; long exact sequence of a pair; `(X, empty)`.
- `claude/rel-bordism-triple` (9ef8b064f8; on rel-bordism-exact): long exact sequence of a triple, natural connecting map.
- `claude/rel-bordism-cut` (f22adb091f; on rel-bordism-trans, sublevel-embedding): cutting cycles and bordisms along a regular level.
- `claude/rel-bordism-excision` (c26c672de7; on rel-bordism-exact, rel-bordism-cut): excision when the interiors of A and B cover X; removal of U with closure in the interior of A.
- `claude/rel-bordism-mayer-vietoris` (c2271392d3; on rel-bordism-excision): Mayer-Vietoris sequence, natural connecting map.
- `claude/rel-bordism-all` (dcc7aa5e59) is only a merge of the last branches, for checks.

## Method

Every bordism that would have a corner is cut out as a compact regular sublevel of a function on a manifold without
boundary (`RelBordism.nonempty_of_sublevel`).
- Cylinder: M lies in its double P, with a function beta >= 0 that is zero near M and a retraction rho to M; take
  tau^2 + beta <= 1 in P x R.
- Transitivity: glue only along the interior of the common end, with `BoundaryPushout`; on the collar the function is
  1 - alpha - 16 t^2, with alpha zero near the boundary of the end.
- Free face: a slightly larger regular sublevel in the closed manifold dW, and a push along the collar.
- Excision: a smooth function that is zero near the part outside the interior of B and large on the part outside the
  interior of A; cut at a regular value (Sard), and push the new boundary into A.

## Open, with ideas

- Compact support (3.3, "arbitrary disjoint unions and filtered CW continuity"), the next step. If X is a directed
  union of subspaces X_i such that every compact subset lies in some X_i (with the subspace topology), then the groups
  of (X, A) are the direct limit of those of (X_i, A cap X_i). Surjective: a cycle has compact image. Injective: a
  bordism W has compact image. Both need only `RelBordismCycle.map` and `RelBordism.map` with a lift of the map to a
  subspace. The CW case follows from the fact that a compact subset lies in a finite subcomplex. Disjoint unions: apply
  this to finite partial unions, and use excision or a decomposition into clopen parts for the finite case.
- Smallness (2.6) for pairs. The group of (X, A) is an extension of a subgroup of the group of A by a quotient of the
  group of X (`exact_ofAbsolute_boundary`), and in degree zero a quotient of that of X. Both are small by
  `claude/bordism-group-small`; so no new geometry is needed, only `Small` for a group with small kernel and range.
  Independence of the universe: compare the two exact sequences with the five lemma.
- Degree zero: the group of (X, A) is the quotient of that of X by the image of that of A; it has the path components
  of X that do not meet A as a basis over Z/2, once the absolute group in degree zero is computed.
- Tangential structures and orientations (2.5, last part, and signs in 3.3). The constructions use only open
  submanifolds, boundaries, regular sublevels and products with R, so a structure has to restrict along these. For
  orientations the outward normal at a level needs the boundary orientation of a regular sublevel. Mayer-Vietoris and
  the connecting maps then get signs.
- Relative cycles for triples as geometric objects, and collar homotopies as data of a witness (2.5): not defined. The
  sequence of a triple is derived from the pairs. Homotopies through maps of pairs give equal classes.
- Comparison with singular CW approximation for arbitrary pairs (3.3): weak homotopy invariance is not proved.
- Products and the module structure (3.2): need the corner of a product of two manifolds with boundary; the sublevel
  method applies with the functions beta of both factors.

## In formal-math-library/quantum-topology

`UnorientedCobordismGroup X n` for closed manifolds over X, and bordism categories. A search of its declarations for
relative bordism, relative cycles, excision for bordism and the bordism sequence of a pair had no result.
