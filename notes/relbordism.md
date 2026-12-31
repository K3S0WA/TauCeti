# State: relative unoriented bordism (TangentialBordism 2.5 and 3.3)

Main at 9a5cc9ccf8. The absolute groups are used from `claude/bordism-group` (100303362d). All statements are for
an arbitrary subset A of an arbitrary space X, and unoriented smooth compact Hausdorff manifolds in `Type u`.

## Definition

A relative cycle is a compact manifold M with boundary and a map (M, dM) -> (X, A). A relative bordism from s to t is
a compact manifold W with smooth boundary, a map W -> X, and a smooth embedding of the disjoint union of s.M and t.M
with codimension zero in dW, compatible with the maps, such that the rest of dW goes to A. This is the relation of
Conner-Floyd, Differentiable Periodic Maps, Chapter I, section 4, p. 10 (oriented) and section 8, p. 18 (unoriented),
where two cycles are bordant if their disjoint union bounds. The corner between the cycles and the free face is
rounded, so no manifolds with corners occur. The conventions of the roadmap ask for collars along every face and
compatible corner intersections; a comparison with bordisms with corners is not proved. Section 2.5 asks for the free face to go to A, for face intersections
and for map restrictions: `mapsTo_freeFace`, `freeFace_inter_range_incl` and the fields of the structure.

## Proved (branch, commit, based on: content)

- `claude/rel-bordism-basic` (4fdab10a16; on origin/main): `RelBordismCycle`, `RelBordism`, free face, operations; `borderedModel n` (half-space, or a point model in dimension 0).
- `claude/collar-extend` (a312206e13; on origin/main): maps prescribed on a collar; push of a collar to the boundary; function with regular value 1 whose levels are collar slices.
- `claude/codim-zero-embedding` (e6459881e3; on origin/main): smooth embeddings of codimension zero: local diffeomorphism on the interior, extension of functions by zero and of homotopies by the identity.
- `claude/glue-regular-value` (0822e93fcb; on origin/main): functions with a regular value glue along a boundary diffeomorphism.
- `claude/sublevel-embedding` (86f9811359; on origin/main): the inclusion of a regular sublevel is a smooth embedding, also at the boundary.
- `claude/rel-bordism-sublevel` (dee0a56aee; on rel-bordism-basic): a compact regular sublevel with two cycles in its level is a relative bordism.
- `claude/rel-bordism-cylinder` (44c0c51db5; on rel-bordism-sublevel, collar-extend, codim-zero-embedding, glue-regular-value): homotopic cycles are relatively bordant; reflexivity.
- `claude/rel-bordism-end` (51e20e665f; on rel-bordism-basic, collar-extend, codim-zero-embedding): `GluingEnd`: function and map on one side of a gluing.
- `claude/rel-bordism-trans` (ca7d909317; on rel-bordism-cylinder, rel-bordism-end): gluing along a common end; `RelBordant` is an equivalence relation.
- `claude/rel-bordism-group` (b2e2916e8e; on rel-bordism-trans, bordism-group): `RelBordismGroup n X A`, abelian of exponent two; functor; homotopy invariance; `ofAbsolute`; `mapSubtype B A`, the homomorphism from the group of `(B, B ∩ A)` to that of `(X, A)`, used for triples and excision.
- `claude/rel-bordism-boundary` (f7708938f6; on rel-bordism-trans, bordism-trans): the free face as a closed manifold or as a null-bordism; closing up a cycle with null-bordant boundary.
- `claude/rel-bordism-exact` (1a666717c7; on rel-bordism-group, rel-bordism-boundary): `boundary`, natural; long exact sequence of a pair; `(X, empty)`.
- `claude/rel-bordism-triple` (e91487dd4a; on rel-bordism-exact): long exact sequence of a triple, natural connecting map.
- `claude/rel-bordism-cut` (a17097539f; on rel-bordism-trans, sublevel-embedding): cutting cycles and bordisms along a regular level.
- `claude/rel-bordism-excision` (aef86ef6b4; on rel-bordism-group, rel-bordism-cut): `mapSubtype B A` is bijective (excision) when the interiors of A and B cover X; removal of U with closure in the interior of A.
- `claude/rel-bordism-mayer-vietoris` (0de76c907e; on rel-bordism-exact, rel-bordism-excision): Mayer-Vietoris sequence for every pair of subsets for which `mapSubtype B A` is bijective in the dimensions needed; natural connecting map.
- `claude/rel-bordism-all` (5839d150d4) is only a merge of the last branches, for checks.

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

- Compact support, disjoint unions, smallness and degree zero for pairs are done: see `state-bordism-theory.md`.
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
That the disjoint union of two immersions with a common complement is an immersion is proved there
(`EmbeddingAux.isImmersionOfComplement_sumMap`). Here only the case of relative cycles in codimension zero is proved
(`RelBordismCycle.isSmoothEmbedding_sumMap`), with credit.
