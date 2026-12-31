# State: Thom spaces (GeneralizedCohomology 4.2, collapse part of 5.2)

Base of all branches: `upmain-new` = 454fb9bf9e. Conventions: `thomSpace F E = D(E)/S(E)` with the
class of `S(E)` as basepoint (an extra point if `S(E)` is empty); reduced suspension
`ReducedSuspension` = quotient of `X x I`, suspension coordinate on the right, from 0 to 1; direct sums
are Mathlib's fibrewise products, with the maximum norm on the fibres.

## Proved

- `claude/thom-map` (314d6ba1a9): maps out of the Thom space (`thomSpaceDesc`, `thomSpace_hom_ext`,
  `continuous_thomSpace_iff`), out of `Th(E) x Y` for `Y` locally compact
  (`continuous_thomSpace_prod_iff`), functoriality for norm-preserving maps (`thomSpaceMap`, `_id`,
  `_comp`) and `thomSpaceCongr`; `Th(E)` is compact if `D(E)` is, Hausdorff if `D(E)` is T3.
- `claude/thom-collapse` (8fb34df9ec, independent): `thomSpaceCollapse` along a disc bundle in a space,
  continuity, one-point version without local compactness; `SmoothEmbedding.normalCollapse` from the
  one-point compactification of a Riemannian manifold to the Thom space of the normal bundle of a
  compact submanifold.
- `claude/thom-suspension` (8dd89a46af, on thom-map): `Th(R + E) = Susp Th(E)` for any base, and the
  iterate `Th(R^r + E) = Susp^r Th(E)` in based spaces; natural in norm-preserving maps
  (not proved for the iterate).
- `claude/thom-one-point` (0da1f6ef45, on thom-map): `Th(E) = OnePoint(total space)` when the disc
  bundle is compact; the base need not be Hausdorff.
- `claude/thom-smash` (9be0fcd8c1, on thom-map): `SmashSpace` and `Th(E x E') = Th(E) ^ Th(E')` when
  `Th(E)` and `D(E')` are locally compact; the comparison map is a continuous bijection always, and
  natural.
- `claude/thom-norm` (dfc42fc24f, on thom-map): isomorphic bundles of finite rank have homeomorphic
  Thom spaces, over any base; the maximum norm and the orthogonal sum on `E1 + E2` give homeomorphic
  Thom spaces.

## Open, with ideas

1. Naturality of the iterated suspension isomorphism, by induction from the one-step case.
2. State the smash theorem for finite rank bundles over a compact Hausdorff and a locally compact
   base. Both instances were checked in a scratch file: `Th(E)` from `compactSpace_discBundle` and the
   two lemmas in thom-map, `D(E')` as a closed subset of the total space.
3. The homotopy class of `normalCollapse` does not depend on the tube or on the metric. For metrics:
   rescale by the radius function as in thom-norm. For tubes: isotopy uniqueness of tubular
   neighbourhoods.
4. The duality map `S^N -> Th(nu) ^ M_+`: compose the collapse with the map induced by
   `v |-> (v, proj v)`, a norm-preserving map from `nu` to the external sum of `nu` and the bundle of
   rank zero over `M`, and use `SmashSpace` and `thomSpaceHomeomorphOfSubsingleton`.
5. The framed collapse `thomCollapse` on main equals `normalCollapse` followed by the homeomorphism of
   thom-one-point, for a trivialized normal bundle, up to the radial reparametrization.

## Checks

All branches build, and their merge builds. On the merge, the axiom check (14 modules,
597 declarations, 0 violations) and the lint pass.
