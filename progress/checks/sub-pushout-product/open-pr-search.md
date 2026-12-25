Live unauthenticated GitHub issue-search API checks, 2026-12-25T02:16:09Z–02:16:16Z.

- `hasLiftingProperty_corners_iff` returned zero with `incomplete_results=false`; raw body:
  `open-pr-corners.json`.
- `pushoutProduct_ι_mem_llp_rlp` returned zero with `incomplete_results=false`; raw body:
  `open-pr-pushout-product.json`. An initial query with an unencoded non-ASCII `ι` returned HTTP 400;
  the successful query percent-encoded it, and the independent corners search also passed.
- TauCeti#66095 is already represented on upstream main by
  `CategoryTheory/LiftingProperties/ParametrizedAdjunction.lean`. Its two declarations,
  `llp_ι_of_llp_rlp` and `llp_rlp_ι`, were compared with this file and do not provide the concrete
  corner data, `pushoutProduct` class, universal corner equivalence or property-level closure theorem.
