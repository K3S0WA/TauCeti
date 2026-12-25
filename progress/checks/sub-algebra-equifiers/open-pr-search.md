Live unauthenticated GitHub issue-search API checks, 2026-12-25T01:45:01Z–01:45:02Z.

- Query `repo:TauCetiProject/TauCeti is:pr is:open algebraEquifier` returned `total_count=0`,
  `incomplete_results=false`; the raw body is saved as `open-pr-algebra-equifier.json`.
- Query `repo:TauCetiProject/TauCeti is:pr is:open inserter algebra` returned only TauCeti#67569,
  `feat: standard examples of isofibrations`. Its inspected description covers isofibrations and says
  explicitly that the pointed/copointed categories are not on main yet; it supplies no equifier,
  pointed-category or algebra-equifier declaration from this candidate.
- Exact distinctive-declaration searches on upstream main and the pinned Mathlib returned no matches
  for the six equivalence families or `PointedEndofunctor`.
