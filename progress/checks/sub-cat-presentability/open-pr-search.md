Live unauthenticated GitHub issue-search API checks, 2026-12-25T01:02:56Z–01:03:13Z.

- Query `repo:TauCetiProject/TauCeti is:pr is:open "locally finitely presentable"` returned
  `total_count=0`, `incomplete_results=false`; the raw body is saved beside the scratch logs as
  `open-pr-locally-finitely-presentable.json`.
- Query `repo:TauCetiProject/TauCeti is:pr is:open Cat presentable` returned only TauCeti#59133,
  `feat: construct Ω-spectra functorially by stabilization cells`, labelled
  `roadmap/GeneralizedCohomology`. Its inspected description concerns symmetric spectra, not `Cat`.
- Query `repo:TauCetiProject/TauCeti is:pr is:open "IsFinitelyPresentable"` returned TauCeti#59149,
  #59134 and #59133. Their inspected titles, descriptions and roadmap labels concern projective
  sphere modules, homotopy orbits and Ω-spectra in GeneralizedCohomology, not this development.
- Ceramic web search `site:github.com/TauCetiProject/TauCeti/pull Cat locally finitely presentable`
  returned no results.
