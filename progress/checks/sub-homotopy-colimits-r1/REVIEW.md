# `pr/sub-homotopy-colimits-r1` — coordinator acceptance

Exact head `ed78985d5ff53b1ac4a118db62cdc0b5b3e799bf`, over upstream
`c7483bbfab1e53caab482e0efec3939a7ed90ee5`; original `pr/sub-homotopy-colimits` remains
`60f84620bdfbbaa174d26cf09c13c0f827868dea`.

The general colimit identity and localization Hom equivalences have canonical homes. Both
homotopy modules use independent indexing-category universes; the three requested definition
bodies are opaque behind rfl equation lemmas; `_hLcolim` is gone; mapped-isomorphism cancellation
uses the shared API; the four compatibility names follow composition order. The derived criterion
cites Cisinski and explicitly assumes the adjunction/unit compatibility.

The complete limit-side characteristic API is present: equations, Hom-bijection accessors,
identity/composition, postcomposition and extension invariance, canonical comparisons and
uniqueness, and `isIso_map_postcompose`. Direct dual proofs supply it without adding an optional
opposite-category translation layer. Requested simp computation rules pass the scoped linter.

Independent exact-head checks:

- Four-file **+944/−0** scope, clean tree, hashes and forbidden/removed-construct scans.
- Four-module `--wfail` build: **1,490 jobs, pass**.
- All four exact-source warning-fatal replays and both ordinary-import consumers: pass, including
  the `Discrete (Type 1)` / `Type 1` universe instantiation.
- Eight principal axiom reports: exactly `propext`, `Classical.choice`, `Quot.sound`.
- Native LocalAxioms: **98 declarations, zero violations**.
- Exact-base scoped lint: **97 declarations, 13 environment linters, no findings**.
- Actual `long_lines.py`: pass; independent declaration-span maxima **7/9/30/17** by file.

Coordinator evidence is in `.scratch/coordinator-review-smy4ovz64-m1/`. Before the build, only
828 MiB of rebuildable IR was removed from the already accepted, clean Morse-triad worktree to
restore the strict 15-GiB start gate; no source or receipt was touched. No full verifier,
full-library build, external CI, push, PR, issue or comment is claimed. Claude will push the
accepted branch to TauCeti#70397.
