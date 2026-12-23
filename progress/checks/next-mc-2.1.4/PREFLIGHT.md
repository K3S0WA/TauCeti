# ModelCategories §2.1.4 preflight — Quillen adjunctions detected on fibrant objects

Canonical `ModelCategoryTheory/ModelCategories/README.md:202–207`, at roadmap commit
`3447151dfdd449edaeffc55114ed3048dfce6f99`, requires for `adj : F ⊣ G` between model categories
an **if and only if** between `adj.IsQuillen` and the conjunction:

1. `F` preserves all cofibrations;
2. for every `p : X ⟶ Y` in `D`, if both `X` and `Y` are fibrant and `p` is a fibration, then
   `G.map p` is a fibration in `C`.

Both source and target fibrancy are required. A one-sided predicate, a theorem only about weak
equivalences or trivial fibrations, or a conclusion only about `IsLeftQuillen F`/`IsRightQuillen G`
is not the full target. The forward direction may use the existing §2.1.1 characterizations. The
converse needs a genuine lifting/factorization/replacement argument using the accepted Brown and
weak-equivalence saturation results, not a restatement of §2.1.1.

Current integrated base is `97de7451744906b74a4b7816253f0fb46829d16d`, containing upstream
`27e94fcf6131626839d1fdb32e3742e947da0e73` and accepted local Brown, localization, Quillen and
derived-functor results. Lean is 4.38.0-rc2 and Mathlib is
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Current API scans found only the unrestricted
`isQuillen_iff_cofibrations_le_and_fibrations_le`, not this fibrant-restricted converse.

Fresh primary API evidence under `api/` found no exact fibrant-preservation or Quillen/fibrant
Intention. PR #63040 is our own basic Quillen dependency only. PRs #59149 and #64953 are unrelated
GeneralizedCohomology sphere-module and infinity-operad work. Related issue #7256 does not
explicitly list §2.1.4, so no ownership collision is asserted; no external write was made.

Allocated with shared rc2 packages and no full-cache setup:

- Direction A: `pr/quillen-fibrant-characterization`, `../verify-quillen-fibrant-characterization`:
  direct full/trivial fibration lifting, factorization and fibrant-replacement proof of
  `IsRightQuillen G`, followed by the exact `adj.IsQuillen` iff;
- Direction B: `al/quillen-fibrant-characterization`, `../verify-quillen-fibrant-characterization-alt`:
  an independent left-adjoint/opposite-category or retract-based route to `IsLeftQuillen F`,
  followed by the same exact iff, not a copy of A's right-adjoint proof.

Both must provide an ordinary-import concrete identity-adjunction consumer applying both directions,
with no assumed model-category or preservation instances beyond the actual trivial example. Run
named builds, warning-fatal replays, actual `long_lines.py`, exact-base scoped lint, native axioms
and principal axiom reports. No full verifier, push, PR, issue or comment is authorized. Disk after
allocation is 44 GiB free; the 15/10 GiB small-build start/floor rules apply.
