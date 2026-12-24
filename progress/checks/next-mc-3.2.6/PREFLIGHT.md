# MC §3.2.6 preflight — transfinite projective model structure, resume

- **Full target.** For a model category `C` with small colimits and a small **nonempty** well-ordered
  set `T`, construct the projective model structure on `T ⥤ C`; characterize its cofibrations by
  relative latching maps and cofibrant objects by the canonical latching maps; and prove that a
  levelwise weak equivalence between these cofibrant diagrams induces a weak equivalence of
  colimits. Preserve smallness, nonemptiness, every well-order and actual relative latching map.
  The lifting helper may be generalized to every well order, including the empty one, but the
  final theorem may not drop the roadmap's nonempty premise.
- **Starting point, not a new proof from zero.** Both directions start from Direction B WIP
  `19f8f97619839db9d1c9a7d7820332ad1b5ad56f`, whose seven modules pass a 2,230-job warning-fatal
  build. Reuse `LiftOn`, `hasLiftingProperty_of_relative`, `FactorizationOn`, `transfiniteSection`,
  interval/reindexing and `colimMap_mem_of_relative`. Do not reuse Direction A's elaboration-failing
  `44dcb23a19` sources and do not restart an infrastructure-first expansion.
- **Proof in words to check.** `checks/mc-3.2.6-resume-plan.md` supplies the second 2026-12-24
  note's seven steps: one lifting lemma; colimits without transfinite composition; restriction to
  initial segments; trivial-latching converse by strong induction; recursive factorization and
  `ModelCategory.mk'`; cofibrant objects; and Brown preservation for `colim ⊣ const`. This plan is
  unformalized and must be checked before use, not treated as an accepted proof.
- **Direction A.** Reuse `verify-transfinite-projective` on new branch `pr/transfinite-projective-r2`
  from exact WIP `19f8f97619`: lifting-first completion without transfinite composition. Fix the
  statements for every well order first (empty included), prove (a), (b), and (d), then recursive
  factorization, `ModelCategory.mk'`, cofibrant objects and Brown preservation. Deliver a minimal
  model-structure-plus-consumer vertical slice before any further helper API.
- **Direction B.** Reuse `verify-transfinite-projective-alt` on new branch `al/transfinite-projective-r2`
  from the same WIP: independent transfinite-composition implementation. Use the existing
  transfinite-composition stability API to assemble relative-latching trivial cofibrations and the
  model structure, with recursive factorization and lifting discharged in an early end-to-end
  skeleton. Then prove cofibrant objects and final Brown preservation. Do not merely copy A's
  no-transfinite-composition proof or stop after helper modules.
- **Consumers.** Ordinary-import consumers must exercise a nonempty finite well order, a genuine
  model-category instance, latching/cofibrant-object characterization, both factorization/lifting
  classes, and the final colimit weak-equivalence result. Include an empty-order helper witness if
  that generality is used, but do not make it the main roadmap example.
- **Size plan.** Complete the target in small modules and reusing the seven existing files. New
  files below 1,250 lines, declarations at most 50 conservative lines, total target additions kept
  within the 3,000-line contribution budget or split into independent pieces before packaging.
  No stacked contribution or copied helper branch.
- **Base.** Exact shared WIP base `19f8f97619839db9d1c9a7d7820332ad1b5ad56f`; the older A WIP is
  historical only. Pins remain Lean 4.38.0-rc2 and Mathlib
  `3b556f815b813d7d43e156c4ffc2c07abb413ce0`; read the worktree's `lean-toolchain`.
- **Readiness audit.** Canonical roadmap `66626b19b0dd0aeaee7f74f4e68da709c6ed1dd1` preserves the
  statement and Needs. Upstream TauCeti `4cab27443e99d25fbc06aed4485251807c6ffd71` has no target
  projective-well-order implementation. Exact open-target PR search is zero. #66336 concerns
  Auslander's lemma/projective dimension in abelian categories, has nine files with no ModelCategory
  path, and is unrelated. Live #7256 covers the target. See `AUDIT.md` and `api/`.
- **Launch constraint.** `smy1yh3n5` ended solved with both directions accepted. Reuse the two
  preserved worktrees with exactly two `moonshotai/kimi-k3.1-pro` members, 400 steps each and 720
  minutes. Do not allocate a new source checkout.
- **Checks.** Exact hashes and clean TauCeti-only diff; named builds; all warning-fatal source
  replays; actual `long_lines.py`; exact-base lint; native LocalAxioms; ordinary-import principal
  signatures/axioms limited to propext, Classical.choice and Quot.sound; focused `isModule`;
  conservative spans and actual consumers. Record `df` before every build/replay, 15 GiB start/10
  floor. No full verifier, push, PR, issue or comment in member tasks. Coordinator acceptance
  requires independent statement audit and replay.
- **Successor.** Recompute every dependent waiting label after acceptance and continue the queue as
  planned. Keep the two-hour reminder and safety bundle current.
