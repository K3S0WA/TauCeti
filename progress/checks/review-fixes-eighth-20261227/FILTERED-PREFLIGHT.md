# Eighth-note A.1 — filtered-generation repair preflight

Read `omm/claude-notes:NOTES.md` at `8ced2fb77c3997991f5d8b0cdd2ce575c766da93`, eighth note,
section A item 1, and the ninth note's rules 71–75. Also read AGENTS.md, progress/RULES.md and the
recurring rules in progress/MISTAKES.md and the fifth note, section A.

Worktree: `verify-filtered-generation-r1`.
Branch: `pr/sub-filtered-generation-r1`.
Original PR head: `f17f4e93033edd4f1fb05e830f577d0acbcce119` (TauCeti#71247).
Newest upstream main at allocation: `017645e1e702a05c75900a92601120c608b8fde3`.
First merge that exact upstream main into the original head and commit the merge before repair edits.
The original `pr/sub-filtered-generation` is immutable and is not the work branch.

The original three files are already preserved byte-identically on `programme`, including all of
`Presentable/FilteredClosure.lean` and the `ClosedSubset` material. Do not remove them there and do
not work on MC §4.2.3.

Required repair:

- Restrict the PR to MC §4.2.4's needs: delete `Presentable/FilteredClosure.lean` from this repair
  branch and remove everything from `ClosedSubset` on in `FilteredSubsetPresentation.lean`.
- Generalize `FilteredGeneration.lean` throughout from `ℵ₀` to `κ₁`: use
  `[HasCardinalFilteredColimits C κ₁]` instead of all small colimits, generation
  `P ≤ P₀.cardinalInd κ₁`, and closure of `P` under `κ₁`-filtered colimits. When accessibility of
  `C` requires `κ₁` sharply below the chosen `κ`, obtain `κ` using
  `Cardinal.SharplyLT.exists_of_triple` as in the existing `ℵ₀` proof. Check in an external
  consumer that the MC §4.2.4 (`LeftProperSmith`) application still follows at `κ₁ = ℵ₀`.
- Keep exactly one public `isCardinalPresentable_colimit`: the restricted colimit is
  `κ₂`-presentable when all stages are, and use it in `le_cardinalInd_inf_of_le_ind`. Delete
  `isAccessible_ι_of_isClosedUnderCardinalFilteredColimits_aleph0`.
- Make `isColimit` helpers private and use Mathlib's names (`singleton`, `pair`, `le_pair`,
  `le_pair'`). No `@[expose]` on `map`, `π`, or `HasSmallFilteredGenerator`; put `@[ext]` on
  `hom_ext`, `@[reassoc (attr := simp)]` on `w`, and add `hasSmallFilteredGenerator_iff`.
- Correct docstrings: do not claim local `κ₂`-accessibility is enough; state the actual
  `κ₁`-filtered-colimit requirement. The docstring of `le_cardinalInd_inf_of_le_ind` must say that
  objects of `P₀` are `κ`-presentable. Credit Joël Riou's
  `Mathlib/CategoryTheory/Presentable/SharplyLT/Basic.lean` and its
  `Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT` construction.
- Redo Q3 theorem by theorem, addressing accessibility of `C`, filtered colimits in `C`, and
  closure of `P` wherever used. Give genuine counterexamples satisfying the other premises or
  explicit `declined` reasons. Do not do the deferred MC §4.2.3 repairs.

Gate on the final exact committed clean head: every changed module built with `--wfail`, every
changed source replayed with warnings fatal, exact-base lint against the merged upstream base,
native LocalAxioms, ordinary-import consumers including the `ℵ₀` specialization, principal
standard-only axiom reports, actual long lines, declaration spans <=50, and Q1–Q5. Keep only
`TauCeti/` changes in the PR diff, at most 3,000 additions and each file <1,250 lines. No library
Consumer/Checks/Examples files, anonymous examples, sorry, new axioms, native_decide or set_option.
Use the pinned wrapper with absolute worktree and consumer paths and TMPDIR=repo/.scratch. Require
15 GiB before each build/replay and never below 10; one build at a time in this worktree. No full
verifier, external CI, push, PR, issue, comment or change to immutable refs. Commit and report exact
merge base, head, files, checks and remaining gaps. Coordinator independently verifies, records,
and refreshes the safety bundle before allocating the ball repair.
