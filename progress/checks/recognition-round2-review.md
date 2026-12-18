# Recognition round 2 and review-lesson audit

## Canonical changes

- `SmallObject/WeakFactorizationSystem.lean`: the old `isWeakFactorizationSystem_of_hasSmallObjectArgument` is gone. The one generic `isWeakFactorizationSystem_llp_rlp` now takes only `[HasFactorization T.rlp.llp T.rlp]`, exactly the required hypothesis. Its body is `rlp_llp_rlp` plus definitional left equality; no compatibility alias remains.
- `Recognition.lean`: the duplicate declaration was removed, and the shared WFS helper is imported for the two actual uses of the lemma.
- `Accessible.lean`: calls that shared lemma directly, and the separately redundant `Mathlib.MorphismProperty.WeakFactorizationSystem` import was deleted and replaced by a successful compile (`review-imports/Accessible.log`).
- `Smith.lean`: the private existence statement now includes the fifth conclusion `@trivialFibrations ... = I.rlp`, and both class-identification lemmas read the corresponding conjuncts. `trivialFibrations_smithModelCategory` is now direct projection of `choose_spec.2.2.2.2`; the previous duplicate manual retract proof is gone.
- Focused build passed for all three changed modules, including the import deletion. External axiom checks of the shared WFS theorem and both Smith trivial-fibration/cofibration lemmas use only propext, Classical.choice and Quot.sound.

## Review lessons applied

1. One proof now lives at one natural location. No lemma that aliases the generic small-object proof remains canonical. `llp_rlp` continues to mean `T.rlp.llp`, so no requested `rlp_llp` rename was introduced.
2. Smith derives its trivial-fibration identity from its data rather than repeating a manual retract proof with rewriting aliases.
3. Both `exists_modelCategory_of_generators` and the private Smith existence statement include trivial fibrations. There are no new hypotheses, and all source hypotheses stay explicit in the docstrings.
4. The redundant WFS import in `Accessible` is removed. `Lifted` and `RightLifted` were not edited merely for tidiness: separate scratch builds with the WFS import removed fail at their `[IsWeakFactorizationSystem ...]` binders (lines 71 and 61/70/78 respectively), so that import is genuinely required. The corresponding logs and error classes distinguish this from an environment-file miss. The extra `SmallObject.Basic` import of the generic helper was independently deleted and compiled out.
5. `smithModelCategory` remains a named `instance_reducible def` followed by projections and its existence statement; no unnamed ad-hoc model category construction or unproved converse was added.
6. External axiom results are clean and use no new instances, axioms, or global-to-local dispatch trick.

## Immutable listed-branch findings

`claude-notes` remains unavailable (`branch_not_found`), so no old `pr/` branch was modified, amended, rebased or re-listed. No `SUBMISSIONS.md` entry or historical receipt was rewritten. The findings below affect the required review lesson but do not claim the original mathematical results are false or that the old full verifiers did not pass.

Each listed branch has the old `isWeakFactorizationSystem_of_hasSmallObjectArgument` in `TauCeti/CategoryTheory/SmallObject/WeakFactorizationSystem.lean` and a redundant WFS import in `TauCeti/CategoryTheory/MorphismProperty/Accessible.lean`. These are follow-up items for the stated review process, not silent code changes by this run.

### `pr/lifted-classes`

- **Head:** `5c43c4b4fe5e935a5c779aa9b8050913d3fb562f`
- **Legacy finding:** duplicate generic WFS proof and redundant `Accessible.lean` WFS import, checked from the exact committed branch source.
- **Not modified by this audit; retained for handling under NOTES.md/BRANCH UPDATE policy.**

### `pr/accessible-wfs`

- **Head:** `b4a085da7d6217c9e5df7165dd08103fb184bbb2`
- **Legacy finding:** duplicate generic WFS proof and redundant `Accessible.lean` WFS import, checked from the exact committed branch source.
- **Not modified by this audit; retained for handling under NOTES.md/BRANCH UPDATE policy.**

### `pr/accessible-products-slices`

- **Head:** `7210ccc39b515ba6718db1bf6bf8d28606bdf6cb`
- **Legacy finding:** duplicate generic WFS proof and redundant `Accessible.lean` WFS import, checked from the exact committed branch source.
- **Not modified by this audit; retained for handling under NOTES.md/BRANCH UPDATE policy.**

### `pr/cloven-maps`

- **Head:** `4efdd443dce6d7b4a72d1645758fd8043065ad29`
- **Legacy finding:** duplicate generic WFS proof and redundant `Accessible.lean` WFS import, checked from the exact committed branch source.
- **Not modified by this audit; retained for handling under NOTES.md/BRANCH UPDATE policy.**

### `pr/cloven-composition-left`

- **Head:** `53c710bfaf993803badd615e6fc5c05e3a8cbf58`
- **Legacy finding:** duplicate generic WFS proof and redundant `Accessible.lean` WFS import, checked from the exact committed branch source.
- **Not modified by this audit; retained for handling under NOTES.md/BRANCH UPDATE policy.**

### `pr/cloven-composition-right`

- **Head:** `e009ce55c0302ec9221d13bd35de2eb4d5cc5389`
- **Legacy finding:** duplicate generic WFS proof and redundant `Accessible.lean` WFS import, checked from the exact committed branch source.
- **Not modified by this audit; retained for handling under NOTES.md/BRANCH UPDATE policy.**

### `pr/algebraic-wfs`

- **Head:** `aa61b329b47b6dd9a144c5c829824cbde134b0ae`
- **Legacy finding:** duplicate generic WFS proof and redundant `Accessible.lean` WFS import, checked from the exact committed branch source.
- **Not modified by this audit; retained for handling under NOTES.md/BRANCH UPDATE policy.**

### `pr/algebraic-underlying-wfs`

- **Head:** `51ce32b526c025368c88e05477b2fd2439c0e916`
- **Legacy finding:** duplicate generic WFS proof and redundant `Accessible.lean` WFS import, checked from the exact committed branch source.
- **Not modified by this audit; retained for handling under NOTES.md/BRANCH UPDATE policy.**

The other seven branches do not contain that old symbol in their exact committed source. This search is against the authenticated branch contents, not just current programme names.

This is a review audit, not a new claim that every earlier branch passes the new lessons. It does not retroactively change an earlier branch's verified scope or make its duplicate generic WFS proof compliant.

## Isolated scoped verification

The prepared detached verification commit was
`f62b7ea33356b7c3ace8ce84f9d10fed72ab8c8c`, based on upstream
`1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`. Its nine Tau Ceti files, with 1,974 additions, were
compared byte-for-byte with the reviewed working-tree sources before the run. They contain the
recognized dependency closure, not only the four directly edited modules.

The complete archived [receipt](recognition-round2-verify-receipt.json) has `ok: true`,
`complete: true`, and `dirty: false`, and specifies exactly that head and base at Lean
`leanprover/lean4:v4.37.0` and Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Precheck,
cache-mathlib (5s), cache-tauceti (34s), build (36s), test (37s), and lint (168s) all passed. The
scoped axiom check covered 248 declarations in all nine changed modules and found zero violations;
module-system and local-source checks also passed. The [saved verifier log](recognition-round2-verify.log)
records `ALL LOCAL CHECKS PASS`.

The reviewed four-module Lean edits and `RULES.md` §6 are committed on `programme` as
`d1c2aaf52b9ba9ee5063c2a9afe0e5001f330b6c`. An explicit full-path comparison from that
commit to the verifier's head over all nine scoped modules is identical. This establishes scoped
local verification of the canonical repair and its actual nine-module closure, not upstream CI,
community review, or a change to any earlier immutable `pr/` branch.
