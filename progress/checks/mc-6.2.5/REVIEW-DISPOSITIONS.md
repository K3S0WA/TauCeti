# MC §6.2.5 review dispositions

This records every actual review round and the disposition of every script lead. It is not a list
of approvals inferred from build status.

## Initial and round 1 (`a4610f7d83e`)

* `change CatCommSq ...` and `eqToIso (by rfl)` were flagged as possible silent unfolding.
  **Disposition: repaired.** Added mathematical explanations for the underlying restriction and
  constant-diagram normalizations; two comments were subsequently moved directly beside `change`.
* Public declarations with no in-branch user were the three target theorems.
  **Disposition: accepted as main results.** External `Type 0` and independent-universe consumers
  exercise them. They are not private implementation helpers.
* Long local steps were inspected. **Disposition: no defect at that round.** The local Quillen
  instance and pointwise bijection calculation remained below 50 declaration lines. A later actual
  span check independently found the separate 59-line restriction proof, handled in round 4.
* Repeated `HD'` universe declarations and comment keyword matches.
  **Disposition: false positives.** These are independent sections, not copied proofs or roadmap
  process documentation.

## Round 2 (`b102fbb10e6`)

* Two `change CatCommSq` leads remained because comments preceded the enclosing `let`, not the
  `change` itself. **Disposition: repaired** by moving them directly inside the proof blocks.
* All other leads had the same dispositions as round 1; no new defect was found.

## Round 3 (`4b73cabf657`)

* No silent-unfolding or exposed-body lead remained.
* Whole changed files were read for every official angle. The generic statements, actual composite
  cocone, pointwise-criterion use, and Type-0 witnesses checked out.
* The declaration-span check, run afterward, found `isHomotopyColimitCocone_whisker_of_isRightAdjoint`
  at 59 lines. **Disposition: repaired in round 4**, not dismissed as a script false positive.

## Round 4 (`d00b314f685`)

* `isCofibrant_whiskerLeft` and `homotopyConstRestrictionIso` were reported as used only in their
  own files. **Disposition: accepted.** Both are reusable general API and are consumed by the main
  final-restriction/composition proofs; no consumer-facing wrapper is needed.
* The restriction proof was refactored to use the new lemma. Its span is now exactly 50, and all
  other declaration spans are below 50. Replays and builds pass.
* Main-result notices for the terminal, right-adjoint, and projection theorems.
  **Disposition: accepted**, with external consumers and public axiom reports as evidence.
* Repeated standard-resolution setup and independent universe declarations.
  **Disposition: not duplication requiring a new abstraction.** These are different theorems and
  sections, not a copied multi-line proof.
* Long local instance and pointwise-bijection steps.
  **Disposition: accepted after inspection.** The local instance is one coherent 13-line proof;
  the pointwise Hom calculation is 24 lines and the declaration is 48, both below the limit.

## Round 5 (`4c65f6b562f`)

* The judge found that “exactly when” in the `isCofibrant_whiskerLeft` docstring claimed an
  unproved converse. **Disposition: repaired.** The docstring now says only that a left-Quillen
  restriction preserves cofibrant diagrams; the statement and proof are untouched.
* Fresh `review.py` output has the same three-file inventory and no new lead beyond one-line shifts.
  The two long-local-step notices remain the coherent arguments already accepted by the judge.
* All focused checks were rerun after the edit, not inherited from round 4.

## Final mechanical dispositions

* Changed modules/direct importers: **PASS**, 4,980 jobs with `--wfail`.
* Exact-base scoped lint: **PASS**, +310/−3 across three changed files, 210 declarations/13
  environment linters.
* Native LocalAxioms: **PASS**, 213 declarations and zero violations.
* Focused module-system check: **PASS**, all three compiled modules opt in.
* Public axiom reports: **PASS**, eight declarations, only the three standard axioms.
* Long-line check: **PASS**, no over-100-character lines.
* Declaration spans: **PASS**, maximum 50.
* `git diff --check`: **PASS**.
* Every changed source and external consumer replay with warnings as errors: **PASS**.

No unresolved review finding remains. The initial incompatible-header failures from accidentally
using system Lean were environmental and were rerun successfully with the pinned `v4.38.0-rc2`
toolchain; they are not counted as candidate defects. Open-PR searching was declined under the
explicit boundary, while full current TauCeti and pinned Mathlib reuse searches were performed.
