# WFS §5.1.3: accepted proof-bundle backup receipt

Recorded 2026-12-19 at the coordinator's replay, before canonical contribution packaging.

## What these bytes prove

For arbitrary `C`, its existing `Category`, `L`, `R`, and `A : AlgebraicWFS L R`, this bundle
contains both full indexed coalgebra and monad-algebra vertical categories, both strict double
categories with genuine compatible cells and (2.10) composition/pasting, and both unconditional
forgetful `StrictDoubleFunctor`s to `commutativeSquares C`. They recover the original underlying
commutative squares. No accessibility, cardinal, local-presentability, extra WFS or helper proof
premise remains in the final objects. The required coalgebra general/self coherence and operation
reconstruction proofs are included.

The mathematical source-fidelity report is `SOURCE_FIDELITY_REPORT.md`. The exact accepted module
bytes are copied from integration run `smxtrqfn9/m6`; the earlier accepted composite/reconstruction
modules retain their statements, with only the single-spine import adjustments recorded there.
The roadmap obligation in ModelCategoryTheory/WeakFactorizationSystems §5.1.3 is the pair of double
categories over commutative squares with vertical composition, not an extra recognition theorem or
unproved faithfulness statement.

## Actual independent coordinator checks

`.scratch/coordinator-review-smxtrqfn9-source-audit` at the replay time rebuilt the unchanged
canonical `Cloven` dependency into the review overlay, then all 16 mathematical sources,
`audit/SourceFidelityProjections.lean`, and `audit/GlobalWitnessAxioms.lean` in dependency order,
using pinned Lean 4.37.0 / Mathlib b19a33db via the Tau Ceti `tauceti.py` wrapper with
`-DwarningAsError=true`. All 19 statuses were 0. Each ordinary mathematical module log is empty;
only the two #print audit logs have output. Snapshots and creators' source hashes were rechecked
and unchanged after replay. Raw final logs are in `logs/coordinator-replay/`.

The eight main axiom reports and seventeen concrete-witness reports in those audit logs were
independently parsed: each exactly `{propext, Classical.choice, Quot.sound}`. A source-token scan
found no sorry/admit/new axiom/native_decide/set_option/nolint. The full report/audit log and source
manifest from the independent integration member are also retained under `logs/` and
`SOURCE_FIDELITY_REPORT.md`.

`verify-replay.sh` repeats this 19-build check from this durable copy into the repository's
`.scratch/replay-wfs-5.1.3-backup/`, without changing this source archive or canonical artifacts.

## Scope limits — do not reinterpret as a PR receipt

This is a **local accepted proof-bundle receipt**, not Tau Ceti `verify` on a clean upstream-based
commit, not full-library lint, not external CI/reviewer acceptance and not merge evidence. At this
backup time no canonical `TauCeti/` code from the bundle was committed or pushed. Existing
`pr/algebraic-wfs` and `pr/algebraic-underlying-wfs` are immutable and are NOT modified by this
package. The mathematical package totals 3,743 lines before further check modules, exceeding the
3,000-added-line single-submission cap. It must be packaged as two independent non-stacked
contributions, coalgebra and algebra, each with its own clean-current-main scoped verification and
no dependency on the other unmerged branch.
