# Smith package audit — current blockers and conditional measure

## Actual upstream/ownership check

At upstream `cb243b0c74016b297981504d752af9e54cb37fe4`, Lean 4.38.0-rc1 and Mathlib
`59eeb892afd065d2c2235b764388c2ea2f47e00b` are selected. Only 4.37.0 is installed; only
source-level work is being performed at current 37 GB free. Upstream contains Recognition and the
generic WFS helper, but no Smith or other measured package file.

The previously accepted old-pin implementation has exact historical receipt
`f62b7ea33356-20261218T210626-efkpqkgh`, not a current-main receipt.

Open [PR #59133](https://github.com/TauCetiProject/TauCeti/pull/59133), inspected through its
actual live files API at the recorded timestamp in `smith-pr59133-files.json`, currently adds
`TauCeti/CategoryTheory/Presentable/SmallObjectArgument.lean`. Its 40-line theorem is:

```lean
instance hasSmallObjectArgument_of_isSmall
    [IsLocallyPresentable.{w} C] (T : MorphismProperty C) [IsSmall.{w} T] :
    HasSmallObjectArgument.{w} T
```

The programme's 54-line helper supplies the same result by a related explicit regular-cardinal
bound, under name `hasSmallObjectArgument_of_isLocallyPresentable`; its source even labels it
`Local dependency-test duplicate; not for submission.` Smith invokes it directly in Beke density
construction and factorization assembly, and AccessibleFactorization imports it. This is a semantic
Q2 duplicate, not merely a same-name namespace collision or a case of line-count similarity.
Meanwhile this path is absent on upstream `cb243b0c74016b…`.

**Decision: do not create `pr/smith` from the prior seven-file draft.** Keeping this helper duplicates
an unmerged open PR; omitting it leaves a real direct dependency; submitting a branch that consumes
the unmerged PR stacks PRs. A wrapper renamed to avoid the duplicate would violate the same Q2 rule.
The mathematically faithful route is to wait for #59133 to merge (or for a current upstream state
that resolves that ownership) and then import its module and adapt local construction/inference.
The mathematically old theorem/proof remains accepted evidence but does not override ownership.

The initial measured seven files/1,789 additions, excluding upstream Recognition and the old
SmallObject/WFS duplicate, was a Numstat baseline only, never a submittable branch. **This baseline
cannot be used without resolving the #59133 collision.** After that merge, the analogous six-file
scope is conditionally 1,735 additions, still subject to all following corrections and complete
verification.

## Independently confirmed review defects beyond ownership

The six anonymous `example` declarations in the proposed files conflict with current RULES §6.9:
Smith lines 72 and 379, SolutionSetCondition line 115, Accessible line 192, AccessibleFactorization
lines 572 and 576. They are positive computational/non-vacuity witnesses. A future revision must
retain their content as genuinely named/documented declarations rather than silently deleting all
these checks. The old immutable or historical branches are not edited to repair them.

The generic colimit/presentability declarations in `AccessibleColimits.lean` are named under
`CategoryTheory.SmallObject.Functor`, not the canonical `CategoryTheory.Functor` namespace required
by the Quillen review namespace placement lesson. These names need deliberate migration before a
new PR. A scoped closure check must not mistake `SmallObject.Functor` for more generally reusable
Class-library API.

In `AccessibleFactorization.lean`, `llp_rlpFactorizationData_Z_isCardinalAccessible` is already
available under exactly the two endpoint-presentability-at-κ premises. The later existential proof
reconstructs those premises but then repeats its named iteration/projection argument instead of
specializing the earlier general lemma. Apply the existing lemma to that κ rather than repeating
the proof. This does not change the stated mathematical conclusions.

Smith uses public `SolutionSetCondition.of`/`exists_solutionSet`, and contains no `import all`; that
is consistent with its public elimination API, not a special hidden definition-body dependency.
The two class lifts are given by existing small-object hypotheses as in the old proof; no additional
accessibility assumption may be added to remove the shared SmallObjectArgument dependency.

## New pin source evidence versus proof status

The independent direction 1 finding reports that the compared direct Mathlib imports from the old
pin to `59eeb892…` differ only in Verso/docs in Presentable/Comma,
Presentable/LocallyPresentable, Presentable/SharplyLT/Lemmas and
Presentable/SolutionSetCondition; the inspected SmallObject, transfinite-composition,
eventually-constant and well-order-continuity source files are byte-identical. It found no declared
statement drift forced by these API differences. This is useful evidence for a later rebase and
leaves no reason to change Smith's mathematical statement, but is **not** a proof of elaboration
under the unavailable 4.38.0-rc1 toolchain. All canonical replay/verifier checks remain future work.

## Remaining sequence once #59133 is upstream

1. Fetch current main and re-run ownership/files API scans. Preserve exact statement/premises:
   locally presentable category, small I, W two-out-of-three/retracts, hI, cobase-change and
   transfinite-composition stability, SolutionSetConditionAt; do not add coproduct stability or
   accessibility of W separately.
2. Use the canonical upstream SmallObjectArgument instance/result and remove the 54-line duplicate;
   consume upstream Recognition and MorphismProperty/WeakFactorizationSystem, never copy them.
3. Convert all six anonymous examples to named/documented positive declarations; migrate the
   generic namespace; specialize the later accessibility proof instead of recomputing iteration.
4. Audit actual sources/hashes, exact imports and the ≤3,000 / ≤1,250 limits again before adding a
   branch. Re-run Q1/Q2 including actual files for any nearby open PR, Q3 genuine counterexamples,
   Q4 variables and Q5 proof length. Keep exactly one declaration owner/source version per result.
5. With explicit appropriate 4.38.0-rc1 setup and at least 60 GiB free (cleanup aiming at 100 GiB),
   compile canonical sources warning-fatally with aligned outputs, then run the complete scoped
   verifier on a clean committed TauCeti-only tree and read all receipt fields. A new package cannot
   claim the old complete receipt for this different upstream main/code lineage.
6. Only after successful public branch/receipt confirmation list `pr/smith` with its receipt; then
   apply the second-note post-push worktree/output cleanup and a second df measurement.

The two source-only reports in `smxvtdckd` have been accepted as audits (not as submissions): exact
measured report hashes are `6ae55861eba2ed78e87a49cd246072038ec448a54feddcbf0776caf6e85dca04` and
`b2b7790e905c26bb87716942a6bad61724e7bab12e1c982c337a156a8e77f912`. The coordinator directly
recomputed every baseline SHA-256 listed in them, the git blob hashes, the 747+988 = 1,735 conditional
additions, the PR-head small-object module, the public constructor/elimination API, all three class
conclusions of the packaging analysis, and their two counterexamples. They accurately identify the
lack of a current unstacked route and bound all unexecuted new-pin/final-quality checks. Originals
are in `smith-review/` with a regenerated manifest. No completed Smith branch or receipt follows from
this audit.
