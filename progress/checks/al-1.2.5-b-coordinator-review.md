# AccessibleLimits §1.2.5 Direction B — coordinator acceptance after repair

Accepted repaired commit `a1401f1aa0ffd0a2d13b577db81e2cdb58244a26` on
`al/joint-equifier-accessible`. Its parent is rejected `da6ab9eed56d0be5fbb641bfa2082c35b2671800`,
based on `6da77fdf97384897616e6454a0b798707bab1f26`. The only changed file is
`TauCeti/CategoryTheory/Presentable/JointEquifierAccessible.lean`, now 213 lines with SHA-256
`9226204859520ffdcfa6f61e446356f5ebd6b84c5367e5f37b68a9505aeba8ee`.

The repair diff contains exactly one insertion and two deletions: private helper
`isCardinalAccessible_pi'` loses only its unused `[HasCardinalFilteredColimits K κ]` binder, and the
remaining binder line is joined. Calls needed no change, and no public statement or proof content
changed. The first rejection and its logs remain separately preserved.

The previously reviewed independent construction is intact: packed `NatTrans.pi'` is used only for
selected §1.2.3 factorization; the joint property is identified directly with its own `cardinalInd`;
accessibility and the exact presentability iff follow without ordinary §1.2.4 transport; and joint
closure supplies both inclusion instances. Arbitrary `HasCardinalLT ι κ` and only source-functor
presentability are preserved.

Fresh independent checks on the repaired bytes all passed:

- actual TauCetiTools `long_lines.py`, exact-byte warning-fatal replay, and the **2,798-job** build;
- arbitrary-family consumer with six allowlisted principal axiom reports;
- native LocalAxioms on **13 declarations, zero violations**;
- exact-base scoped lint with **13 environment linters and no unused-argument finding**;
- explicitly scoped one-module system check;
- one-file TauCeti-only scope, clean worktree, `git diff --check`, forbidden-construct scan, maximum
  **98 columns**, and 13 declarations with maximum raw span **39**.

This is selected local acceptance, not full verification or external CI. Direction A is selected for
integration because its 168-line product-factorization route is shorter and puts reusable helpers in
canonical `Pi.lean`; B remains an accepted independent alternative and is not stacked with A.
`smxz6vhly` ended solved with both alternatives accepted at 2026-12-22T21:52:44Z.
