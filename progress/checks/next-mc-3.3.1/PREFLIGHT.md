# ModelCategories §3.3.1 preflight — 2026-12-21T23:20Z

Canonical `ModelCategoryTheory/ModelCategories/README.md:401–405` asks for `IsLeftProper` (pushout
of a weak equivalence along a cofibration), `IsRightProper` (the dual pullback statement), the exact
right-proper `C` versus left-proper `Cᵒᵖ` equivalence, and left/right properness on both `Over` and
`Under` categories. `Suggested.lean:187–197` gives the precise `IsPushout`/`IsPullback` class fields.

Fresh upstream main is `24869322a9108e15c50b3b1279c6d286145f1907`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. No ModelCategory file changed from the preceding
projective base `c3f54c2e8b4c61f172fb7429e824067a355e3128`, where the target names and statements
are absent. Mathlib supplies `ModelCategory.over`, `ModelCategory.under`
(`ModelCategory/Over.lean:219,223`) and the opposite model structure (`Opposite.lean:54`), plus the
underlying class iff lemmas. No existing `IsLeftProper`/`IsRightProper` declaration was found.

Exact open-PR searches for `IsLeftProper`, `IsRightProper` and `ModelCategory.over` returned zero.
Broad left/right proper results concerned unrelated mathematics. Exact Intention searches returned
no other claimant; the `ModelCategories`/`3.3.1` result is own #7256 (ownership confirmation, not a
collision). After those checks GitHub's anonymous search API returned 403 rate-limit responses for
later projective-name refreshes. No alternate search route was used to evade that limit; the earlier
recorded projective preflight remains the open-PR evidence for that package.

Allocated clean worktrees at the exact new base with the canonical shared package pin:

- Direction A: `pr/properness-over-under`, `../verify-properness`;
- Direction B: `al/properness-over-under`, `../verify-properness-alt`.

Direction A is direct pushout/pullback and comma-category transport. Direction B independently seeks
a reusable opposite/forgetful-structure formulation but must discharge exactly the same definitions,
iff and all four Over/Under conclusions without extra hypotheses. Both must use actual class-valued
instances where appropriate, include ordinary public-import consumers, and satisfy the 50-line Q5
limit and the current no-anonymous-example rule. At allocation there are 35 GiB free, above the
15/10 GiB start/floor gates. Launch is the next action in the current turn.
