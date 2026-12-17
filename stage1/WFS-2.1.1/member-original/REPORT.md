# WeakFactorizationSystems §2.1.1 — verification report

## Deliverable

`SmallObjectArgument.lean` is a self-contained, local **not-for-submission** proof. It declares exactly one theorem, in the normal API namespace `CategoryTheory.MorphismProperty`:

```lean
theorem hasSmallObjectArgument_of_isLocallyPresentable [IsLocallyPresentable.{w} C]
    (I : MorphismProperty C) [I.IsSmall.{w}] : HasSmallObjectArgument.{w} I
```

The section context is exactly `{C : Type u} [Category.{v} C]`, with `universe w v u`. The fully qualified name is `CategoryTheory.MorphismProperty.hasSmallObjectArgument_of_isLocallyPresentable`.

## Source fidelity

The statement is hypothesis-for-hypothesis the roadmap `Suggested.lean` statement, with only the requested namespace adaptation:

- locally presentable category: `[IsLocallyPresentable.{w} C]`, with no added colimits/presentability assumptions;
- small set of maps: `(I : MorphismProperty C) [I.IsSmall.{w}]`;
- conclusion: `HasSmallObjectArgument.{w} I`;
- no `TauCetiRoadmap` namespace, no auxiliary hypotheses, and no altered definition.

The proof follows README §2.1.1. Each arrow in `I.toSet` has a presentable source, via the `IsPresentable` instance of an accessible category. A regular `κ'` is chosen strictly above the whole small family of presentability cardinals using `HasCardinalLT.exists_regular_cardinal_forall`. Cardinal monotonicity makes every source `κ'`-presentable. Since `κ'.ord.ToType` is `κ'`-filtered, `preservesColimitsOfShape_of_isCardinalPresentable` supplies the preservation field of `IsCardinalForSmallObjectArgument`; local presentability and smallness infer its other fields. Packaging this witness proves `HasSmallObjectArgument`.

## Checks run

All Lean commands were run from the main checkout on branch `programme`, with the supplied helper (no dependency rebuild):

```text
python3 .skill/tauceti-contribute/scripts/tauceti.py lake env lean --version
Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release)

python3 .skill/tauceti-contribute/scripts/tauceti.py lake env lean .ultramath/smxre905c/m2/SmallObjectArgument.lean
exit code 0; no output or warnings
```

For the signature and axiom audit, the following commands were temporarily appended after the unchanged theorem, checked, and then removed:

```lean
#check @CategoryTheory.MorphismProperty.hasSmallObjectArgument_of_isLocallyPresentable
#print axioms CategoryTheory.MorphismProperty.hasSmallObjectArgument_of_isLocallyPresentable
```

Output (same command and helper, exit code 0):

```text
@CategoryTheory.MorphismProperty.hasSmallObjectArgument_of_isLocallyPresentable : ∀ {C : Type u_3}
  [inst : CategoryTheory.Category.{u_2, u_3} C] [CategoryTheory.IsLocallyPresentable.{u_1, u_2, u_3} C]
  (I : CategoryTheory.MorphismProperty C) [CategoryTheory.MorphismProperty.IsSmall.{u_1, u_2, u_3} I],
  I.HasSmallObjectArgument
'CategoryTheory.MorphismProperty.hasSmallObjectArgument_of_isLocallyPresentable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

A source scan found no `sorry`, new `axiom`, `native_decide`, `set_option`, `unsafe`, or `meta` declaration. `git status --short --untracked-files=no` was empty, confirming no tracked main-checkout edits.

## Quality and nonvacuity review

- Q1/Q2: searched mathematical content through Mathlib's `Presentable`, `SmallObject`, and `RelativeCellComplex` APIs and all local `IsCardinalForSmallObjectArgument` occurrences. Only specialized constructors were found; there is no general locally-presentable theorem in the pinned Mathlib or TauCeti checkout. Upstream PR #59133 is the expressly permitted duplicate for this local dependency test; it was not fetched, read, or copied. Other open PRs were not searched because this artifact is explicitly not for submission.
- Q3: `Category C` is needed to state the theorem. `IsSmall` cannot be dropped: any `HasSmallObjectArgument I` witness itself yields `IsSmall I` through its cardinal structure. Local presentability supplies both the uniform presentability witnesses and required colimits; without it, the empty category with its small empty morphism property lacks the initial object required by the `HasCoproducts` field. No assumption was added or weakened.
- Q4: the only section variables are `C` and its category instance, both used in the exact public statement.
- Q5: the single proof body is under 25 lines, with no proof over 50 lines and no extracted private helper.
- Concrete instance: `C = Type u` with the roadmap's one-map family `∅ ⟶ *`; Mathlib has `IsLocallyPresentable (Type u)`, and `MorphismProperty.isSmall_ofHoms` proves smallness of this non-degenerate family. Thus the class hypotheses are satisfiable and the theorem is not vacuous.

## Not run / uncertainties

A full TauCeti build, CI suite, and separate environment-linter run were not performed; the deliverable was checked directly with the pinned toolchain as shown above. The final source passed that direct check without warnings. There is no known mathematical or statement-fidelity uncertainty. The body of upstream PR #59133 was deliberately not inspected, so no textual comparison with that PR is claimed.
