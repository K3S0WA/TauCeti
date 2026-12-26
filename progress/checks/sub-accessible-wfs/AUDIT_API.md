# Read-only audit of `pr/sub-accessible-wfs` — direction B

## Scope and evidence

Audited the current programme versions of:

- `TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean` (583 lines;
  SHA-256 `5ab855bd5ff44fb745d24b23a9ef6881793736e6489489912d34062a72a3302f`);
- `TauCeti/CategoryTheory/MorphismProperty/Accessible.lean` (241 lines;
  SHA-256 `1a0ba153d865f2c6908f9b23d00a0517091eb5ca8d2c6cb5fc78072bd34d2b75`);
- `TauCeti/CategoryTheory/Presentable/AccessibleColimits.lean` (164 lines;
  SHA-256 `4c1c37ffb2cde1189855204b873b3ec04c4fc0f717ce724183e6621b62824e04`).

Line numbers below refer to those exact current sources, before the stated test cleanup.
The base is upstream `6b499472c3d0a85cfd01265ba898e62e04b82f77`; all three files are absent
there. The base and current manifest pin Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
I also read `AGENTS.md`, the requested `NOTES.md` revision, the WFS roadmap/Suggested file,
and the relevant pinned Mathlib sources. No source, branch, PR, issue or comment was changed or
created, and no Lean/Lake build or elaboration was run. This is not a compilation claim.

## Actionable findings

### B1. Q1: delete a one-call Mathlib wrapper

`CategoryTheory.SmallObject.isCardinalPresentable_arrowMk`
(`AccessibleFactorization.lean:62-68`) is exactly the specialization

```lean
Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) f
```

of `Mathlib/CategoryTheory/Presentable/Comma.lean:92-154`. Q1 expressly rejects a renamed
Mathlib lemma or one-line wrapper. Delete the wrapper and use
`Comma.isCardinalPresentable_mk` directly at `AccessibleFactorization.lean:317-318`.
The weaker `Comma` hypotheses are already the ones supplied by the surrounding section;
no new base-accessibility premise is needed.

### B2. Q1/reuse: collapse the duplicated uniform-cardinal and iteration arguments

Two layers of duplication occur here.

1. `CategoryTheory.exists_isCardinalAccessibleCategory_and_isCardinalPresentable`
   (`AccessibleColimits.lean:140-160`) repeats the proof of
   `ObjectProperty.le_isCardinalPresentable`
   (`Mathlib/CategoryTheory/Presentable/LocallyPresentable.lean:118-134`): choose a
   cardinal for each object, take a regular bound, and raise presentability. The existing
   lemma applies directly to `ObjectProperty.ofObj X`; smallness of that property is already
   an instance for a small index type.
2. After obtaining the two endpoint instances,
   `exists_isCardinalAccessible_llp_rlpFactorizationData_Z`
   (`AccessibleFactorization.lean:507-523`) repeats the body of
   `llp_rlpFactorizationData_Z_isCardinalAccessible` (`:470-481`), including its iteration
   conclusion, instead of calling it.

The general factorization lemma does **not** assume `IsCardinalAccessibleCategory C κ`.
Consequently the extra `hC` conjunct from the custom uniformization lemma is unnecessary.
The whole proof at `:507-523` can have the following shape (source-level suggestion, not
compiled here):

```lean
  obtain ⟨κ', hκ', hP⟩ := ObjectProperty.le_isCardinalPresentable.{w}
    (ObjectProperty.ofObj
      (Sum.elim (fun f : I.toSet ↦ f.val.left) (fun f : I.toSet ↦ f.val.right)))
  let _ : Fact κ'.IsRegular := hκ'
  let _ (f : I.toSet) : IsCardinalPresentable f.val.left κ' :=
    hP _ ⟨Sum.inl f⟩
  let _ (f : I.toSet) : IsCardinalPresentable f.val.right κ' :=
    hP _ ⟨Sum.inr f⟩
  exact ⟨κ', hκ', llp_rlpFactorizationData_Z_isCardinalAccessible I κ'⟩
```

Then delete `exists_isCardinalAccessibleCategory_and_isCardinalPresentable`
(`AccessibleColimits.lean:136-162`), whose only current consumer is the replaced call at
`AccessibleFactorization.lean:514`, and remove the now-unused
`Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas` imports at
`AccessibleColimits.lean:8` and `AccessibleFactorization.lean:9`.
This both reuses the pinned API and removes an unnecessary public declaration.

### B3. API placement: the general colimit declarations have the wrong namespace

`AccessibleColimits.lean:27` opens `CategoryTheory.SmallObject`, and the declarations at
`:38`, `:55`, `:64`, `:75`, `:111`, and `:125` use a `Functor.` prefix. Their full names are
therefore:

- `CategoryTheory.SmallObject.Functor.colimitPreservePointIso`;
- `CategoryTheory.SmallObject.Functor.colimitPointwiseIso`;
- `CategoryTheory.SmallObject.Functor.colimitPostIso`;
- `CategoryTheory.SmallObject.Functor.colimitPostIso_hom`;
- `CategoryTheory.SmallObject.Functor.isCardinalAccessible_colimit`;
- `CategoryTheory.SmallObject.Functor.isCardinalAccessible_of_isColimit`.

These are general functor/colimit results, not SmallObject-specific APIs. Move them out of
`namespace SmallObject` so their names are `CategoryTheory.Functor.*`. This is the natural
home required by rules 10/19/30 and gives the expected dot-notation namespace. No external
use of the `SmallObject.Functor` spelling was found in the current programme. The calls in
`AccessibleFactorization.lean` are already of the form `Functor.isCardinalAccessible_*` and
remain meaningful after the move.

### B4. Rule 31: module docstrings do not state all hypotheses

- `AccessibleFactorization.lean:21-27` gives a proof outline but omits the smallness of `I`,
  local presentability, regularity of `κ`, and the two endpoint-presentability hypotheses.
  State the actual results: for small `I` in a locally presentable category the named
  small-object middle functor is accessible; for regular `κ` with both endpoints of every
  generator `κ`-presentable it is `κ`-accessible; at `ℵ₀` it preserves filtered colimits of
  size `w`. Move the squares/coproducts/pushout/iteration outline to an ordinary comment.
- `AccessibleColimits.lean:12-17` omits regularity, the uniform `κ`, and the colimit-existence
  hypotheses of `Functor.isCardinalAccessible_colimit` and
  `Functor.isCardinalAccessible_of_isColimit`. If B2 is adopted, delete the second sentence
  together with the uniformization helper. Otherwise it must also include the local
  presentability and small-family hypotheses and the category-accessibility conjunct.

### B5. Rule 32: unjustified `@[expose]` attributes

The attributes at `Accessible.lean:49`, `:88`, `:99`, and `:128` need removal unless a
specific statement requiring definitional unfolding is cited:

- `IsAccessibleWFS` already has introduction and projection APIs;
- `IsAccessibleWFS.functorialFactorizationData` and `IsAccessibleWFS.factorizationData`
  have statements that do not need their bodies;
- `isomorphismsTopFactorizationData` already has the `Z`, `i_app`, and `p_app` component
  lemmas at `:139-151`, proved by `rfl`, which is exactly the rule-32 alternative.

In particular, the docstring at `:86-87` says exposure makes the factorization available to
downstream definitions. Downstream use is not a statement-level need for the body, and the
identified production consumers use the public projection/accessibility API.

### B6. Rule 7: the identity WFS should be an instance

`isWeakFactorizationSystem_isomorphisms_top` (`Accessible.lean:155-176`) proves the class
`IsWeakFactorizationSystem (isomorphisms C) ⊤` but is declared as a `lemma`. Make it an
`instance`, consistently with upstream `isWeakFactorizationSystem_llp_rlp`; its hypotheses
are already instance-implicit and the result is a safe, specific instance. This is separate
from the deliberately lemma-form accessibility results, where instance safety/cost must be
considered individually.

## Test-only declarations and retained API decisions

### Required cleanup already described in the task

After the stated deletions, also remove stale references/imports:

- `AccessibleFactorization.lean:541-579`: `emptyToUnitMorphismProperty`, the three local
  `emptyToUnit_*` instances, and the two anonymous examples are all test-only. Remove the
  now-unused `Mathlib.CategoryTheory.Presentable.Type` import at `:11`.
- `Accessible.lean:115-124`: `isAccessibleWFS_emptyToUnitMorphismProperty` is test-only.
  Delete its module-docstring bullet at `:32-33` as well.
- `Accessible.lean:191-193`: the anonymous `Type 0` example is test-only.
- `Accessible.lean:195-239`: the entire `AccessibleWFSChecks` namespace is test-only:
  `boolUnitArrow`, `boolUnitFactorization`, `isAccessibleWFS_type_zero`, and the six
  `boolUnitArrow_factorization_*` lemmas.
- After those deletions, `Mathlib.CategoryTheory.Presentable.Type` at `Accessible.lean:9`
  is unused. `Mathlib.CategoryTheory.Presentable.Comma` at `:8` is still used by the retained
  identity-left accessibility result and should stay if that result stays.

Only the stated deletions leave approximately 889 lines across the three files, below the
line-count limits.

### `IsAccessibleWFS` is justified

`CategoryTheory.MorphismProperty.IsAccessibleWFS` at `Accessible.lean:50-52` is the literal
roadmap §3.2.1 definition, and `isAccessibleWFS_of_isSmall` at `:107-113` is the literal
§3.2.2 theorem. The existential is over factorization data whose **actual** `Z` is
accessible; it is not a supplied global factorization or an AWFS structure.

The chosen-witness/projection API is not merely test scaffolding. Production consumers use:

- `IsAccessibleWFS.exists_functorialFactorizationData` and `.isLocallyPresentable` in
  `AlgebraicTopology/ModelCategory/Accessible.lean:83-85,108,119`;
- `.functorialFactorizationData` and `.isWeakFactorizationSystem` in
  `MorphismProperty/Accessible/Comma.lean:397-411`;
- `.functorialFactorizationData_Z_isAccessible` in
  `MorphismProperty/Accessible/{Pi,Comma}.lean` and `AlgebraicTopology/ModelCategory/Pi.lean`.

Likewise `llpRlpFactorizationData` has a production consumer in
`MorphismProperty/RightGenerated.lean:47-85`. These uses support retaining the core API.
The `mk`/`of` forms package respectively the existential and an explicit witness; no existing
Mathlib or upstream declaration duplicates them.

### The generic `isomorphismsTop` block is not test-only

`isomorphismsTopFactorizationData`, its three component lemmas,
`isWeakFactorizationSystem_isomorphisms_top`,
`isomorphismsTopFactorizationData_Z_isAccessible`, and
`isAccessibleWFS_isomorphisms_top` have production uses in
`MorphismProperty/AlgebraicIdentity.lean`, `MorphismProperty/Accessible/Pi.lean`, and
`MorphismProperty/Accessible/Comma.lean`. Thus they should not be swept into the
Bool/`emptyToUnit` test deletion. They also provide a generic named non-vacuity witness for
§3.2.1. The PR description should give this supporting scope explicitly; if the branch is
intended to contain proof dependencies of the four targets only, then this block belongs in
its later consumer branch instead. It is not a duplicate of anything found on pinned Mathlib,
upstream main, or the neighboring open WFS PRs inspected.

## Q1–Q5 block supported by this direction

- **Q1 Mathlib duplicates: changed** — B1 removes a direct `Comma.isCardinalPresentable_mk`
  wrapper; B2 reuses `ObjectProperty.le_isCardinalPresentable` and the already-declared
  cardinal-accessibility theorem. Exact-name and related-formula searches of pinned Mathlib
  found no other duplicate in the reviewed declarations.
- **Q2 Tau Ceti duplicates, on main and in open PRs: declined** — upstream `6b499472c3`
  contains none of the three files or their exact declarations. Targeted live searches found
  no accessible-WFS competitor; inspected #66093 (induced WFS/retracts), #69364 (factorization
  endofunctors), #69366 (accessible completeness), #70402 (accessible products), and #66097
  (small object argument) and found distinct APIs. This is not an exhaustive added-line scan
  of all roughly 2,600 open PRs; the final PR must run one or retain `declined`.
- **Q3 Hypotheses: declined** — necessary-hypothesis counterexamples are direction A's task;
  this direction makes no hypothesis-counterexample claim. B2's unused `hC` is a proof-local
  artifact, not a retained theorem hypothesis.
- **Q4 Section variables: declined** — all section blocks and the explicit `omit` commands at
  `AccessibleFactorization.lean:49,62,88,119,135,140` were source-inspected, with no obvious
  stray binder. Elaborated `#check @...` signatures were not available under the no-Lean
  constraint, so this is not a complete Q4 certification.
- **Q5 Proofs of at most 50 lines: checked** — source-level declaration/proof spans are all
  at most 35 lines; the longest is `Functor.colimitPostIso_hom`
  (`AccessibleColimits.lean:75-109`). No line in the three current files exceeds 100 columns.
  The proposed simplifications only shorten proofs.

## Verification boundary

No Lean/Lake command was run, no compilation or instance-search success is asserted, and no
hypothesis counterexample is claimed. The open-PR result is deliberately scoped. The findings
B1–B6 and the test/API classification are established by source comparison and exact
declaration locations, not by a new build receipt.
