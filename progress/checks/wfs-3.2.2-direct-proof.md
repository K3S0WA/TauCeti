# WFS §3.2.2 — direct named-factorization candidate

## Outcome and deliverables

The complete candidate is
`overlay/TauCeti/CategoryTheory/MorphismProperty/Accessible.lean`.
It is the canonical file plus exactly two public imports, module-documentation entries, and two
public theorems. `Accessible.patch` is the 48-line diff against the canonical file.

The main result is the exact source statement:

```lean
theorem isAccessibleWFS_of_isSmall [IsLocallyPresentable.{w} C] (I : MorphismProperty C)
    [I.IsSmall.{w}] : IsAccessibleWFS.{w} I.rlp.llp I.rlp := by
  let _ : HasSmallObjectArgument.{w} I :=
    hasSmallObjectArgument_of_isLocallyPresentable I
  exact IsAccessibleWFS.of inferInstance (isWeakFactorizationSystem_of_hasSmallObjectArgument I)
    (llpRlpFactorizationData I) (llp_rlpFactorizationData_Z_isAccessible I)
```

The named public concrete corollary is
`isAccessibleWFS_emptyToUnitMorphismProperty`. Its result is on `Type w`, with both occurrences
of the generator explicitly written `emptyToUnitMorphismProperty.{w}`. Without these annotations
Lean generalizes a second, unconstrained category universe.

```lean
theorem isAccessibleWFS_emptyToUnitMorphismProperty :
    IsAccessibleWFS.{w} emptyToUnitMorphismProperty.{w}.rlp.llp
      emptyToUnitMorphismProperty.{w}.rlp := by
  let _ : emptyToUnitMorphismProperty.{w}.IsSmall.{w} :=
    emptyToUnitMorphismProperty_isSmall
  exact isAccessibleWFS_of_isSmall emptyToUnitMorphismProperty.{w}
```

`Downstream.lean` has only the ordinary import
`import TauCeti.CategoryTheory.MorphismProperty.Accessible` and proves the same concrete result
by applying this public corollary. It also contains the focused `#check` and `#print axioms`
commands whose actual output is in `logs/downstream-checks.log`.

## Q1–Q5 mathematical and source review

### Q1 — source/target identity and duplicate audit

* `Suggested.lean` lines 40–44 and README lines 188–200 were read directly. The binders and
  conclusion above agree token-for-token in mathematical content: universe `w`, existing `C` and
  `[Category.{v} C]`, `[IsLocallyPresentable.{w} C]`, `(I : MorphismProperty C)`, `[I.IsSmall.{w}]`,
  and `IsAccessibleWFS.{w} I.rlp.llp I.rlp`.
* No hypothesis is added, removed, weakened, or moved. In particular there is no factorization
  parameter, AWFS premise, regular-cardinal premise/equality, endpoint-presentability premise,
  `lFun`/`rFun` equality, or replacement of `I.rlp.llp` by `I`.
* `git grep` on supplied Tau Ceti main `29f3df25f8ea30b06c34d3f8eeb97136f1b83b55` found no
  `IsAccessibleWFS` or `isAccessibleWFS_of_isSmall`; that commit predates the local dependency
  file. The local canonical file at HEAD `b0a1546d74e811fc1ba7b1a5678e1a7f89491236`
  likewise had neither new theorem. See `logs/source-audit.log`.
* The added imports are the two existing homes named in the task. A direct Tau Ceti import DFS
  gives five modules and no cycle; see `logs/source-audit.log`.

### Q2 — §3.2.1 clauses and named witness

`IsAccessibleWFS.of` packages exactly the three clauses in §3.2.1:

1. `inferInstance` supplies `IsLocallyPresentable.{w} C` from the original premise.
2. `isWeakFactorizationSystem_of_hasSmallObjectArgument I` supplies
   `IsWeakFactorizationSystem I.rlp.llp I.rlp`.
3. `llpRlpFactorizationData I` and `llp_rlpFactorizationData_Z_isAccessible I` supply one named
   `F : FunctorialFactorizationData I.rlp.llp I.rlp` and accessibility of its actual `F.Z`.

The third clause is not about either factor endofunctor `lFun` or `rFun`. The WFS proof and the
accessibility of the middle functor are deliberately separate arguments. The proof uses the named
construction directly with `.of`; it does not start from the shorter existential corollary or hide
a new choice. The existing `exists_llp_rlpFactorizationData_isAccessibleZ` is only checked in the
downstream API audit, not used as the main proof.

The concrete generator is non-empty: its source definition is `ofHoms` indexed by `PUnit`, with
the unique inclusion `PEmpty ⟶ PUnit`. It is not an empty-property/non-vacuity trick.

### Q3 — hypothesis audit

* Local presentability cannot be dropped. Mathematically, take the empty category and the small
  empty morphism property. The category has no initial object, hence is not cocomplete and not
  locally presentable; the conclusion cannot hold because its first clause asserts precisely
  local presentability.
* **Arbitrary non-small `I`: declined.** I did not derive a counterexample to that stronger
  assertion and do not claim one. Smallness is used by both the small-object argument and the
  accessible iteration theorem. Moreover, the source's `I = ⊤` example on sets is non-small yet
  still gives an accessible system, so it shows only that smallness is not necessary, not that
  the premise can universally be removed. The exact sufficient statement is retained.

### Q4 — binders, instances, and universes

`#check @isAccessibleWFS_of_isSmall` confirms that the only category/local-presentability/I/
smallness binders are those in the source. `Category.{v} C` is the existing section variable.
The local `HasSmallObjectArgument.{w} I` is proved from the two existing premises by
`hasSmallObjectArgument_of_isLocallyPresentable`; it is not a new premise or global instance.
All colimit, local-smallness, regular-cardinal, and endpoint-presentability structure required by
the construction remains inside the already accepted dependencies. In particular the proof does
not identify the independently chosen `I.smallObjectκ` with the cardinal later used for `Z`.

The concrete corollary has no premises. Local presentability of `Type w` is inferred from the
existing instance. The declaration `emptyToUnitMorphismProperty_isSmall` is a `local instance` in
`AccessibleFactorization`: its registration is source-local, but the named proof constant is
publicly referenceable. The corollary therefore reinstalls only that proof in a local `let`; it
adds no global instance and uses no synthesis workaround. `logs/smallness-name-probe.log` checks
this exact name, type, and axioms.

### Q5 — surface and proof audit

No new definition or data object is introduced. The main proof is four tactic lines and the
concrete proof is three. The candidate has zero lines over 100 columns, uses standard `module` /
`public import` / `public section` headers, and has only mathematical public documentation.
`rg` found no `sorry`, `admit`, new `axiom`, `native_decide`, `set_option`, `unsafe`, compatibility
alias, meta declaration, `HEq`, `erw`, or `eqToHom` in the complete candidate. See
`logs/style-and-source-audit.log`.

Both new theorems print exactly `[propext, Classical.choice, Quot.sound]`; neither prints
`sorryAx`. The concrete generator has no extra cardinal or AWFS premise in the printed type.

## Focused verification performed

All Lean invocations used `.skill/tauceti-contribute/scripts/tauceti.py lake env` and its pinned
Lean 4.37.0 toolchain. A member-only `lib` was prepended inside that environment because the
wrapper intentionally clears external `LEAN_PATH`. No bare system Lean was used.

1. Four missing direct Tau Ceti dependency modules were compiled only into the member directory:
   `Presentable.SmallObjectArgument`, `Presentable.AccessibleColimits`,
   `SmallObject.WeakFactorizationSystem`, and `SmallObject.AccessibleFactorization`.
   Log: `logs/dependencies.log`.
2. The complete replacement candidate was checked under its real module root with `lean -R
   .ultramath/smxsvad41/m2/overlay`, producing member-only output. Exit 0, no diagnostics:
   `logs/full-candidate.log`.
3. The candidate artifacts were copied to the member overlay, and `Downstream.lean` was checked
   using only its ordinary canonical-module import. Exit 0; all requested checks and axiom output:
   `logs/downstream-checks.log`.
4. The checked and imported candidate `.olean` files have identical SHA-256 hashes:
   `logs/artifact-sha256.log`.

This is focused evidence only. I did **not** run a full library build, `lake test`, `lake lint`,
or any `--iofail` verification, and do not claim a full passing receipt. No canonical source,
programme record, pin, tool, dependency cache, or other member's file was changed. Disk free after
checks was 47 GiB.

## Failure history (preserved)

* `probe.log`: the first import failed because `AccessibleFactorization.olean` was absent.
* `probe-with-member-deps.log` and `probe-overlay.log`: setting up the member-only overlay first
  exposed a missing mirrored `Accessible.olean`, then its `.olean.server` companion. These were
  overlay-artifact issues, not mathematical failures.
* `probe-overlay-complete.log`: the suggested core verbatim failed to synthesize
  `HasSmallObjectArgument`; the concrete `unfold` failed; and the unannotated corollary generalized
  an extra universe. The logged `sorryAx` entries are artifacts of these elaboration errors and
  were not accepted.
* `probe-derived-instance.log`: deriving `HasSmallObjectArgument` fixed the main theorem (already
  with clean axioms), but bare smallness `infer_instance` still failed for the concrete generator.
* `smallness-probe.log`: `dsimp`, `unfold`, `with_unfolding_all`, `change`, and `apply
  isSmall_ofHoms` all failed because `emptyToUnitMorphismProperty`'s body is not exposed across
  modules. This ruled out opaque-unfolding workarounds.
* `smallness-name-probe.log`: the named source-local instance proof was then checked directly and
  used locally, yielding `probe-success.log` with both theorems clean.
* `source-audit.log` also records an audit-helper Python indentation typo; the corrected style
  checks are separately saved in `logs/style-and-source-audit.log`.
