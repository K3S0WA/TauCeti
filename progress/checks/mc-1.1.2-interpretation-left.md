# Independent source-and-statement fidelity review: MC §1.1.2, LEFT

**Direction:** `mc-derived-left-source-audit` (`m1`, `smxtk7f5c`, board direction `d1`)
**Verdict: ACCEPT.** No critical, major, minor, or cosmetic source-fidelity finding. The three public declarations are exactly the three left-derived declarations in the current roadmap `origin/main` `Suggested.lean`, and their proofs construct the stated mathematical objects. No change is requested.

This accepts the current canonical source on semantic/source-fidelity grounds only. It does **not** retroactively accept proof-run m1's rejected repeated-proof draft, replace compilation review, assert external CI, or make any open-uniqueness claim beyond the supplied Q2 evidence.

## 1. Exact snapshot and sources read

- Canonical HEAD: `4c25b118a5a8a0d214b6c50319e401dc3ff0b694`.
- `TauCeti/AlgebraicTopology/ModelCategory/LeftDerived.lean`: 140 lines, SHA256 `eea4ea50b15eb1670af3905015c63826bcbbcc1b57788caf7791a36592d76c3e`. The working file and HEAD blob have the same hash.
- `RightDerived.lean` was identity-checked only as snapshot context, not semantically reviewed in this LEFT direction: 108 lines, SHA256 `f7f3714e55a4aed30221341e62029e8cc1c85b429982a4f01483fdc62df8e000`.
- Supporting canonical sources read in full where relevant:
  - `Brown.lean`, SHA256 `688368ccd49234509b5f6b718ee8831cb4ac4ef31d9fdfffedc68794398d9cf3`;
  - `Quillen.lean`, SHA256 `8876ad6b37317c2d13fb8f01b1102119d05ff110071c8be006a8801d50ec342c`;
  - `DerivabilityStructure/Derives.lean`, SHA256 `58b10c9ddf25ee43745bf33c3e7916bd2afed8dd51eb8767850a4b6758a20634`.
- Roadmap `origin/main`: `90e9375ce0e8286100fc2269c314465a14050a20` (commit time `2026-12-18T21:11:20Z`). The local `HEAD` roadmap blobs were identical to `origin/main` for both files.
  - `ModelCategories/README.md`, content SHA256 `09cf6e8c9da94c6b978b9b86f69a8ed59b8083c9c06234465f085961eed9a47e`: §1.1.2 at lines 99–107; source definitions of total derived functors at lines 69–75; §1.1.3 and §2.1.3 read separately to avoid scope leakage.
  - `ModelCategories/Suggested.lean`, content SHA256 `e88e3d9a09ba278803d8f074badacb7782d4bdd7a9c9534fa46dc2ebdb837961`: exact left declarations at lines 89–113; later `exists_derived_adjunction` is expressly not part of this file's implementation.
- Pinned Mathlib: `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`; pinned toolchain `leanprover/lean4:v4.37.0`.
- Local standards read: all of `progress/RULES.md` and the top/20-rule list of `progress/MISTAKES.md`; the PR template was also read for the exact Q1–Q5 meanings.

A whitespace-normalized, declaration-header comparison (`theorem ... := by`) returned `normalized_statement_equal = True` for **all three** public declarations against `origin/main` `Suggested.lean`.

## 2. Ordinary-English reconstruction of every public result

### 2.1 `hasLeftDerivedFunctor_of_isLeftQuillen` (lines 62–71)

For model categories `C,D`, a left Quillen functor `F : C ⥤ D`, and **any** localization `L : D ⥤ H` at `weakEquivalences D`, the composite `F ⋙ L` has a genuine left derived functor relative to `weakEquivalences C`.

This is exactly the real proposition `(F ⋙ L).HasLeftDerivedFunctor (weakEquivalences C)`, with `L := LD` giving the requested `(F ⋙ LD)` form. Mathlib defines this class by a right Kan extension along the canonical localization `W.Q`; it is not merely `HasPointwiseLeftDerivedFunctor` and not merely existence at selected cofibrant objects. Consequently the existing named `Functor.totalLeftDerived` and `Functor.totalLeftDerivedCounit` are available. There is no bespoke unnamed derived functor.

### 2.2 `isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant` (lines 82–106)

Given localizations `LC` and `LD`, a functor `LF : HC ⥤ HD`, and a counit `α : LC ⋙ LF ⟶ F ⋙ LD`, the pair `(LF,α)` is a left derived functor relative to `weakEquivalences C` **if and only if** `α.app X` is an isomorphism for every object `X : C` satisfying `IsCofibrant X`.

The source, target, and counit direction are correct, and both implications are proved. There is no fibrancy assumption, no restriction to a separately constructed `Type` model, and no conversion of the iff into only a conditional helper.

### 2.3 `isLeftDerivedFunctor_comp_of_isLeftQuillen` (lines 117–129)

Starting with a left derived pair `(LF,α)`, postcomposition by an arbitrary functor `G : HD ⥤ E` again gives a left derived pair. Its counit is **exactly**

```lean
(Functor.associator LC LF G).inv ≫ Functor.whiskerRight α G
```

in that order. The inverse associator changes `LC ⋙ (LF ⋙ G)` to `(LC ⋙ LF) ⋙ G`; whiskering then maps to `(F ⋙ LD) ⋙ G`. No adjoint/right-adjoint hypothesis on `G` is hidden. This is the §1.1.2 absoluteness claim, not the distinct §1.1.3 composite-of-total-derived-functors result.

### 2.4 Identity example (lines 131–138)

For every model category `C`, the example constructs a local `IsLeftQuillen (𝟭 C)` by proving its two preservation fields with `simp`, then applies the public existence theorem at the canonical localization `(weakEquivalences C).Q`. It is an honest parametric non-vacuity witness for the assumptions and public API. It does not separately construct or advertise a `Type` model structure.

No public declaration proves or advertises the derived-adjunction result of §2.1.3, and none proves §1.1.3.

## 3. Statement, universe, import, and documentation audit

### Binders and universes

The source has independent object/morphism universes for `C,D`, independent universes for each localization codomain `H/HC/HD`, and a fresh independent pair for `E` in postcomposition. There is no forced common universe or smallness assumption. `CofibrantObject.mk X` requires `[IsCofibrant X]`, exactly supplied by the local `let _ : IsCofibrant X := hX`.

The focused `@#check` output (through `#check @...` syntax) showed only the intended binders: no extra model category on `HC/HD/H/E`, no pointwise derived premise, no fibrancy, and no hidden `G` hypothesis. In particular the composed result retains `[LF.IsLeftDerivedFunctor α (weakEquivalences C)]` exactly as in `Suggested.lean`.

### Imports and public exposure

- Public `IsCofibrant.lean` exposes the object predicate used in the public iff.
- Public Mathlib `Derived.LeftDerived` exposes `HasLeftDerivedFunctor`, `IsLeftDerivedFunctor`, and the existing named total-derived API.
- Public `Quillen.lean` exposes the genuine `IsLeftQuillen` class and `map_trivialCofibration`.
- Private `DerivabilityStructureCofibrant` supplies the full-subcategory left derivability structure.
- Private canonical `Brown.lean` supplies the accepted Brown→`Derives` theorem.
- Private canonical `DerivabilityStructure.Derives` supplies the generic absolute-postcomposition theorem.

These imports match actual use. Public result types do not depend on a private-only pointwise or `Derives` name. An ordinary downstream `import TauCeti.AlgebraicTopology.ModelCategory.LeftDerived`, without `import all`, successfully elaborated the three public `#check`s, the arbitrary-`LD` specialization, and the named total-derived counit once its required existence instance was in context.

### Docstrings

The module docstring's claims (existence, computation on cofibrant objects, arbitrary postcomposition, and preservation of trivial cofibrations feeding Brown) are all implemented. Each public theorem docstring states its actual hypotheses and conclusion. The iff docstring describes both proved directions accurately. The postcomposition docstring prints the counit in the correct order. The identity-example docstring matches its two-field proof and canonical `Q` application. There is no advertised unproved converse/generalization, missing promised conjunct, or later-section overclaim.

## 4. Proof-step audit

### 4.1 Sole Brown→`Derives` bridge: private lines 45–52

The only actual Brown construction in this file is

```lean
CofibrantObject.localizerMorphism_derives_comp F (weakEquivalences D) L ...
```

inside `derives_comp_of_isLeftQuillen`. For a cofibration `f` that is also a weak equivalence, `mem_trivialCofibrations_iff` packages the two proofs, the genuine `IsLeftQuillen.map_trivialCofibration F f` (defined in `Quillen.lean` lines 72–74 from `trivialCofibrations_le`) maps it to a trivial cofibration in `D`, and `.2` extracts its weak-equivalence component. This exactly transports the restricted input required by Brown; it does not assume Brown's conclusion or invent a new preservation axiom.

The canonical Brown theorem then applies `map_mem_of_weakEquivalence_of_isCofibrant` and localization inversion to weak equivalences in the full cofibrant subcategory. The helper is used at lines 67, 91, and 128 by all three public theorems. There is no repeated Brown derivation and no substitute public one-rewrite lemma.

### 4.2 Total existence: lines 66–71

1. Obtain `h : (CofibrantObject.localizerMorphism C).Derives (F ⋙ L)` from the shared helper.
2. Install `h.hasPointwiseLeftDerivedFunctor` locally as `(F ⋙ L).HasPointwiseLeftDerivedFunctor (weakEquivalences C)`.
3. Apply Mathlib's `Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor`.

Pinned Mathlib lines 87–91 of `PointwiseLeftDerived.lean` show that the final theorem constructs `HasLeftDerivedFunctor` with the field `hasRightKanExtension'`. Thus the pointwise statement is an intermediate proof step only; the public conclusion is total existence.

### 4.3 Cofibrant characterization: lines 90–106

- Forward: `hLF` is explicitly installed as the local class/proposition instance `LF.IsLeftDerivedFunctor α W_C`; `hX` is installed as `IsCofibrant X`. Then `h.isIso' α (CofibrantObject.mk X)` applies the generic `Derives` theorem.
- The `change` at lines 98–99 only unfolds the full-subcategory inclusion so that the object `(localizerMorphism C).functor.obj (CofibrantObject.mk X)` becomes `X`. Its comment is accurate.
- Converse: `h.isLeftDerivedFunctor_of_isIso α` reduces to every object `X` of `CofibrantObject C`; the conclusion is exactly `hα X.obj X.property`.
- The second `change` at line 105 is likewise only the underlying-object/full-subcategory conversion and has an accurate comment.

`CofibrantObject C` is `(cofibrantObjects C).FullSubcategory`; `mk X` is `⟨X, by assumption⟩`; the localizer's functor is the inclusion `ι` and its `map` is `rfl`. Hence these conversions do not introduce unchecked equality data. There is no `eqToHom`, `HEq`, `erw`, or fragile case-split repair.

### 4.4 Absolute postcomposition: lines 127–129

The proof obtains the same Brown witness and calls the existing generic theorem `h.isLeftDerivedFunctor_comp α G`. The canonical generic theorem's statement at `Derives.lean` lines 56–60 has exactly the same associator-inverse-then-whisker counit. Its proof uses derivedness of `F ⋙ G`, invertibility on cofibrant representatives, and functoriality; no verification is being delegated to an unnamed local construction. The repeated two-line `have h := derives_comp_of_isLeftQuillen F LD` is reuse of a shared lemma, not a repeated proof.

### 4.5 Non-vacuity and automation

The identity example is meaningful and constructs the actual relevant class before using canonical `Q`. The other two theorem schemas are also inhabited through Mathlib's existing `totalLeftDerived`/`totalLeftDerivedCounit` once the first theorem supplies their instance. The only local `simp` in this file proves the identity functor's two class fields; no simplifier output is being treated as a mathematical premise or unchecked equality witness.

## 5. Severity list and disposition

- **Critical/blocker:** none.
- **Major:** none.
- **Minor:** none.
- **Cosmetic:** none; no cosmetic change requested.
- **Review limitations, not source defects:** Q3 logical-necessity questions without established countermodels are explicitly `declined`; Q2 is supplied evidence only; this direction's first checker formulation failed and was corrected, as separately logged below.

The correction history is explicit: proof-run m1 was rejected for repeated proof despite compilation. The current canonical source factors that argument once into the private helper and invokes it in all three public theorems. This review finds that correction substantively complete.

## 6. Q1–Q5

### Q1 Mathlib duplicates — checked

Pinned-Mathlib name/content searches found no `IsLeftQuillen` declarations and none of the three target declarations or the private helper. Mathlib already has the genuinely more general infrastructure—`Derives.hasPointwiseLeftDerivedFunctor`, pointwise-to-total existence, and the `Derives` characterization—and Tau Ceti already has generic `Derives.isLeftDerivedFunctor_comp`. The new file **uses**, rather than duplicates, those results. Its new content is the model-category/left-Quillen-to-Brown bridge and its three exact roadmap specializations. None is a renamed one-line Mathlib theorem.

### Q2 Tau Ceti duplicates, main/open PRs — checked only on supplied evidence

Supplied evidence: #7256 is K3S0WA's own `Intention` for this target; the completed exact-name open-PR searches returned zero; there were no worker leases. This audit did not perform new open-PR searches and does not infer continuing open uniqueness; later claim movement is not ruled out. A read-only canonical source search found the three declarations only in `LeftDerived.lean`; the generic postcomposition theorem is in its natural existing home.

### Q3 Hypotheses — declined for unresolved logical-necessity items

No premise is silently deleted, weakened, or relocated. The following distinguishes statement data from a claim that every sufficient hypothesis is logically indispensable.

| Premise/binder | Disposition |
|---|---|
| Explicit `C,D,H,HC,HD,E,F,L,LC,LD,LF,α,G` and their `Category` instances | **needed to state** the displayed functors/natural transformations; no optional mathematical side premise is hidden. |
| `[ModelCategory C]`, `[ModelCategory D]` | **declined** as a necessity/countermodel claim under weaker category-with-classes assumptions. They are exact source premises and feed the actual weak-equivalence/cofibrant Brown machinery; proof usage alone is not called necessity. |
| `[IsLeftQuillen F]` | **declined** for logical necessity. It is the exact sufficient source hypothesis; this review does not falsely assert that no non-left-Quillen functor can ever have a derived functor. |
| `[LC.IsLocalization (weakEquivalences C)]` in the iff/composition theorems | **needed to state** Mathlib's `LF.IsLeftDerivedFunctor α W_C` class in this form. |
| `[L.IsLocalization ...]` in existence and `[LD.IsLocalization ...]` elsewhere | **declined** for a countermodel proving indispensability under a formally weaker premise. These are exact target-bindings and the proof genuinely uses localization inversion; no necessity claim is inferred from that use. |
| `[LF.IsLeftDerivedFunctor α W_C]` in postcomposition | **declined** for a concrete necessity countermodel. It is an exact explicit premise, not a proof-only typeclass inserted silently. |
| `IsCofibrant X` on the right of the iff | This is the roadmap's quantified criterion, not an added theorem premise. No stronger all-objects criterion is claimed; a separate formal necessity countermodel is **declined**. |
| Identity example's `IsLeftQuillen (𝟭 C)` | Constructed, not assumed. Its only ambient model-category premise is discussed above. |

There are therefore no counterfeit Q3 counterexamples and no retained-premise assertions based solely on “the proof uses it.”

### Q4 Section variables — checked

The ordinary downstream `#check @...` output confirms no accidental section-variable capture. All and only the intended model/category/localization/derived binders occur, with independent universes. Q4 has no `omit` requirement.

### Q5 Proofs of at most 50 lines — checked

The private bridge is lines 45–52 (8 lines including its signature), total existence's tactic proof is lines 66–71 (6), the iff proof is lines 90–106 (17), absolute postcomposition is lines 127–129 (3), and the identity proof is lines 135–138 (4). All are comfortably below 50 lines. Factoring the Brown argument satisfies the no-repeated-proof rule; no overlong proof needs a declined Q5 entry.

## 7. The six additional review lessons

1. **Never repeat proof — pass.** One private Brown→`Derives` helper is the sole construction and is used by all three results.
2. **No public one-Mathlib-rewrite substitute — pass.** No extra public rewrite/alias exists. The public results contain the actual roadmap statements and genuine Brown/derivability steps.
3. **Main/existence clauses complete — pass.** Total existence really yields `HasLeftDerivedFunctor`; the iff has both directions; postcomposition has its exact counit.
4. **Necessary imports/public exposure — pass.** Each import has a role, and an ordinary public-import consumer exposed all result types and the existing total-derived API.
5. **Nested lifting naming — n/a.** The file declares no lifting-closure operation and no `llp_rlp` name; nothing is renamed `rlp_llp`.
6. **Named data/hypotheses documented; no fake converse — pass.** No new structure definition is introduced. The named existing total-derived data remain usable, every premise is documented, and the only advertised converse is actually proved.

## 8. Top-20 recurring-rule dispositions

| # | Disposition |
|---|---|
| 1 | **Pass:** no weakening/addition/hiding; normalized signatures equal `Suggested.lean`. |
| 2 | **Pass:** all binders and both theorem directions compared with primary source. |
| 3 | **Pass:** only two documented definitional `change`s; no `eqToHom`/HEq/erw repair or automation-as-data. |
| 4 | **Pass/n/a:** no new structure definition; existing public total-derived API and identity witness checked. |
| 5 | **Pass as disclosed:** strict unresolved Q3 necessity is explicitly `declined`, not rationalized by proof usage. |
| 6 | **Pass:** existence uses existing named `totalLeftDerived` and counit, not hidden ad hoc data. |
| 7 | **N/a:** no lifting-closure declaration; `llp_rlp = T.rlp.llp` convention is untouched. |
| 8 | **Pass:** all hypotheses and both proven directions documented; no absent converse/generalization advertised. |
| 9 | **Pass:** the three actual target theorems, not merely the conditional private helper, are present. |
| 10 | **Pass:** model-specific wrappers are naturally placed; generic absoluteness remains in `DerivabilityStructure/Derives.lean`. |
| 11 | **Pass:** both `change`s have accurate full-subcategory-inclusion comments. |
| 12 | **Pass:** identity/canonical-`Q` non-vacuity is explicit; no separate `Type` construction is claimed; unresolved optional necessity is disclosed. |
| 13 | **Pass:** reuses genuine Brown, Mathlib pointwise/total results, and generic `Derives` postcomposition. |
| 14 | **Pass:** only legitimate local class installations; no fake global instance/typeclass workaround. |
| 15 | **Pass:** scope certified only for these three left results; Q2/open-uniqueness and Q3 limits stated. |
| 16 | **Pass with boundary:** actual Lean 4.37/pinned b19a33d used for the focused check; no broad rebuild claimed. |
| 17 | **Pass:** supplied scoped verifier is distinguished from this semantic audit and from programme records. |
| 18 | **Pass:** prior repeated-proof rejection is identified; this audit's failed test formulation is preserved, not hidden. |
| 19 | **Pass:** rejected m1 is not called accepted; initial failed checker log is not represented as a pass. |
| 20 | **Pass:** one topic only, with explicit repeated-proof and checker-test correction history; no §1.1.3/§2.1.3 expansion. |

## 9. Mechanical status: supplied receipt versus checks actually run here

### Supplied only, not rerun by this audit

The coordinator reports independent source compilation, focused builds, arbitrary-universe public-import consumers with allowed axioms, and the complete scoped four-file/779-line verifier `72c3f5662cc7...` with all six stages and 64 declarations/zero violations at base `1d6a8ac...`. Those are code-verification claims supplied with the task, **not** this audit's receipt and not evidence of source fidelity by themselves. This audit did not run a broad build or the scoped verifier.

### Focused checks actually run in this member area

Files:
- `.ultramath/smxtk7f5c/m1/PublicAudit.lean`, SHA256 `8793ea62fcd8b1d4adfafad5bc164347735c207da3eee865df6ef5e687da02e6`;
- `.ultramath/smxtk7f5c/m1/PublicAudit.initial-failure.log`, SHA256 `959c8c18dbfb26226115496b0e030a1f944a87c8df0f2b853ac1d036c23c297d`;
- `.ultramath/smxtk7f5c/m1/PublicAudit.final.log`, SHA256 `373d979c9e78fd0ff55ae710a7bc71510a162b4a43293f4d015d49bdd5c44dec`.

Command, using the required canonical script and an absolute file in this member area only:

```bash
python3 .skill/tauceti-contribute/scripts/tauceti.py --repo <canonical-root> \
  lake env lean <canonical-root>/.ultramath/smxtk7f5c/m1/PublicAudit.lean
```

Initial attempt: exit 1. My example mentioned `totalLeftDerived` in its result type before the required `HasLeftDerivedFunctor` instance had been installed, producing the appropriate `lean.synthInstanceFailed` at line 30. This was an error in the test, not a source mismatch. The complete output is retained in the initial-failure log (also the earlier `PublicAudit.log`). The test was corrected by making that existence instance an explicit section premise. Final run: **exit 0**; all three public `#check`s, the arbitrary-`LD` existence specialization, `Functor.totalLeftDerived`, and `Functor.totalLeftDerivedCounit` elaborated through ordinary public imports. No axioms, broad build, module build, or full verifier result is claimed from this run.

Final read-only status checks found no tracked changes under `TauCeti`, `.skill`, or the listed toolchain/Lake files. No canonical edit, push, PR/issue/comment, branch operation, toolpin/cache change, child swarm, or broad build was performed.
