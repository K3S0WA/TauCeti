# Independent source-and-statement fidelity review: Model Category Theory §1.1.2, right-derived dual

## Verdict and exact reviewed identities

**ACCEPT** the exact hashed `TauCeti/AlgebraicTopology/ModelCategory/RightDerived.lean` on mathematical
source fidelity and proof semantics. No source change, cosmetic or otherwise, is requested. This is a
right-derived verdict, not a verdict on `LeftDerived.lean`, on the whole of §1.1.2, or on §1.1.3/§2.1.3.

Reviewed canonical HEAD: `4c25b118a5a8a0d214b6c50319e401dc3ff0b694`.

| File | Lines | SHA-256 |
|---|---:|---|
| `TauCeti/AlgebraicTopology/ModelCategory/RightDerived.lean` | 108 | `f7f3714e55a4aed30221341e62029e8cc1c85b429982a4f01483fdc62df8e000` |
| `TauCeti/AlgebraicTopology/ModelCategory/LeftDerived.lean` (cross-check only) | 140 | `eea4ea50b15eb1670af3905015c63826bcbbcc1b57788caf7791a36592d76c3e` |
| `TauCeti/AlgebraicTopology/ModelCategory/Brown.lean` | 144 | `688368ccd49234509b5f6b718ee8831cb4ac4ef31d9fdfffedc68794398d9cf3` |
| `TauCeti/AlgebraicTopology/ModelCategory/Quillen.lean` | 387 | `8876ad6b37317c2d13fb8f01b1102119d05ff110071c8be006a8801d50ec342c` |
| `TauCeti/CategoryTheory/Localization/DerivabilityStructure/Derives.lean` | 191 | `58b10c9ddf25ee43745bf33c3e7916bd2afed8dd51eb8767850a4b6758a20634` |

The primary source was read at roadmap `origin/main` commit
`90e9375ce0e8286100fc2269c314465a14050a20`, rather than relying on the different roadmap checkout HEAD.
At that ref, README SHA-256 is `09cf6e8c9da94c6b978b9b86f69a8ed59b8083c9c06234465f085961eed9a47e`
and `Suggested.lean` SHA-256 is
`e88e3d9a09ba278803d8f074badacb7782d4bdd7a9c9534fa46dc2ebdb837961`.
The actual pinned Mathlib source has commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`;
`lean-toolchain` is `leanprover/lean4:v4.37.0`.

## Primary-source comparison and ordinary-English reconstruction

README §1.1.2 requires pointwise derivation on the appropriate objects, the characterization of a derived
pair by invertibility there, and absoluteness under arbitrary postcomposition, followed by: “Dually for
right derived functors, computed on fibrant objects.” `Suggested.lean` gives exactly three left-derived
headline declarations; the right file implements their genuine duals. In particular, the left-to-right
mapping is not a renaming exercise: `F : C ⥤ D` becomes `G : D ⥤ C`, the left counit direction becomes a
right unit, cofibrants become fibrants, and `LF` becomes `RG : HD ⥤ HC`.

### 1. Total existence — lines 57–66

For model categories `C` and `D`, a right Quillen functor `G : D ⥤ C`, and any functor `LC : C ⥤ HC`
which localizes `weakEquivalences C`, the composite `G ⋙ LC` has a **total right derived functor** with
respect to `weakEquivalences D`. In ordinary categorical language, its left Kan extension along the
canonical localization of `D` exists. The public conclusion is exactly
`(G ⋙ LC).HasRightDerivedFunctor (weakEquivalences D)`, not merely pointwise existence and not an unnamed
functor chosen in this file. The internally proved pointwise statement supplies the total one; it does not
replace it.

### 2. Fibrant-unit characterization — lines 68–89

With `LD` and `LC` localizing the weak equivalences of `D` and `C`, respectively, an arbitrary
`RG : HD ⥤ HC` and **unit**

`β : G ⋙ LC ⟶ LD ⋙ RG`

form a right derived functor of `G ⋙ LC` along `LD` if and only if `β.app X` is an isomorphism for every
fibrant object `X : D`. This includes both implications. The arrow really is
`G ⋙ LC ⟶ LD ⋙ RG`; it is not the left-derived counit `LD ⋙ RG ⟶ G ⋙ LC`, and the quantifier is over
fibrant objects of the source `D`, not cofibrant objects or objects of `C`.

### 3. Arbitrary postcomposition — lines 91–106

If `(RG, β)` is already a right derived functor as above, then for **every** functor `H : HC ⥤ E`, without
any adjoint hypothesis, `(RG ⋙ H)` is a right derived functor with respect to `weakEquivalences D`, using
exactly the unit

`Functor.whiskerRight β H ≫ (Functor.associator LD RG H).hom`.

Componentwise, this first applies `H` to `β`, then uses the associator to identify
`(LD ⋙ RG) ⋙ H` with `LD ⋙ (RG ⋙ H)`. The order and the `.hom` are correct. This is not the left-derived
formula with an associator inverse.

There is no additional declaration or docstring claim about composition of total derived functors
(§1.1.3), derived adjunctions (§2.1.3), or a separately constructed `Type` model.

## Binder, universe, type, and import audit

- `C` and `D` have independent object universes `u,u'` and morphism universes `v,v'`; each has its own
  `ModelCategory` instance. `HC`, `HD`, and `E`, where needed, likewise have independent universes. No
  universe equality, `ULift`, smallness, or common-universe premise is introduced.
- The localization instances are present exactly where the derived-functor classes require them. In
  particular, `IsRightDerivedFunctor β (weakEquivalences D)` itself has
  `[LD.IsLocalization (weakEquivalences D)]` as an instance parameter in pinned Mathlib, so this is not an
  optional wrapper around a pointwise-only predicate.
- The postcomposition premise `[RG.IsRightDerivedFunctor β (weakEquivalences D)]` is explicit. `H` is
  entirely arbitrary; no `H.IsLeftAdjoint`, fibrancy, cofibrancy, or left-Quillen premise is hidden.
- Brown and Quillen are public imports. Brown publicly exposes the right-derived and fibrant-object types
  used in the public statements through its public Mathlib localization/homotopy imports; Quillen exposes
  `IsRightQuillen`. Generic postcomposition and `DerivabilityStructureFibrant` are private imports because
  they are used only in proofs. No `import all` is needed by consumers.
- The focused ordinary `import TauCeti.AlgebraicTopology.ModelCategory.RightDerived` consumer confirmed
  that all three public signatures elaborate at arbitrary universes with only the intended binders. Its
  `#check` output shows no accidental section variables.
- The file contains three public theorems and one private lemma, no `def`, no bespoke derived functor, no
  new axiom, no `sorry`/`admit`, no `eqToHom`, `HEq`, `erw`, `change`, `nolint`, or `set_option` workaround.

## Proof-step audit

### Shared private Brown construction — lines 42–55

`fibrantObject_derives_comp_of_isRightQuillen G LC` is the sole actual Brown-to-`Derives` construction in
this file. It calls canonical `FibrantObject.localizerMorphism_derives_comp G (weakEquivalences C) LC`.
For a morphism `f` in `D`, the restricted input binds two fibrancy proofs, then `hf : Fibration f` and
`hw : WeakEquivalence f`. The expression
`(mem_trivialFibrations_iff f).2 ⟨hf, hw⟩` proves that `f` is a trivial fibration in `D`. Genuine
`IsRightQuillen.map_trivialFibration G f` then proves that `G.map f` is a trivial fibration in `C`, whose
second conjunct is exactly `weakEquivalences C (G.map f)`. Brown's fibrant theorem and localization turn
this restricted preservation into

`(FibrantObject.localizerMorphism D).Derives (G ⋙ LC)`.

The source and target of `G` are not swapped, and no cofibrant/left-Quillen input is added. At
`W_E = weakEquivalences C`, Brown's structural identity/two-out-of-three instances come from the existing
model structure; they are not deleted from Brown or replaced by extra public premises here.

### Existence

The proof lets `h` be the shared derivation, installs `h.hasPointwiseRightDerivedFunctor`, and finishes
with pinned Mathlib's actual
`Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor`. That theorem constructs the
`HasRightDerivedFunctor` structure whose field is a total left Kan extension along `W.Q`. Thus the final
step is pointwise-to-total, not a return of the intermediate pointwise proposition.

### Characterization, forward direction

Given `hRG`, the proof locally installs the proposition-valued derived-functor hypothesis, and locally
installs `hX : IsFibrant X` only to construct `FibrantObject.mk X`. It applies
`h.isIso_of_isRightDerivedFunctor β (FibrantObject.mk X)`. The full-subcategory inclusion and `mk` reduce
the relevant component to `β.app X`. These are documented, definitionally valid wrapper reductions, not an
unexamined transport. Local installation of these Prop/classes is the ordinary instance bridge, not a fake
global-instance workaround.

### Characterization, reverse direction

Given `hβ`, the proof applies `h.isRightDerivedFunctor_of_isIso`. For each genuine fibrant-object wrapper
`X`, it supplies `hβ X.obj X.property`; the inclusion sends that wrapper to its underlying object. Hence
the all-fibrant-components hypothesis is exactly what the generic derivability theorem needs, and the
returned value is the actual derived-functor proposition. No converse is merely advertised or left as a
conditional helper.

### Postcomposition and independent generic comparison

The proof again uses the same `h`, then invokes canonical generic
`LocalizerMorphism.Derives.isRightDerivedFunctor_comp β H`. In canonical Tau Ceti `Derives.lean` lines
70–79, that theorem has precisely the same unit formula. Its proof derives `F ⋙ H`, observes that the old
unit is invertible on the derivability-structure objects, and concludes via the generic right criterion;
postcomposing an isomorphism by `H` remains an isomorphism.

This is stronger than, and does not confuse itself with, pinned Mathlib's generic instance in
`Functor/Derived/RightDerived.lean` lines 149–154, which preserves a right Kan extension under arbitrary
postcomposition only when the postcomposed functor is a left adjoint. The derivability structure is exactly
what removes that adjoint restriction here. The public theorem therefore correctly reuses the genuine Tau
Ceti general theorem rather than reproving it or silently adding its undesired adjoint premise.

### Repetition and documentation

All three public proofs call the one private helper; there is no repeated Brown argument and no new public
one-Mathlib-rewrite replacement lemma. The module docstring accurately states total existence, the fibrant
criterion, arbitrary postcomposition, the common `Derives` input, and the unit direction. Each public
docstring agrees with its actual binders and conclusion. The short postcomposition prose presupposes the
stated derived pair in the usual mathematical reading and gives the exact unit; it advertises no unproved
converse or additional generalization. The private docstring correctly documents both fibrancy premises
and the fibration/weak-equivalence argument.

## Non-vacuity and ordinary examples

The canonical right file itself has **no `example` declaration**. This audit does not pretend otherwise and
does not borrow the left file's identity example as a right-file witness. Instead, the separate review
consumer constructs `IsRightQuillen (𝟭 C)` from `fibrations_le` and `trivialFibrations_le`, uses the
canonical `(weakEquivalences C).Q`, and checks all three public results:

1. total existence for `𝟭 C ⋙ Q`;
2. the identity-on-localization right derived pair, certified by the public fibrant criterion; and
3. postcomposition of that pair by the identity functor.

For the unit in items 2–3, the corrected scratch formulation uses
`(Functor.leftUnitor Q).hom ≫ (Functor.rightUnitor Q).inv`; its components are identities. This avoids
trying to force a bare identity natural transformation across differently inferred functor-composition
universe parameters. All examples use only an existing arbitrary model category and canonical `Q`; **no
separate `Type` model is constructed or claimed**. Because the external consumer provides the requested
non-vacuity check, the absence of an in-file example is informational here, not a source-fidelity mismatch
and not a request to alter the accepted file.

## Severity list

- **Blocker:** none.
- **Major:** none.
- **Minor:** none.
- **Informational qualifications, not mathematical defects:**
  1. The right file has no in-file example; this audit's checked external identity/canonical-`Q` examples
     supply non-vacuity without claiming that they occur in canonical source.
  2. Q2 is limited exactly to supplied ownership evidence; later claim movement is not ruled out.
  3. Hypothesis-minimality questions in Q3 are explicitly declined where no counterexample is established;
     proof usage is not misrepresented as logical necessity.
  4. The reviewed right candidate was historically accepted, while the separate left candidate was
     repeatedly proof-rejected. This report does not launder the left history into a whole-section pass.

## Q1–Q5

### Q1 — same-content declarations in scoped local sources

I searched exact public/private names over canonical `TauCeti` and all of the actual pinned Mathlib tree,
and inspected mathematical overlaps in model-category, derived-functor, and derivability modules. The three
public names and the private helper occur only in `RightDerived.lean`; the pinned tree has no exact-name
match. Mathlib supplies `HasRightDerivedFunctor`, pointwise-to-total existence, generic derivability
characterizations, and the adjoint-restricted postcomposition instance. Canonical Brown and Tau Ceti
`Derives` supply their already-read general results. None is the same right-Quillen specialization. No
unsupported universal absence claim is made beyond these scoped searches.

### Q2 — Tau Ceti/main/open-PR ownership evidence

**Supplied evidence only.** Issue #7256 is K3S0WA's own Intention for this target; the exact-name open-PR
searches were complete zero-result searches, and there were no worker leases. I performed no additional
open-uniqueness search and infer none. Later claim movement is expressly not ruled out. This paragraph is
not a fresh universal uniqueness certificate.

### Q3 — retained hypotheses: counterexample or explicit `declined`

No optional mathematical premise was found hidden in a proof instead of the signature. I do not claim that
the sufficient Quillen hypotheses are logically necessary for every conceivable derived functor.

- **declined — model/category structure.** `[Category C]`, `[Category D]`, `[ModelCategory C]`, and
  `[ModelCategory D]` are the exact dual source scope and define the weak-equivalence, fibration, fibrancy,
  and Quillen predicates. I did not establish a counterexample to every possible weakening and claim
  no generalized categorical setup.
- **declined — right Quillen.** `[IsRightQuillen G]` is the defining sufficient hypothesis of all three
  target specializations and feeds genuine `map_trivialFibration`. No counterexample to its necessity is
  claimed; arbitrary functors may sometimes be derivable for other reasons.
- **declined — localization data.** Every `LC.IsLocalization`/`LD.IsLocalization` premise is retained.
  `LD`'s instance is constitutive of the displayed `IsRightDerivedFunctor` type; `LC`'s is required by the
  stated target-localization situation and Brown derivability. No necessity counterexample or generalization
  beyond the source is claimed.
- **declined — postcomposition derived pair.** `[RG.IsRightDerivedFunctor β (weakEquivalences D)]` is the
  explicit pair whose absoluteness is being proved. Removing it would state a different theorem, not remove
  a redundant implementation detail; no minimality counterexample is supplied.
- **declined — fibrant computation.** `IsFibrant X` belongs to the right-hand source clause, not to a hidden
  hypothesis on `G`. Strengthening the test to arbitrary `X`, or replacing it with cofibrancy, would be a
  different statement; no counterexample supporting that change is asserted.
- **declined — structural functor/natural-transformation binders.** `G`, `LC`, `LD`, `RG`, `β`, and `H` are
  the named mathematical data of the target statements, not premises that can responsibly be existentially
  hidden. No deletion test is claimed.

### Q4 — binders, universe scope, and actual public use

Pass. The focused public-import `#check` records exactly the intended categories, model instances, right
Quillen class, localizations, derived pair, and `H`, with independent universes and no extra source/target
conditions. The main file contains no §1.1.3 or §2.1.3 declaration. The consumer also elaborates the actual
right unit and exact postcomposition formula rather than checking only similarly shaped text.

### Q5 — proof/file size and proof surface

Pass. The module is 108 lines, maximum line width 99; all four proof bodies are well under 50 lines. There
are no unresolved transports, casts, admitted drafts, or long automation sequences to exempt. The actual
proof terms invoked were inspected above; successful compilation is not being used as a substitute for
that audit.

## Six new review lessons

1. **Never repeat a proof.** Pass: the Brown-to-`Derives` construction occurs once privately and is used by
   all three public theorems. Generic pointwise, characterization, and absoluteness results are reused.
2. **No public one-Mathlib-rewrite lemma.** Pass: no such substitute was introduced. These are the three
   roadmap right-Quillen specializations; even the short postcomposition proof supplies its nontrivial
   Quillen/Brown derivability input before using the genuine general theorem.
3. **Main/existence clauses complete.** Pass: total existence is `HasRightDerivedFunctor`, characterization
   contains both directions, and arbitrary postcomposition has the exact unit. Pointwise derivation remains
   an internal proof step, not a weakened exported conclusion.
4. **Necessary imports and public API.** Pass: public statements are consumable by a plain public import at
   arbitrary universes; proof-only imports are private. No `import all`, unnamed derived functor, or hidden
   public structure body is needed.
5. **Nested lifting naming.** Not applicable: there is no `llp_rlp`, `T.rlp.llp`, or lifting-closure
   declaration in this file, and no renaming is proposed.
6. **Named data/hypotheses documented; no fake converse.** Pass: no structure definition is introduced.
   `RG` and `β` are explicit named inputs, the existing `HasRightDerivedFunctor`/total-derived API remains
   available, every substantive premise is visible, and both proved implications—not an invented stronger
   converse—are documented.

## Top-20 programme-rule dispositions

| # | Disposition |
|---|---|
| 1 | Pass: no weakened, relocated, or hidden premise; no left/cofibrant condition appears. |
| 2 | Pass: all binders compared with origin/main README §1.1.2 and the three exact left signatures by duality. |
| 3 | Pass: no `eqToHom`/HEq/fragile automation; only checked full-subcategory and unitor reductions occur. |
| 4 | N/A for new definitions: none exists; existing public derived-functor API and identity witnesses are usable. |
| 5 | Qualified exactly as Q3: all minimality/deletion questions without a counterexample are explicitly `declined`. |
| 6 | N/A for a new named construction: the theorem supplies the existing canonical existence class, not hidden new data. |
| 7 | N/A: no `llp_rlp` declaration. |
| 8 | Pass: module/public/private docstrings match the proved claims; no undocumented converse or generalization. |
| 9 | Pass: the private derivability lemma is not presented as the roadmap result; all three public results follow. |
| 10 | Pass: one natural right-derived model-category topic in 108 lines. |
| 11 | Pass: no unexplained `change`; `FibrantObject.mk`, `.obj`, and inclusion reductions are identified and checked. |
| 12 | Qualified honestly: no in-file right example, but separate checked identity/canonical-`Q` witnesses establish non-vacuity. |
| 13 | Pass: genuine Brown, pointwise-to-total, derivability, and arbitrary-postcomposition theorems are reused. |
| 14 | Pass: local Prop/class installation is explicit and ordinary; no fake global instance tactic. |
| 15 | Pass: scope is the exact right-derived file; Q2/Q3/non-vacuity qualifications remain visible. |
| 16 | Pass for the actual focused check: prescribed canonical driver, Lean 4.37, actual Mathlib commit confirmed. |
| 17 | Pass: this semantic review and focused consumer are separate from coordinator/scoped-verifier records. |
| 18 | Pass: initial member binder errors, repeated-proof consolidation, and this audit's two scratch failures are retained. |
| 19 | Pass: no failed/admitted draft is certified; only the exact current hashed source is accepted. |
| 20 | Pass: right-derived §1.1.2 only; source consolidation history and scratch corrections are stated separately. |

## Correction and failure history

The canonical right source is byte-identical to the earlier accepted candidate at the same SHA-256. Its
preserved history records initial binder-order/type errors in the restricted fibrant argument, followed by
a correction, and an initial review's repeated-Brown-construction finding, followed by the present single
private helper. Those raw drafts are not accepted here. The canonical commit adds only this right-derived
file.

In this independent audit, two scratch consumer attempts mistakenly used an identity natural transformation
where functor-composition universe inference required the canonical unitors. Both failed elaboration and
are preserved as `RightDerivedConsumer.initial-failure.log` (SHA-256
`b691d2b3240b91009270102f5522545132424a8e534be5514acf616179cbc101`) and
`RightDerivedConsumer.second-failure.log` (SHA-256
`54efe3c99aa32e9f3426e4955e580aafa18d328baa02bf94d119bf1b8563cb3b`). Only the corrected unitor-based
consumer passed. These were audit-scratch errors, not canonical-source failures.

## Separate mechanical status and actual checks run

Coordinator-supplied, **not independently rerun by this review**: focused source/build checks,
arbitrary-universe public-import consumers, allowed-axiom checks, and the complete scoped four-file/779-line
verifier `72c3f5662cc7...`, with all six stages, 64 declarations and zero violations, at base `1d6a8ac...`.
Those are mechanical records, not evidence substituted for the semantic deductions above. The rejected
left proof-run status likewise remains distinct from right-derived statement fidelity.

Actually run in this review: one focused consumer elaboration through canonical
`.skill/tauceti-contribute/scripts/tauceti.py --repo <canonical> lake env lean`, using the Lean 4.37 project
pin and the already-built canonical `RightDerived` module. It passed after the scratch correction. This was
not a fresh source rebuild, focused module build, axiom audit, full verifier, or external CI run. No broad
build, canonical edit, cache/toolpin change, branch operation, or network uniqueness check was performed.

Artifacts in this member directory:

- `RightDerivedConsumer.lean`, SHA-256
  `876c62e9bc225d55b542da371b12061d11f4b8d4b86f9390ff52b6225011b719`;
- `RightDerivedConsumer.log`, successful `#check` and three-example run, SHA-256
  `c707c7a18df409d151098861d65bc250675005b7a0d0170e4832d5e68923aeb0`;
- the two expressly failed attempt logs identified above.
