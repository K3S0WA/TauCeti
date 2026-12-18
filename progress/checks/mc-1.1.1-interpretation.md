# Independent semantic audit: Model Category Theory §1.1.1 (Brown)

## Recommendation

**ACCEPT `TauCeti/AlgebraicTopology/ModelCategory/Brown.lean` for mathematical statement and proof fidelity to §1.1.1.** I found no blocker, major, or minor semantic discrepancy. I recommend no edit.

This is a scoped Brown/§1.1.1 verdict, not a verdict on `Localization.lean`/§1.1.4, which belongs to the other reviewer. Statement fidelity and compilation status are reported separately below.

## Exact identity and evidence base

- Canonical repository HEAD inspected: `0bcecff8b0ffa9936bec51b457e1a6d1711077b3`.
- Exact file: `TauCeti/AlgebraicTopology/ModelCategory/Brown.lean`, 144 lines.
- SHA256 independently recomputed: `688368ccd49234509b5f6b718ee8831cb4ac4ef31d9fdfffedc68794398d9cf3`.
- The tracked file was clean at that HEAD; Git names its blob `2c302f2da4dbacc8e23870ad486edfcc15f9a9e9`.
- Authoritative roadmap ref inspected with `git show`: `refs/remotes/origin/main`, commit `90e9375ce0e8286100fc2269c314465a14050a20`, paths `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md` and `Suggested.lean`. The separate roadmap worktree was at `10e0092949e622344fea3fd5a08f894e1edd3693`, but the two reference files had an empty `HEAD..origin/main` diff; the §1.1.1 text used here is therefore exactly the authoritative-ref text.
- Pinned Mathlib source inspected directly at commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.
- The roadmap README §§1.1.1–1.1.4 and `Suggested.lean` were read before any coordinator mathematical summary. The suggested declaration gives the cofibrant preservation signature explicitly; the dual preservation and two inclusion-`Derives` statements come from README §1.1.1.

## The four public statements, reconstructed mathematically

The following quantifiers are part of the declarations, not merely features of their proofs.

### 1. `map_mem_of_weakEquivalence_of_isCofibrant` (lines 44–61)

For every model category $C$, every category $D$, every functor $F:C\to D$, and every morphism property $W$ on $D$ which contains identities and has two-out-of-three, assume that whenever $g:X\to Y$ has cofibrant $X$ and $Y$, is a cofibration, and is a weak equivalence, then $F(g)\in W$. Then for **every** $f:X\to Y$ with cofibrant $X$ and $Y$ which is a weak equivalence, $F(f)\in W$.

The source/target cofibrancy premises precede `Cofibration g` and `WeakEquivalence g` in the supplied hypothesis. The conclusion's cofibrancy and weak-equivalence premises are the ordinary typeclass forms used by the suggested source. There is no restriction to a canonical localization or to isomorphisms in $D$.

### 2. `map_mem_of_weakEquivalence_of_isFibrant` (lines 72–89)

For every model category $C$, category $D$, functor $F:C\to D$, and arbitrary $W$ containing identities and having two-out-of-three, assume that whenever $g:X\to Y$ has fibrant $X$ and $Y$, is a fibration, and is a weak equivalence, then $F(g)\in W$. Then for **every** weak equivalence $f:X\to Y$ with fibrant $X$ and $Y$, $F(f)\in W$.

This is a genuine dual: `IsCofibrant` is replaced by `IsFibrant` on both objects in the supplied hypothesis and in the conclusion, and `Cofibration` is replaced by `Fibration`; it is not the cofibrant theorem with only its conclusion renamed.

### 3. `CofibrantObject.localizerMorphism_derives_comp` (lines 96–111)

For every model category $C$, categories $D,H$, functor $F:C\to D$, arbitrary morphism property $W_E$ on $D$ containing identities and having two-out-of-three, and functor $L_E:D\to H$ which is a localization at $W_E$, assume $F$ sends every weak-equivalence cofibration between cofibrant objects into $W_E$. Then

$$(\mathrm{CofibrantObject.localizerMorphism}\ C).\mathrm{Derives}(F\gg L_E).$$

By the actual pinned Mathlib definition, this says precisely that the composite of the **full-subcategory inclusion** of cofibrant objects into $C$ with $F\gg L_E$ inverts every weak equivalence of the cofibrant full subcategory. It does not merely assert a generic preservation proposition, nor merely the existence of a pointwise derived functor.

The theorem-local argument order is $F$, $W_E$, the two named instance premises on $W_E$, $L_E$, its localization instance, then the restricted preservation hypothesis. The two `W_E` premises are visibly present in the exported declaration.

### 4. `FibrantObject.localizerMorphism_derives_comp` (lines 118–133)

For arbitrary $C,D,H,F,W_E,L_E$ with the same two structural assumptions on $W_E$ and with $L_E$ localizing $W_E$, if $F$ sends every weak-equivalence fibration between fibrant objects into $W_E$, then

$$(\mathrm{FibrantObject.localizerMorphism}\ C).\mathrm{Derives}(F\gg L_E).$$

Pinned Mathlib expands this to inversion of weak equivalences in the fibrant full subcategory by the composite of its inclusion with $F\gg L_E$. Again, this is the actual inclusion-localizer statement, with all fibrant/fibration switches made.

### Additional unnamed example (lines 135–142)

The example says only that the canonical localization at all weak equivalences inverts a weak equivalence between cofibrant objects. It is a valid forward use of the first theorem, not an advertised converse or a replacement for §1.1.4.

## Direct proof audit

### Cofibrant Brown factorization and cancellation

Mathlib's `CofibrantBrownFactorization f` supplies $f=i\gg p$, with $i$ a cofibration and $p$ a trivial fibration, and a cofibration section $s$ with $s\gg p=1_Y$. When $f$ is a weak equivalence, $i$ is one; $s$ is one from its section equation. Since $X$ is cofibrant and $i:X\to Z$ is a cofibration, $Z$ is cofibrant. Thus the restricted hypothesis legitimately applies to both $i$ and $s$.

The proof obtains $F(i),F(s)\in W$ and $F(s)\gg F(p)=1\in W$. `W.of_precomp` is used in the correct direction: membership of the **left** factor $F(s)$ and of $F(s)\gg F(p)$ yields membership of the **right** factor $F(p)$. Finally $F(f)=F(i)\gg F(p)$ lies in $W$. There is no invalid cancellation and no accidental application of the hypothesis to $p$.

### Fibrant Brown factorization and cancellation

Mathlib's `FibrantBrownFactorization f` supplies $f=i\gg p$, with $i$ a trivial cofibration and $p$ a fibration, and a fibration retract $r:Z\to X$ with $i\gg r=1_X$. When $f$ is a weak equivalence, $p$ is one; $r$ is one from the retract equation. Since $X$ is fibrant and $r$ is a fibration, $Z$ is fibrant. Thus the restricted hypothesis applies to the trivial fibrations $p$ and $r$.

The proof obtains $F(p),F(r)\in W$ and $F(i)\gg F(r)=1\in W$. `W.of_postcomp` is used in the correct direction: membership of the **right** factor $F(r)$ and of $F(i)\gg F(r)$ yields membership of the **left** factor $F(i)$. Composition with $F(p)$ concludes. This matches the detailed fibrant docstring.

### The `Derives` bridge

Pinned `LocalizerMorphism.Derives.lean` line 53 defines `Φ.Derives G` as `W₁.IsInvertedBy (Φ.functor ⋙ G)`. The pinned cofibrant/fibrant `localizerMorphism` definitions have the respective inclusion `ι` as their functor. The proofs correctly translate a weak equivalence `f` of the full subcategory to `WeakEquivalence f.hom`, change the goal to `IsIso (L_E.map (F.map f.hom))`, and apply the corresponding Brown theorem with target property `isomorphisms H`. The restricted input to that theorem is supplied by `hF` followed by `Localization.inverts L_E W_E`. Thus the conclusions are the required inclusion-localizer statements.

## Statement fidelity versus compilation/proof status

- **Statement fidelity:** pass, as reconstructed above. No quantifier was found restricted to canonical `Q`, no target property was specialized in either preservation theorem, and no fibrant/cofibrant condition was added to either final conclusion beyond the roadmap's specified one.
- **Mathematical proof audit:** pass. The factorization, intermediate-object, cancellation, and localization steps are justified above.
- **Compilation/axiom status:** the task states that the coordinator already compiled the exact source with pinned Lean v4.37.0 and allowed standard axioms. I did **not** use that fact as semantic acceptance evidence, and I did **not** run an independent build or invoke system Lean. Consequently this report does not claim independent compilation verification.
- **Consumer inspection:** `.ultramath/smxthn80f/m1/downstream/BrownConsumer.lean` states and calls all four declarations at arbitrary source/target universes with the expected premises. This confirms the intended public use shape by source inspection; its old build record is not substituted for this audit.
- The canonical file has no `sorry`, `admit`, or new axiom declaration. The only four named declarations are the four theorems above; the remaining declaration is the unnamed example.

## Discrepancy list by severity

- **Blocker:** none.
- **Major:** none.
- **Minor:** none.
- **Informational, not defects:**
  1. In each preservation theorem, global `W.ContainsIdentities` is redundant in the presence of the other hypotheses: `hF` applied to identities on cofibrant (respectively fibrant) objects supplies all image identities needed by the argument. It remains expressly required by both the roadmap and `Suggested.lean`, so removal is **declined**, not supported by a false counterexample.
  2. In each `Derives` theorem, the two structural `W_E` hypotheses are not needed by this particular proof: localization inversion and Brown's lemma for isomorphisms suffice. They are nevertheless expressly required by the roadmap's `(E,W_E)` premise. Removing them would strengthen/generalize those two corollaries, so retention is **declined for removal on source-fidelity grounds**, not justified by a false claim of logical necessity.
  3. The canonical-versus-earlier-member diff is exactly the naming of the two instance binders in each `Derives` theorem as `_hWEtwoOutOfThree` and `_hWEcontainsIdentities`. Instance-implicit binder syntax and their types are unchanged. This lint correction changes no mathematical premise or conclusion.

## Q1–Q5 and review-rule checks

### Local duplication and ownership

Scoped searches were actually run over canonical `TauCeti/**/*.lean` and the pinned Mathlib source for the exact four names, `W (F.map f)`/`W_E (F.map f)` statement shapes, Brown factorization uses, and `Derives` uses. In those scopes, the four declarations occur only in `Brown.lean`. Mathlib `BrownLemma.lean` supplies factorization structures, not these general preservation or inclusion-`Derives` theorems. Mathlib `Homotopy.lean` has special homotopy-class bijectivity arguments using the same factorizations, not a single-Mathlib-rewrite version of these statements. The similarly named `localizerMorphism_derives_complexBaseChange` is a different mathematical theorem. Old `.ultramath/smxthn80f` drafts/copies are work products, not additional canonical library declarations. No broader absence claim is made.

Coordinator-supplied ownership evidence is reported without upgrading it: PR **#7256**, assigned **K3S0WA** for these targets; exact-name searches were empty; two later intention searches were rate-limited and therefore **not zero-result searches**. I did not perform or claim a fresh PR audit.

### Retained-hypothesis audit (counterexample or `declined`)

Every premise is either source-required, with weakening/removal **declined**, or covered by the following explicit counterexample. The ordinary `ModelCategory`, `Category`, cofibrant/fibrant, restricted `hF`, and `IsLocalization` premises are exactly those in the source statement; changing them would be a different target, not a correction.

For necessity of two-out-of-three in the cofibrant preservation theorem, consider the standard injective–surjective model structure on Set: all functions are weak equivalences, injections are cofibrations, and surjections are fibrations. All objects are cofibrant. Take $C=D=\mathrm{Set}$ and $F=\mathrm{id}$, and let $W$ be the injections. Every trivial cofibration between cofibrant objects is an injection, so the restricted hypothesis holds, and $W$ contains identities. But if $a:1\to2$ is the inclusion and $b:2\to1$ is the unique function, then $a$ and $a\gg b=1_1$ belong to $W$ while the noninjective $b$ does not. Thus $W$ lacks the required cancellation law, and $b$ is a weak equivalence between cofibrant objects for which the conclusion fails.

Taking opposites throughout gives the fibrant preservation counterexample. In $\mathrm{Set}^{op}$ all objects are fibrant; take $W$ to consist of opposite maps of injective functions. Trivial fibrations then have underlying injective functions in Set, so the restricted dual hypothesis holds. The same injectivity cancellation fails, and the opposite of $b$ is a weak equivalence outside $W$.

Removal of `W.ContainsIdentities` from either preservation theorem is **declined** because it is an explicit source premise, not because it is logically necessary in the presence of the other hypotheses. Indeed, for every cofibrant $X$, $hF$ applies to $\mathrm{id}_X$ and gives $W(F(\mathrm{id}_X))=W(\mathrm{id}_{F X})$; these image identities suffice for the Brown argument on cofibrant objects, and dually on fibrant objects. In particular, empty $W$ would **not** be a valid counterexample: the restricted hypothesis is generally uninhabitable for empty $W$, not vacuous.

For the two `Derives` corollaries, removal of `W_E.ContainsIdentities` or `W_E.HasTwoOutOfThreeProperty` is **declined**: the exact roadmap premise explicitly includes both, even though these two proofs happen not to consume them. No counterexample to their removal is claimed.

The underscore-prefixed names do not erase either premise and introduce no hidden replacement typeclass. There are no unused section variables accidentally captured in the declarations and no hidden new typeclass premise. The local `have` instances for cofibrancy/fibrancy of the factorization intermediate object are consequences of the existing model-category axioms, not exported assumptions or fake typeclass workarounds.

### Documentation, scope, placement, and integration

- All four docstrings state the actual restricted `hF`, structural `W`/`W_E` hypotheses, and cofibrant/fibrant conclusions. The fibrant docstring's cancellation description agrees with the code.
- The module introduction's phrase “derived on cofibrant or fibrant objects” is instantiated by the two exact `Derives` docstrings. Neither it nor any theorem docstring claims pointwise/total derived-functor existence. That is §1.1.2 and is correctly not advertised as completed here.
- No converse is stated or advertised. No conditional helper is presented as the full roadmap theorem.
- The file's natural placement is `TauCeti/AlgebraicTopology/ModelCategory/Brown.lean`; it uses `public section` and the expected `HomotopicalAlgebra` namespace. No line exceeds 100 characters.
- All four imports have mathematical roles: `BrownLemma` for the two factorization structures; each object-homotopy module for its public inclusion localizer; and `DerivabilityStructure.Derives` for the exported abbreviation. The homotopy modules import `BrownLemma` only privately through `Homotopy`, so this does not make the direct public `BrownLemma` import a redundant public API import.
- The canonical localization example is a genuine use of the public theorem. No new definition or unnamed construction requiring a separate public witness is introduced.
- No `llp_rlp` declaration occurs in this Brown target, so that naming convention is not implicated.

## Six new lessons, independently applied

1. **Do not repeat a proof unnecessarily.** Reuse the genuine existing Brown factorization/localization APIs; this report checks the argument rather than proposing a duplicate implementation.
2. **Do not add a public one-Mathlib-rewrite lemma.** None of the four declarations is such a wrapper, and the scoped local duplication search found no hidden equivalent public theorem.
3. **Main and existence conclusions must be complete.** The `Derives` conclusions are the actual requested inclusion-localizer propositions. No pointwise/total existence result from §1.1.2 is silently substituted or claimed.
4. **Imports must be nonredundant.** Each of the four public imports supplies an API used by a statement or proof, as detailed above.
5. **`llp_rlp` means `T.rlp.llp`.** No lifting-class declaration here needed renaming; the convention is noted without inventing an irrelevant edit.
6. **Expose named data before existence; document actual hypotheses; do not advertise converses.** This file adds no definition/existence pair needing named data. Its hypotheses are documented, its factorization data are the existing named Mathlib structures, and no converse is advertised.

## Top-20 programme-rule disposition

1. **No weakened/hidden premise:** pass; all source premises remain explicit.
2. **Compare statement to source:** pass; direct authoritative-ref and suggested-signature comparison performed.
3. **Reject fragile transports:** no transport or definitional-equality construction is used as an unexamined mathematical step.
4. **Definitions need public API and witness:** no new definitions; existing factorization/localizer APIs and witnesses are used.
5. **Hypothesis counterexample or declined:** pass; explicit Set counterexamples and scoped `declined` decisions above.
6. **Named construction before existence corollary:** no new existence corollary; existing named factorization structures are used.
7. **`llp_rlp` naming:** not applicable to this file; no contrary name introduced.
8. **Full hypotheses/no fake converse in docs:** pass.
9. **Conditional helper is not full theorem:** pass; both general theorems and both actual `Derives` conclusions are exported.
10. **Natural placement:** pass.
11. **No unexplained definitional change:** pass; the exact final diff consists only of explained instance-binder naming.
12. **Non-vacuity example or deferral:** the canonical-localization example and four-signature public consumer provide real declaration use sites; no extra non-vacuity premise is hidden.
13. **Reuse genuine existing theorem:** pass; the actual Mathlib Brown factorizations, localization inversion, and `Derives` definition are reused.
14. **No fake typeclass workaround:** pass; local instances are proved from genuine cofibrations/fibrations.
15. **Do not certify uncertain scope:** pass; verdict is limited to Brown §1.1.1 and semantic fidelity.
16. **Pinned aligned toolchain:** the supplied/pinned versions and actual Mathlib commit were checked; no new toolchain was installed or used.
17. **Distinguish scoped verification from records:** pass; coordinator compilation is labelled separately, and no independent build is claimed.
18. **Failed formulations not hidden:** prior run failure logs remain in the prior member area; no failed alternative is presented here as a successful source result.
19. **Raw failures/unverified drafts not accepted:** acceptance is for the exact 144-line canonical file after direct mathematical reconstruction, not for an old draft or raw log.
20. **One topic and identified corrections:** this report covers only Brown §1.1.1; the sole canonical lint-name correction is identified exactly.

## Final decision

**Recommended ACCEPT, with no semantic correction requested.** The four statements and their proofs realize §1.1.1. In particular, arbitrary `W`/`W_E`, both source-required structural `W_E` instances, the genuine dual, the exact inclusion-`Derives` conclusions, and the correct Brown cancellation directions are all present. Independent compilation remains outside what this semantic audit itself established.
