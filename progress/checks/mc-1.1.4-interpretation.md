# Independent semantic audit: ModelCategories §1.1.4

Reviewer: `m2`
Direction: `mc-localization-source-audit`
Scope: read-only mathematical review of the exact canonical localization source. The Brown source was read as cross-target context, but Brown statement fidelity is deliberately left to `m1`.

## Verdict

**RECOMMEND ACCEPT for mathematical statement fidelity and mathematical proof content.** I found no critical, high, medium, or low-severity mathematical discrepancy and no stronger docstring claim. The exported theorem is exactly the arbitrary-localizer saturation equivalence in roadmap §1.1.4 and `Suggested.lean`.

This is **not** a replacement for the full verifier, not a fresh canonical-source build, and not an unqualified open-PR uniqueness certificate. There are two explicitly qualified process items: Q2's later intention searches were rate-limited, and Q5 is `declined` because the main proof body is 54 lines. Neither is a defect in the mathematical statement or argument.

## Exact evidence and pins

- Canonical project HEAD: `0bcecff8b0ffa9936bec51b457e1a6d1711077b3` (confirmed).
- Exact file: `TauCeti/AlgebraicTopology/ModelCategory/Localization.lean`.
- SHA-256: `36cf0afe4cab7c07111dacc8a34194c0ee598a86592a7e665347cf1642562d99` (confirmed).
- Length: 169 lines; maximum character count 99; the file is clean and tracked at canonical HEAD.
- Roadmap reference: `TauCetiRoadmap` `refs/remotes/origin/main` = `90e9375ce0e8286100fc2269c314465a14050a20`. The checked-out README and Suggested files have no diff from that reference for these targets.
- Roadmap target files read directly before consulting any coordinator mathematical summary: README §§1.1.1 and 1.1.4 and `Suggested.lean` lines 42–62.
- Actual dependency tree: `../verify-products-factorization/.lake/packages/mathlib/Mathlib`, at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` (confirmed by `git rev-parse`); `lean-toolchain` names Lean 4.37.0.
- Public downstream witnesses read: `.ultramath/smxthn80f/m2/examples/Downstream.lean` and, for cross-target context, `.ultramath/smxthn80f/m1/downstream/BrownConsumer.lean`.

## All public statements, reconstructed in ordinary English

The file adds exactly **one non-private declaration**:

### `HomotopicalAlgebra.weakEquivalence_iff_isIso_map`

Let $C$ be a category in arbitrary, independently chosen object and morphism universes, equipped with an arbitrary `ModelCategory C` structure. Let $H$ be another category, also in arbitrary independent object and morphism universes. Let $L:C\to H$ be **any** functor satisfying `L.IsLocalization (weakEquivalences C)`, i.e. a localization at the weak equivalences supplied by the actual model structure on $C$. For **every** pair of objects $X,Y:C$ and **every** morphism $f:X\to Y$, with no cofibrancy or fibrancy condition on either object,

> $f$ is a weak equivalence in the given model category if and only if $L(f)$ is an isomorphism in $H$.

There is no arbitrary replacement class $W$ here: the localized property is precisely `weakEquivalences C`. There are no hidden `IsCofibrant X`, `IsFibrant X`, `IsCofibrant Y`, `IsFibrant Y`, or bifibrancy premises. A pinned `#check @...` exposed exactly the four independent universe parameters, the two category instances, the model-category instance, the localizer instance, and $f$; no extra typeclass premise appeared.

The three helpers at lines 37–93 and 96–105 are `private`, so their bifibrancy hypotheses do not export through the public declaration.

## Separate fidelity and compilation status

### Statement fidelity: pass

The public statement at lines 110–113 is textually and mathematically the same as `Suggested.lean` lines 57–60, apart from namespace context and the proof body. Quantifier order is: category/model structure and independent target category, then functor plus localization instance, then arbitrary objects and morphism. It is neither a bifibrant-only theorem nor merely the forward inversion implication. §1.1.4 is the saturation theorem; no total-derived-functor conclusion from §1.1.2 is required or advertised here.

### Mathematical proof status: pass by source reconstruction

The argument is reconstructed below and compared with the actual pinned APIs, not accepted because it compiles. No `sorry`, `admit`, or `native_decide` occurs in the file.

### Mechanical checks actually run in this audit: limited downstream check only

I created and ran `AuditCheck.lean` through the canonical driver:

```text
python3 .skill/tauceti-contribute/scripts/tauceti.py lake env lean \
  .ultramath/smxtipvxa/m2/AuditCheck.lean
```

It exited 0 under the pinned environment. Its generic example deliberately has no co/fibrancy hypotheses. `#check` displayed the exact signature above, and `#print axioms` reported only `[propext, Classical.choice, Quot.sound]`. This checks an existing built import and downstream application; it is **not** an independent rebuild or full verification of canonical `Localization.lean`. The coordinator's separate source compilation/replay is treated as supplied evidence, not restated as my own result.

## Independent proof audit

### 1. Forward implication and the Prop/class bridge

At lines 114–116, `hf : WeakEquivalence f` is converted by `weakEquivalence_iff` to membership in `weakEquivalences C`. `Localization.inverts L (weakEquivalences C) f ...` then yields `IsIso (L.map f)`. In the reverse direction, line 118 installs the proposition proof `hf : IsIso (L.map f)` as a local instance. This is the legitimate bridge between a proposition valued typeclass and instance inference, not a fake typeclass workaround or a change in the mathematical predicate.

### 2. Source of $g$ and both homotopy-inverse equations

Assume $X,Y$ bifibrant and `IsIso (L.map f)`. The inverse of $L(f):L(X)\to L(Y)$ has source $L(Y)$ and target $L(X)$. `map_surjective_of_isLocalization L Y X` is applicable because its source $Y$ is cofibrant and target $X$ is fibrant. It produces an actual morphism

$$g:Y\longrightarrow X,\qquad L(g)=\operatorname{inv}(L(f)).$$

Using functoriality in Lean's diagrammatic order,

$$L(f\gg g)=L(f)\gg\operatorname{inv}(L(f))=1_{L(X)},$$
$$L(g\gg f)=\operatorname{inv}(L(f))\gg L(f)=1_{L(Y)}.$$

`LeftHomotopyRel.iff_map_eq L X X` and `... L Y Y` apply since each domain is cofibrant and each codomain is fibrant. They give exactly

$$f\gg g\simeq_\ell 1_X,\qquad g\gg f\simeq_\ell 1_Y.$$

These correspond in order to `hgf` and `hfg` at lines 57–58; they are not swapped. Everything uses the same chosen $g$ and inverse identities of the same local `IsIso` instance. There is no omitted comparison of two proofs of inverse data and no reliance on extensional equality of inverse witnesses.

### 3. Hovey factorization, covering homotopy, and retract

Assume $f:X\to Y$ and $g:Y\to X$ satisfy the two equations above, with $X,Y$ bifibrant.

Factor $f=i\gg p$, where $i:X\to Z$ is a trivial cofibration and $p:Z\to Y$ is a fibration (lines 59–62). The intermediate object $Z$ is cofibrant because $X$ is cofibrant and $i$ is a cofibration; it is fibrant because $Y$ is fibrant and $p$ is a fibration (lines 63–64). These are the correct cancellation/closure directions.

Whitehead's theorem for the weak equivalence $i$ gives $j:Z\to X$; the retained third component `hji` is specifically $j\gg i\simeq_\ell1_Z$. Consequently

$$j\gg f=j\gg i\gg p\simeq_\ell p.$$

Also $(g\gg i)\gg p=g\gg f\simeq_\ell1_Y$. The covering-homotopy helper applies because $Y$ is cofibrant and $p$ is a fibration. After replacing the cylinder by a good one, it yields $q:Y\to Z$ such that

$$g\gg i\simeq_\ell q,\qquad q\gg p=1_Y.$$

Precomposition of the first homotopy by $p$ requires the codomain $Z$ to be fibrant, which was established. Precomposition of $f\gg g\simeq_\ell1_X$ by $j$ requires $X$ to be fibrant, which is a stated premise. Transitivity of left homotopy on maps out of $Z$ requires $Z$ cofibrant, also established. The chain at lines 72–80 is therefore exactly

$$p\gg q\simeq_\ell p\gg(g\gg i)
  \simeq_\ell(j\gg f)\gg(g\gg i)
  \simeq_\ell j\gg i
  \simeq_\ell1_Z.$$

The orientations at lines 72–75 intentionally use symmetry in the first two steps; the third uses $f\gg g\simeq_\ell1_X$, and the last is `hji`. A cylinder homotopy to $1_Z$ transfers weak-equivalence status, so $p\gg q$ is a weak equivalence.

The `RetractArrow d.p (d.p ≫ q)` at lines 84–87 has component arrows
$(1_Z,q):p\to(p\gg q)$ and $(1_Z,p):(p\gg q)\to p$. Their composite is the identity arrow because $q\gg p=1_Y$. Thus $p$ is genuinely a retract of the weak equivalence $p\gg q$. Stability of weak equivalences under retracts proves $p$ a weak equivalence; composition with the trivial cofibration $i$ proves $f=i\gg p$ a weak equivalence. There is no reversed retract or incorrect two-out-of-three cancellation.

### 4. Two resolution-square transfers

Write $QX$ for the chosen cofibrant resolution, with trivial fibration $p_X:QX\to X$, and $f_0:QX\to QY$ for the lifted map. The actual pinned `CofibrantObject.HoCat.resolutionMap_fac` says

$$f_0\gg p_Y=p_X\gg f.$$

After applying $L$, the three maps $L(f),L(p_X),L(p_Y)$ are isomorphisms. Hence $L(f_0)\gg L(p_Y)$ is an isomorphism and right-cancellation (`IsIso.of_isIso_comp_right`) proves $L(f_0)$ an isomorphism (lines 130–139). This is the correct side of cancellation.

Next write $R(QX)$ for fibrant resolution, with trivial cofibration $i_X:QX\to R(QX)$, and $f_1:R(QX)\to R(QY)$. The actual pinned fibrant resolution square is

$$i_X\gg f_1=f_0\gg i_Y.$$

The images of $i_X,i_Y$ are isomorphisms, so $L(i_X)\gg L(f_1)$ is an isomorphism and left-cancellation (`IsIso.of_isIso_comp_left`) proves $L(f_1)$ an isomorphism (lines 151–164). The objects $R(QX),R(QY)$ are fibrant by resolution and remain cofibrant along the cofibrations $i_X,i_Y$; hence the bifibrant private lemma applies.

Finally, the actual pinned lemmas have orientations

$$\operatorname{WE}(f_1)\leftrightarrow\operatorname{WE}(f_0),
  \qquad \operatorname{WE}(f_0)\leftrightarrow\operatorname{WE}(f).$$

Lines 166–167 apply their forward projections in that order, returning $f$ itself as a weak equivalence. These two lemmas are proved in Mathlib by exactly the required two-out-of-three cancellations with the weak equivalences $i_X,i_Y,p_X,p_Y$. No orientation inversion occurs.

## Docstrings and public API

- Lines 13–17 describe saturation for a localization at weak equivalences. Because the theorem quantifies over an arbitrary such $L$, its English phrase “every localization” does not assert a stronger unproved universal-localizer theorem; conversely, the fixed arbitrary-localizer theorem can be applied to each localizer.
- Lines 107–109 explicitly and correctly deny any source/target co/fibrancy requirement in the final theorem.
- The private section and Hovey helper docstrings describe only assumptions their lemmas actually have. The bifibrant detection statement is private, not passed off as full §1.1.4.
- The docs do not claim a derived-functor theorem, a general inversion/conservativity theorem for an arbitrary functor, or an unproved converse to Whitehead's theorem. The converse to left-homotopy inversion used here is actually proved privately.
- There is one substantive public theorem, not a public one-rewrite restatement of `Localization.inverts` or a Mathlib theorem.

## Ordinary `Type u` non-vacuity example

The supplied downstream example at lines 22–79 is a real local `ModelCategory (Type u)` construction:

1. Its three explicit structures assign `fibrations := ⊤`, `cofibrations := ⊤`, and `weakEquivalences := MorphismProperty.isomorphisms _`. It does not silently use `Function.Bijective`, hide a different category of types, or weaken weak equivalences.
2. The `ModelCategory` literal supplies `cm2`, `cm3a`, `cm3b`, `cm3c`, both lifting fields `cm4a/cm4b`, and both factorization fields `cm5a/cm5b`; inherited finite limits/colimits come from `Type`. It is not a partial instance.
3. Closure of isomorphisms is inferred; closure of `⊤` under retracts is supplied explicitly for both cofibrations and fibrations.
4. In `cm4a`, triviality gives `IsIso i`; in `cm4b`, it gives `IsIso p`. The lifting proofs therefore use a genuine isomorphism of the appropriate map.
5. `cm5a` factors $f$ as $1_X\gg f$: identity is a trivial cofibration and $f$ is a fibration. `cm5b` factors it as $f\gg1_Y$: $f$ is a cofibration and identity is a trivial fibration. The explicit `True`/`IsIso` membership changes match those assignments.

The final application is to an arbitrary function between arbitrary `Type u` objects under that actual model structure and its canonical quotient localization. The generic arbitrary-model-category consumer separately demonstrates that no object-level resolution premise is exported. All Type objects are automatically bifibrant in this particular all-maps structure, so the example is a non-vacuity/consumer test, not by itself a test of the difficult resolution reduction; that reduction was checked separately above.

## Discrepancy list by severity

- **Critical/high mathematical discrepancies:** none found.
- **Medium mathematical discrepancies:** none found.
- **Low mathematical or documentation discrepancies:** none found.
- **Quality/process, nonsemantic — Q5:** the main proof body, lines 114–167, is 54 lines. This exceeds the template's 50-line threshold. Status: **declined** for this read-only semantic audit; no style-only split or reformat is proposed as a mathematical correction. The other proof bodies are 8, 35, and 6 lines. If Q5 is being checked for PR compliance, the accepted quality-pass record must explicitly carry this declination or the proof must be split for process reasons, not semantic ones.
- **External duplicate-audit limitation — Q2:** as coordinator-supplied information, PR #7256 is assigned to K3S0WA for these targets, exact-name searches were empty, and two later intention searches were rate-limited. Those two searches must **not** be recorded as zero results. Status for an unrestricted open-PR uniqueness assertion: **declined**, not a claim that no such PR content exists.

No exact source clause requires correction on mathematical grounds.

## Q1–Q5 review record

### Q1 — Mathlib duplicates

**Checked within the actual local pinned sources.** I searched by exact theorem/helper names and by defining mathematical content in `Mathlib/AlgebraicTopology/ModelCategory` and `Mathlib/CategoryTheory/Localization`. `FundamentalLemma.lean` supplies surjectivity and `LeftHomotopyRel.iff_map_eq`; `Homotopy.lean` supplies the forward Whitehead theorem, not the converse factorization/retract argument; the resolution files supply the squares and two-out-of-three equivalences. I found no duplicate or more general existing declaration of this model-category saturation equivalence in those searched modules, and no existing copy of the section or Hovey helpers. This is a scoped search result, not an unsupported universal absence claim.

### Q2 — Tau Ceti duplicates, main and open PRs

On exact canonical Tau Ceti sources, the public name occurs only in `Localization.lean`; content searches did not find a sibling copy. The new work genuinely uses `FundamentalLemma`, Whitehead, covering homotopy, retract closure, and the two resolution lemmas rather than repeating their proofs. External/open-PR status is limited precisely as stated in the discrepancy list above; no zero-result inference is made from rate limiting.

### Q3 — hypotheses

Public category/data binders are needed to state the morphism and localization propositions. There is no final retained object-level hypothesis. Dropping `[L.IsLocalization (weakEquivalences C)]` changes the theorem and is false in general: in the roadmap's injective–surjective set model structure (all maps weak equivalences), take $L=\mathrm{Id}$ and the nonisomorphism $\varnothing\to\{\ast\}$; the forward implication fails.

Retention of `[ModelCategory C]` is the exact source clause and mathematical scope of §1.1.4: both factorization systems, two-out-of-three, and the homotopy/localization comparison are used. A weakening to a non-model-category axiomatic setting is **declined**; no minimality/generalization claim is made. Likewise, omission/minimality tests for each private lemma premise are **declined**, individually covering `[IsCofibrant Y]` and `[Fibration p]` in the section helper; the four `IsCofibrant`/`IsFibrant` premises in each bifibrant helper; the two homotopy equations; and the localization premise. These are hypotheses of intentionally private, explicitly bifibrant statements, not hidden premises on the main theorem. The proof audit above verifies why the argument supplies every premise when each helper is invoked, rather than using mere proof-usage as a minimality argument.

### Q4 — section variables

**Pass.** The source's only ambient variables are `{C : Type u}`, `[Category.{v} C]`, and `[ModelCategory C]`; all are used in the intended model-category statements. `H`, its category instance, and its independent universes occur only where required. The full `#check` found no accidental section variable or hidden new typeclass premise.

### Q5 — proofs of at most 50 lines

**Declined as recorded under discrepancies.** Main: 54 lines; helpers: 8, 35, 6. This is not evidence of a missing proof step: the main body's two resolution transfers and final cancellation were checked directly. No rewrite is recommended merely for style in this mathematical audit.

## Six lessons, assessed independently

1. **Do not repeat a proof.** Pass in the inspected scope: the source uses the fundamental lemma, Whitehead, covering homotopy, resolution squares, and closure APIs instead of reproving them. The new Hovey converse and resolution assembly are not present as duplicates in the searched local modules.
2. **No public one-rewrite lemma.** Pass. The only public declaration is the full saturation equivalence with substantive forward and reverse arguments; the conditional helpers are private.
3. **Main/existence conclusions are complete.** Pass for the main theorem: it returns `WeakEquivalence f ↔ IsIso (L.map f)`, including both implications and the final return to arbitrary $f$. This source adds no existence corollary, so there is no truncated existential conclusion to accept accidentally.
4. **Imports are nonredundant.** Pass. The single import `Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma` is directly used for `map_surjective_of_isLocalization` and `LeftHomotopyRel.iff_map_eq`, and transitively supplies the required model-category machinery. There is no redundant Brown or derived-functor import.
5. **`llp_rlp` means `T.rlp.llp`.** Not applicable: no declaration here is named or documented using `llp_rlp`, and the proof introduces no lifting-class convention.
6. **Expose named data before existence; document actual hypotheses and do not advertise converses.** No new existence statement needs named data. Documentation states the localizer and bifibrant hypotheses accurately; only the public, genuinely proved arbitrary-localizer converse is advertised. Whitehead's forward theorem is not confused with the separately proved homotopy-inverse-to-weak-equivalence argument.

## Top 20 programme rules

| # | Result for this source |
|---|---|
| 1 | Pass: no weakened or hidden premise; no final bifibrancy condition. |
| 2 | Pass: exact comparison made to origin/main README §1.1.4 and Suggested signature. |
| 3 | Pass: both transports are established by actual resolution squares and correct isomorphism cancellation, not treated as cosmetic. |
| 4 | N/A: no new definition requiring a public API/witness. |
| 5 | Qualified as Q3 above: localizer has a counterexample to deletion; broader and private minimization questions are explicitly declined. |
| 6 | N/A: no new named construction followed by an existence corollary. |
| 7 | N/A: no `llp_rlp` declaration or convention. |
| 8 | Pass: doc hypotheses are accurate and no fake converse is advertised. |
| 9 | Pass: bifibrant detection is only a private conditional helper; the exported theorem performs the general reduction. |
| 10 | Pass: `AlgebraicTopology/ModelCategory/Localization.lean` is the natural one-topic location; 169 lines, maximum line width 99. |
| 11 | Pass: no definitional change or replacement model/localization predicate. |
| 12 | Pass: generic quotient-localizer consumer and the fully constructed ordinary `Type u` model structure provide non-vacuity witnesses. |
| 13 | Pass in the scoped local search: genuine existing fundamental/homotopy/resolution results are reused; no exact Mathlib substitute was found. |
| 14 | Pass: local `IsIso` instance installation is the normal Prop/class bridge, not a fake typeclass workaround. |
| 15 | Pass: this report certifies only §1.1.4 localization scope and states Q2/Q3/Q5 qualifications. |
| 16 | Pass for the checks run: canonical Python driver, Lean 4.37.0 project pin, actual Mathlib hash confirmed. |
| 17 | Pass: semantic reconstruction, coordinator-supplied compile status, and my limited consumer check are explicitly distinguished. |
| 18 | Pass: no failed formulation is concealed behind a weakened exported statement; no alternative failed proof is needed for this audit. |
| 19 | Pass within evidence: no raw failed or admitted draft is accepted; my scratch check succeeded, while full verification remains the separate ongoing check. |
| 20 | Pass: this file addresses only localization/saturation §1.1.4; no unrelated correction is bundled or silently proposed. |

## Final recommendation

**Accept the exact hashed `Localization.lean` on mathematical fidelity and proof semantics.** Keep Q2's rate-limit limitation and Q5's 54-line `declined` status visible in process records. Do not represent this report as the full verifier or as an independent canonical-source rebuild.
