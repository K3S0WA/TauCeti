# Adversarial interpretation of WFS §3.2.1

## Scope and verdict

This audit reads `TauCeti/CategoryTheory/MorphismProperty/Accessible.lean` against the intended §3.2.1 notion, not against the later small-generation theorem. The sources compared are the two permitted Tau Ceti factorization files, the local Mathlib sources for weak factorization systems, factorization data, lifting, presentable categories and types, and the official Mathlib `Presentable/Comma.lean` source for the source-projection instance. No Lean source was edited and no Lean build or other compilation was run.

**Verdict:** at source level, the central definition, its choice/projections, the identity-left/top-right factorization, and the WFS proof have the intended ordinary mathematical content. Nothing in the definition adds a cardinal, small generating class, global factorization, universal accessibility assertion, or AWFS structure. There is one concrete completeness defect against the requested target: the final `Type 0` check is anonymous, and the file contains no `Bool → PUnit` declaration or named computations of its middle object, factors, membership proofs, or factorization identity. Thus the generic mathematics determines that example, but the candidate does not expose the required named concrete witness/API.

The exact instance-synthesis behavior is not certified here. In particular, the local source snapshot did not contain `Mathlib/CategoryTheory/Presentable/Comma.lean`; the official upstream file was used to understand the intended generic instance, not as evidence that this checkout compiles or that its pinned revision is identical.

## 1. Definition and public API

At lines 45–47 the definition is literally

```lean
IsLocallyPresentable.{w} C ∧ IsWeakFactorizationSystem L R ∧
  ∃ h : FunctorialFactorizationData L R, h.Z.IsAccessible.{w}
```

with the only ambient structural parameter `[Category.{v} C]`. This is the requested three-way conjunction, with the same universe parameter `w` on ambient local presentability and middle-functor accessibility.

- `mk` accepts exactly `hC`, `hWFS`, and the existential package.
- `of` accepts exactly `hC`, `hWFS`, one explicit `F`, and `hF : F.Z.IsAccessible.{w}`; it merely packs `⟨F,hF⟩`.
- `isLocallyPresentable`, `isWeakFactorizationSystem`, and `exists_functorialFactorizationData` return `h.1`, `h.2.1`, and `h.2.2`, respectively.
- `functorialFactorizationData h` is the noncomputable `h.2.2.choose`. This is ordinary existential choice from the proof `h`, not a supplied factorization premise, a global chosen factorization, or a uniqueness assertion.
- `functorialFactorizationData_Z_isAccessible h` is `choose_spec`, so it concerns the actual `Z` field of that same chosen factorization.
- `factorizationData h` applies Mathlib's `FunctorialFactorizationData.factorizationData`, yielding the ordinary `FactorizationData L R`, i.e. ordinary `MapFactorizationData` for each morphism.

There is no claim that choices for different proofs agree, no naturality beyond the naturality already inside `FunctorialFactorizationData`, and no substitution of either `lFun` or `rFun` for `Z`. The direct Tau Ceti source confirms that `lFun F` and `rFun F` are distinct endofunctors on `Arrow C`; neither occurs in `IsAccessibleWFS`.

## 2. Identity-left/top-right construction

The fields at lines 103–110 are exactly:

- `Z = Arrow.leftFunc`, the source projection `Arrow C ⥤ C`, not `𝟭 (Arrow C)`;
- `i = 𝟙 _`, the identity natural transformation on `Arrow.leftFunc`;
- `p = Arrow.leftToRight`, whose component at an arrow is that arrow's underlying morphism;
- `fac` is the identity-composition equation;
- `hi` is the canonical `IsIso` proof for an identity;
- `hp` is `top_apply`, with no non-trivial restriction on the second factor.

The three public computation lemmas agree with these fields by `rfl`:

```text
Z                         = Arrow.leftFunc
i.app f                   = 𝟙 f.left
p.app f                   = f.hom
```

Consequently, for every ordinary morphism `f : X ⟶ Y`, the induced `MapFactorizationData` has middle object `X`, first factor `𝟙 X`, second factor `f`, and factorization equation `𝟙 X ≫ f = f`. The first factor is an isomorphism and the second belongs to `⊤`. This is the intended factorization, not a factorization through an identity endofunctor on the arrow category.

The docs at lines 14–17 and 100–101 correctly call `Arrow.leftFunc` the source projection and identify the middle object as the source of `f`.

## 3. The WFS proof is genuinely `(isomorphisms, top)`

Mathlib defines `IsWeakFactorizationSystem L R` by the two equalities `L.rlp = R` and `R.llp = L`, together with factorization existence. The candidate supplies all three.

For `rlp`, after extensionality the forward implication to `⊤` is automatic. Conversely, an arbitrary morphism `p` has right lifting against every `i` satisfying `isomorphisms C`; the proof installs `hi : IsIso i` and uses the standard left-isomorphism lifting instance. This proves `(isomorphisms C).rlp = ⊤`.

For `llp`, let `f : A ⟶ B` lift against every morphism. Specializing to `f` itself gives a lift in

```text
A --- 𝟙 A ---> A
|               |
f               f
v               v
B --- 𝟙 B ---> B.
```

If `d : B ⟶ A` is the diagonal, `CommSq.LiftStruct.fac_left` and `fac_right` give respectively

```text
f ≫ d = 𝟙 A,    d ≫ f = 𝟙 B.
```

The candidate's `⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩` therefore supplies exactly the two-sided inverse required by `IsIso f`. Conversely, an isomorphism has left lifting against every morphism by the existing `llp_of_isIso`. Thus `⊤.llp = isomorphisms C`. The `hasFactorization` field uses the named identity-left construction above.

This is not a top/top proof. In `Type 0`, for example, the unique map `Bool → PUnit` is not an isomorphism; if every map had LLP against every map, the same self-square would give it a nonexistent two-sided inverse.

## 4. Accessibility of the actual `Z`

The accessibility lemma has the separate instance premise `[IsLocallyPresentable.{w} C]`; that premise is not present in `isWeakFactorizationSystem_isomorphisms_top`. Its proof first changes the goal from

```lean
(isomorphismsTopFactorizationData (C := C)).Z.IsAccessible.{w}
```

to

```lean
(Arrow.leftFunc : Arrow C ⥤ C).IsAccessible.{w}
```

and only then invokes instance synthesis. This explicitly documents the one permitted unfold/change and targets the actual middle-object functor. It does not silently prove accessibility of `𝟭 (Arrow C)`, `lFun`, `rFun`, or a different factor endofunctor.

In the official upstream [`Presentable/Comma.lean`](https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/CategoryTheory/Presentable/Comma.lean), consulted as corroborating source rather than as a pin-identical check, the generic non-cardinal `Arrow.leftFunc` accessibility instance assumes `[IsAccessibleCategory.{w} C]`; local presentability yields that accessibility by the existing instance in `Presentable/LocallyPresentable.lean`. Hence the intended ordinary instance chain uses local presentability as a sufficient premise and adds no smallness or regular-cardinal premise to `IsAccessibleWFS`. This is generic instance reuse, not a custom axiom. The candidate does not claim that the WFS argument itself needs local presentability.

The separate theorem `isAccessibleWFS_isomorphisms_top` then assembles the ambient instance, the named WFS proof, the named factorization, and the named proof about its actual `Z`. Its class premise is a premise of that example theorem, not a hidden instance binder in `IsAccessibleWFS`.

## 5. `Type 0` non-vacuity and the missing named concrete API

Mathlib's `Presentable/Type.lean` provides `IsLocallyPresentable.{u} (Type u)`, so at `u = w = 0` it supplies the class premise for the generic example. The anonymous example at lines 165–167 therefore expresses the correct proposition

```text
IsAccessibleWFS.{0} (isomorphisms (Type 0)) ⊤
```

without an extra cardinal or generating-set premise. This is the correct non-vacuous class identification in ordinary mathematics.

For the unique function `q : Bool → PUnit`, the generic computations in §2 already force the induced factorization to be

```text
middle object = Bool
first factor  = 𝟙 Bool
second factor = q
fac           : 𝟙 Bool ≫ q = q
hi            : IsIso (𝟙 Bool)
hp            : q ∈ ⊤.
```

There is no mathematical ambiguity and no range/surjective-injective factorization hiding here: the middle is the source `Bool`, not `PUnit`, `Set.range q`, or the identity endofunctor on arrows.

However, none of these `Bool → PUnit` assertions occurs in the candidate. The only concrete declaration is an anonymous `example` of accessibility of the two classes. An anonymous example can act as an internal elaboration check, but it cannot be referenced as a named downstream witness, and there are no named public computations carrying `q`, its ordinary `MapFactorizationData`, or the five data items above. Accordingly checklist item 5 and the named-concrete-witness part of the API requirement are **not fully met**, even though the missing facts follow immediately from the correct named generic construction.

The remedy belongs at the public example layer, not in the definition: name the `Type 0` accessibility witness and expose named `Bool → PUnit` factorization computations/membership assertions (with the factorization identity stated as identity followed by composition). No new mathematical hypothesis or replacement global construction is needed.

## 6. Adversarial hypothesis and quantifier audit

- **Category instance:** the `[Category C]` binder is structural and is explicitly declined under Q3 as necessary data for morphism properties and factorizations.
- **Ambient local presentability:** it is an explicit first conjunct, not inferred from the WFS. A WFS alone does not imply it: the candidate's general `(isomorphisms,⊤)` WFS argument also applies to a discrete category with two objects, while that category has no initial object and hence is not locally presentable. This is an ordinary reason not to delete the conjunct or pretend it follows from `hWFS`.
- **The WFS conjunct:** accessible functorial factorization data alone would not give the two orthogonality equalities. In `Type 0`, the same identity-left formulas define `FunctorialFactorizationData ⊤ ⊤` with accessible `Arrow.leftFunc`, but `(⊤,⊤)` is not a WFS: the self-square test would make the non-isomorphism `Bool → PUnit` an isomorphism. Thus `hWFS` is not vacuous baggage in the definition.
- **Existential, not universal:** the third conjunct asks for some `F` with accessible `F.Z`. No theorem in the file asserts accessibility of every functorial factorization. No necessity or equivalence of a universal strengthening is claimed; that optional strengthening is declined rather than asserted without a proof.
- **No supplied `F` premise:** the property has parameters `L` and `R`, not an additional factorization parameter. The explicit `F` in `of` is only an introduction helper. The elimination-side chosen `F` depends on the proof of the existential and is legitimate classical choice.
- **No cardinal/smallness necessity inferred:** `Functor.IsAccessible` itself existentially packages a regular cardinal, but this does not become an explicit regular-cardinal parameter or small-generating-class premise of `IsAccessibleWFS`. Instance use in the `Arrow.leftFunc` example is not evidence that small generation is necessary for the definition or for an arbitrary accessible WFS.
- **No optional AWFS additions:** no monad, comonad, algebra, coalgebra, `lFun`, or `rFun` condition is necessary for the stated target, so adding any such condition is declined. No unproved converse from accessible WFS to small generation is advertised.
- **Examples' premises:** the WFS construction needs none; the accessibility theorem explicitly needs `[IsLocallyPresentable.{w} C]`; the `Type 0` specialization discharges it using the standard `Type` instance. These scopes are mathematically appropriate.

## 7. Placement, naming, and relation to §3.2.2

The generic declarations live in `CategoryTheory.MorphismProperty` in the canonical accessible-WFS file. The small-object file contains the later small-family/cardinal constructions, but this candidate neither imports them nor duplicates `isAccessibleWFS_of_isSmall`. Its named construction is exposed before its example theorem, rather than hiding all mathematical content behind an existential corollary. No declaration naming `T.rlp.llp` is introduced here, so the `llp_rlp` naming rule imposes no missing rename in this file.

The specialized `Z`/`i`/`p` computation lemmas are appropriate public API rather than helper substitutes. The remaining public-API correction is solely the named `Type 0`/`Bool → PUnit` witness layer identified above.

## Rejected adversarial readings recorded

1. Treating `Arrow.leftFunc` as the identity endofunctor on `Arrow C`: false; it maps an arrow object to its source in `C`.
2. Replacing accessibility of `h.Z` by accessibility of either factor endofunctor: not equivalent to what the definition says and not what the proof does.
3. Reading `∃ F` as a supplied `F`, a global uniform `F`, or `∀ F`: all three quantifier readings are false.
4. Reading local presentability on the example theorems as a hidden premise of the WFS lemma or as a smallness hypothesis: false by declaration scope.
5. Treating the self-square as merely a one-sided retract argument: false; its two triangle equations give both inverse identities.

## Verification boundary

This is a source-level semantic audit only. No compilation, cache inspection, CI, full verification, or uniqueness/naturality claim is made. The core statements and ordinary proofs were checked by reconstructing their types and equations from the cited sources. Exact pinned-Mathlib instance synthesis and all anonymous-example elaboration remain outside this audit; the named concrete example deficiency is established directly from the candidate text and does not depend on compilation.
