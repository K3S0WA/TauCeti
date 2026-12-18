# Independent interpretation of WFS §3.2.1 (`accessible-wfs-literal`)

## Scope and verdict

I read only `TauCeti/CategoryTheory/MorphismProperty/Accessible.lean`, the two specified Tau Ceti direct sources, the project-pinned Mathlib sources for weak factorization systems, presentable comma categories, and presentable types, and the essential definitions/instances needed to check lifting, factorization, `Arrow.leftFunc`, `IsIso`, and local presentability.

**Verdict:** the declaration and its public generic API are literally faithful to the intended §3.2.1 definition. The identity-left construction, WFS proof, actual-`Z` accessibility proof, quantifier scope, and hypotheses all have the intended meanings, with no extraneous mathematical premises or duplication of §3.2.2. Non-vacuity is supplied by the named generic constructions: `isAccessibleWFS_isomorphisms_top` specializes to `Type 0`, and direct use of `isomorphismsTopFactorizationData.factorizationData` supplies all required `Bool ⟶ PUnit` computations. Anonymous examples are valid downstream checks; no Bool-specific permanently exported accessibility theorem or factorization-data declaration is required.

This is a source-level semantic audit. I did not edit Lean sources, run a build, or claim compilation or full verification. I do not treat optional convenience names for tests as mathematical or public-API obligations.

## 1. Definition, binders, introduction, and elimination

At `Accessible.lean:45-47`, the definition is exactly

```lean
def IsAccessibleWFS (L R : MorphismProperty C) : Prop :=
  IsLocallyPresentable.{w} C ∧ IsWeakFactorizationSystem L R ∧
    ∃ h : FunctorialFactorizationData L R, h.Z.IsAccessible.{w}
```

The conjunction associates so that the existential is the third conjunct. Both local presentability and middle-functor accessibility use the same explicit universe parameter `w`; `C` and `[Category C]` are the only ambient category parameters. The body contains no regular cardinal, small generating class, globally supplied factorization, universal accessibility assertion, AWFS structure, or monad/comonad structure.

The introduction API is correctly split:

- `IsAccessibleWFS.mk` (`55-58`) takes `hC`, `hWFS`, and the already packaged existential, then constructs the three conjuncts directly.
- `IsAccessibleWFS.of` (`62-65`) takes `hC`, `hWFS`, an explicit `F`, and `hF : F.Z.IsAccessible.{w}`; it packages exactly `⟨F, hF⟩`. Thus the local explicit-`F` argument to `of` is not an added global premise of the property.

The elimination/projection API is also complete and uses the intended fields:

- `isLocallyPresentable` returns `h.1`.
- `isWeakFactorizationSystem` returns `h.2.1`.
- `exists_functorialFactorizationData` returns the unchanged `h.2.2` existential, including actual `.Z` accessibility.
- noncomputable `functorialFactorizationData` is `h.2.2.choose`, i.e. legitimate choice of an existential witness.
- `functorialFactorizationData_Z_isAccessible` is the corresponding `choose_spec`, and concerns the chosen data's actual `.Z`.
- noncomputable `factorizationData` applies Mathlib's `FunctorialFactorizationData.factorizationData`, yielding ordinary `FactorizationData L R` (for each morphism, a `MapFactorizationData`).

No uniqueness, canonicity, or extra naturality of the chosen witness is asserted. In particular, one should not assume that choice applied to a proof built by `of` definitionally returns the originally supplied `F`; the explicit named `F` should be used for concrete computations.

The implementation never substitutes `lFun`, `rFun`, `∃ True`, coalgebras, or algebras for `F.Z` and its accessibility.

## 2. Identity-left factorization and public computations

`isomorphismsTopFactorizationData` (`103-110`) has exactly:

```lean
Z := Arrow.leftFunc
i := 𝟙 _
p := Arrow.leftToRight
```

Here `Arrow.leftFunc : Arrow C ⥤ C` is the **source projection**, with object action `f ↦ f.left`; it is not the identity endofunctor on `Arrow C`. The identity `i` is the identity natural transformation on that source functor, not an identity endofunctor on the arrow category. `Arrow.leftToRight` has component `f.hom`.

Consequently, at an arrow `f`, the middle object is `f.left`, the first factor is `𝟙 f.left`, the second factor is `f.hom`, and the generic `FunctorialFactorizationData.fac_app` gives

```text
𝟙 f.left ≫ f.hom = f.hom.
```

The `hi` field uses the identity-isomorphism instance and `hp` uses `top_apply`. This is the factorization `f = id ≫ f`, with an isomorphism on the left and an arbitrary map on the right.

The three exposed computation lemmas are exactly right and proved by `rfl`:

- `isomorphismsTopFactorizationData_Z`: `.Z = Arrow.leftFunc`;
- `isomorphismsTopFactorizationData_i_app`: `.i.app f = 𝟙 f.left`;
- `isomorphismsTopFactorizationData_p_app`: `.p.app f = f.hom`.

The generic factorization-data API supplies the remaining pointwise `fac`, `hi`, and `hp` fields. There is no need to unfold either factor endofunctor to obtain these meanings.

## 3. The WFS `(isomorphisms C, ⊤)`

The statement of `isWeakFactorizationSystem_isomorphisms_top` (`129-130`) is genuinely `IsWeakFactorizationSystem (isomorphisms C) ⊤`, not `(⊤, ⊤)`. By the pinned Mathlib class, its fields must prove `(isomorphisms C).rlp = ⊤`, `⊤.llp = isomorphisms C`, and factorization.

The proof has the intended ordinary-mathematics content:

- **RLP:** every map belongs to `⊤`; conversely, if `i` is an isomorphism, the existing left-isomorphism lifting instance gives `HasLiftingProperty i p` for every `p`. Hence every `p` has RLP against all isomorphisms.
- **LLP, lifting to isomorphism:** from `hf : ⊤.llp f`, the proof specializes lifting to `f` itself. For
  `sq : CommSq (𝟙 A) f f (𝟙 B)`, the chosen diagonal satisfies
  `sq.fac_left : f ≫ sq.lift = 𝟙 A` and
  `sq.fac_right : sq.lift ≫ f = 𝟙 B`. These are precisely the two inverse identities required by `IsIso f`; the nested constructor at line 145 matches Mathlib's `IsIso.out : ∃ inv, ...`.
- **LLP, isomorphism to lifting:** an isomorphism belongs to `⊤.llp` by the existing `MorphismProperty.llp_of_isIso`.
- **Factorization:** the named identity-left functorial factorization supplies ordinary factorization data for every morphism.

There is no `[IsLocallyPresentable C]` premise on this WFS theorem. Local presentability is discharged separately only when constructing accessible WFS examples; it remains an explicit first conjunct of `IsAccessibleWFS`, not a hidden field of the WFS proof.

## 4. Accessibility of the actual `.Z`

`isomorphismsTopFactorizationData_Z_isAccessible` (`152-156`) has the correct conclusion

```lean
(isomorphismsTopFactorizationData (C := C)).Z.IsAccessible.{w}
```

under `[IsLocallyPresentable.{w} C]`. Its documented `change` exposes precisely

```lean
(Arrow.leftFunc : Arrow C ⥤ C).IsAccessible.{w}
```

and then uses instance synthesis. This is not accessibility of `𝟭 (Arrow C)`, `lFun`, or `rFun`.

The pinned dependency chain supports this interpretation: local presentability supplies `IsAccessibleCategory.{w} C`, and `Mathlib/CategoryTheory/Presentable/Comma.lean` declares the generic instance `Functor.IsAccessible.{w} (Arrow.leftFunc : Arrow D ⥤ D)` under `[IsAccessibleCategory.{w} D]`, via the comma-category projection instance. Reusing that instance is ordinary library reuse, not introduction of a custom axiom. Any cardinal chosen internally by generic accessibility instances does not become a premise or conjunct of §3.2.1.

`isAccessibleWFS_isomorphisms_top` (`160-163`) then supplies exactly the local-presentability instance, the WFS above, the named identity-left `F`, and accessibility of that `F.Z` to `IsAccessibleWFS.of`.

## 5. Genuine `Type 0` non-vacuity and direct `Bool ⟶ PUnit` data

The public theorem `isAccessibleWFS_isomorphisms_top` specializes to

```lean
IsAccessibleWFS.{0} (isomorphisms (Type 0)) ⊤
```

using the `IsLocallyPresentable.{0} (Type 0)` instance from the pinned `Presentable/Type.lean`. The anonymous declaration at `165-167` checks exactly that specialization. The substantial mathematical object is therefore the already named generic accessibility construction; the anonymous example is only its concrete discharge, not a replacement for a missing definition.

Likewise, the public named identity-left construction and Mathlib's named `FunctorialFactorizationData.factorizationData` projection carry the concrete factorization data. Let `f` be the map `Bool ⟶ PUnit` sending every Boolean to `PUnit.unit`, and evaluate

```lean
isomorphismsTopFactorizationData.factorizationData f
```

directly. Its data have the intended meanings: the middle object is `Bool`, `i` is `𝟙 Bool`, and `p` is the original map. The `hi` field is the identity-isomorphism proof, `hp` is `top_apply`, and `fac` is the identity-composition factorization `𝟙 Bool ≫ f = f`. These observations follow from the generic `rfl` computations and ordinary `MapFactorizationData` fields, without accessibility of any different functor.

Such a `Bool` arrow and its computations can be named in downstream tests, while anonymous computation examples are equally valid checks. Neither form creates an obligation to add a Bool-specific definition or theorem to the canonical module. The public data being tested are the named generic factorization construction and its API.

Concrete tests should use this direct underlying `F`, as above, rather than the `Classical.choose`-based `IsAccessibleWFS.functorialFactorizationData` projection. Choice is a useful elimination convenience but need not definitionally return the factorization supplied to `of`; it plays no role in the direct `Bool` computations. Accessibility is separately proved for the actual `Arrow.leftFunc` middle functor. Thus the supplied construction is genuinely non-vacuous and has usable downstream tests, with no missing public Bool-specific witness.

## 6. Q3, quantifier scope, and necessity audit

The existential quantifier is exactly over one `FunctorialFactorizationData L R` with accessible actual middle-object functor. It is not a universal assertion that every factorization has accessible `Z`. The main theorem `isAccessibleWFS_isomorphisms_top` takes no supplied `F`; only the constructor `of` takes the local data argument needed to construct the existential.

The ambient `{C : Type u}`, `[Category.{v} C]`, `L`, and `R` are structural data parameters, not optional mathematical strengthenings; no counterexample is needed to justify declining their removal. The local-presentability premise on the generic example is precisely the intended ambient clause, and the explicit `F`/`hF` arguments to `of` are precisely its intended introduction interface. No regularity, smallness, generating-family, endpoint-presentability, cardinal-uniformity, AWFS, or factor-endofunctor condition is introduced. There are therefore no additional mathematical hypotheses requiring an ordinary counterexample or further Q3 justification.

No converse, uniqueness theorem, smallness theorem, or universal-accessibility generalization is advertised.

## 7. Placement, documentation, and separation from §3.2.2

The declarations live in the public generic namespace `CategoryTheory.MorphismProperty` in the canonical `MorphismProperty/Accessible.lean` home. There is no helper substitute for `IsAccessibleWFS`. The module imports only the specified generic Mathlib dependencies and does not import or reproduce the small-object development in `TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean`. In particular, it contains no `isAccessibleWFS_of_isSmall`, no small generating class, and no duplicate cardinal-accessible iteration theorem.

The module documentation correctly identifies `Arrow.leftFunc` as source projection, states the existential/actual-`Z` definition, and describes `(isomorphisms C, ⊤)` correctly. The `change` used in the accessibility proof has a nearby specific comment, as required. The naming rule for declarations involving `T.rlp.llp` is not exercised by this candidate. No target-level semantic or API gap remains: optional Bool-specific test names would be convenience only, not new theorem or data obligations.
