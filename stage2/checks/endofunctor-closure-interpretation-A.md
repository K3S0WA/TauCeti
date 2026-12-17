# Semantic interpretation: factorization endofunctors and equifier closure

## Scope and standard of review

This is a literal-source, ordinary-category-theory audit of signatures, binders, public formulas, examples, and documentation. It is **not** a compilation, elaboration, kernel-proof, build, test, or scoped-repository verification, and no such success is claimed. I did not edit either source module.

The path named in the task as `TauCeti/MorphismProperty/Factorization.lean` is absent. The intended existing files audited are:

- `TauCeti/CategoryTheory/MorphismProperty/Factorization.lean` (145 lines);
- `TauCeti/CategoryTheory/Presentable/Equifier.lean` (232 lines).

I compared them with relevant current sources under `/opt/mathlib/Mathlib`, especially `MorphismProperty/Factorization.lean`, `MorphismProperty/Concrete.lean`, `Comma/Arrow.lean`, `Endofunctor/Algebra.lean`, `Limits/Preserves/Basic.lean`, `Limits/Presentation.lean`, `ObjectProperty/{ClosedUnderIsomorphisms,ColimitsOfShape,LimitsOfShape,FullSubcategory}.lean`, and the arrow-endofunctor candidates below. I also searched the `tauceti/main` CategoryTheory tree for exact names and semantic statement patterns. No other member's findings or roadmap/progress/report files were used.

**Conclusion:** within this semantic scope, I found no added/weakened mathematical hypothesis, reversed factor, reversed closure functor, hidden `hc`/`hD`/`hX`, promotion from preservation to creation, or existential-only replacement of the requested data. The constructions and named single-equifier closure results match the intended mathematics. Remaining limitations are interface/non-vacuity packaging and explicitly deferred later theory. Necessity of hypotheses is not certified merely by their proof use.

## 1. WFS 3.1.1: literal data and roles

### 1.1 Namespace, parameters, and premises

Lines 24--29 use exactly `CategoryTheory.MorphismProperty.FunctorialFactorizationData`, with `{C : Type u} [Category.{v} C]`, implicit `{L R : MorphismProperty C}`, and explicit `(F : FunctorialFactorizationData L R)`. Thus `F.lFun`, `F.rFun`, `F.copoint`, and `F.point` have the intended dot-notation meaning. There are no extra binders for a WFS, presentability, accessibility, smallness, cardinals, model categories, chosen (co)limits, or `IsWeakFactorizationSystem`.

Mathlib's `FunctorialFactorizationData` consists precisely of `Z : Arrow C ⥤ C`, `i : Arrow.leftFunc ⟶ Z`, `p : Z ⟶ Arrow.rightFunc`, the factorization identity, and two membership fields. The four new definitions consume data already sufficient for their statements; `F.hi`/`F.hp` are not strengthened into lifting axioms.

### 1.2 Exact endofunctor and transformation meanings

The definitions at lines 34--63 mean:

| Data | Literal formula | Ordinary meaning |
|---|---|---|
| `F.lFun` | `f ↦ Arrow.mk (F.i.app f)` | first factor $i_f:f.left\to F.Z(f)$ |
| `F.lFun.map φ` | `Arrow.homMk φ.left (F.Z.map φ) (F.i.naturality φ)` | square between first factors |
| `F.rFun` | `f ↦ Arrow.mk (F.p.app f)` | second factor $p_f:F.Z(f)\to f.right$ |
| `F.rFun.map φ` | `Arrow.homMk (F.Z.map φ) φ.right (F.p.naturality φ)` | square between second factors |
| `F.copoint` | `F.lFun ⟶ 𝟭 (Arrow C)` | $i_f\to f$, not $f\to i_f$ |
| `F.copoint.app f` | left `𝟙 f.left`, right `F.p.app f` | identity on source, second factor on target |
| `F.point` | `𝟭 (Arrow C) ⟶ F.rFun` | $f\to p_f$, not $p_f\to f$ |
| `F.point.app f` | left `F.i.app f`, right `𝟙 f.right` | first factor and identity on target |

Mathlib's `Arrow.homMk u v w` uses `w : u ≫ g.hom = f.hom ≫ v`. Hence `F.i.naturality φ` and `F.p.naturality φ` have exactly the orientations needed by the two map definitions. Copoint-square commutativity is $i_f\gg p_f=f$ (up to identity); point-square commutativity is the same factorization identity in the other arrow-square orientation. This checks roles semantically, independently of simplifier success.

For `φ : f ⟶ g`, copoint naturality has identity-component equation `φ.left` and right-component equation
$$F.Z(\varphi)\gg p_g=p_f\gg\varphi.right.$$
Point naturality has left component
$$i_f\gg F.Z(\varphi)=\varphi.left\gg i_g$$
and right component `φ.right`. The source explicitly uses `F.p.naturality φ` and `F.i.naturality φ` there. The identity-component calculations are the expected `comp_id`/`id_comp` equalities. No cast is being treated as mathematical proof in this audit.

Comments identify `simp [lFun]`/`simp [rFun]` as exposure of the factors and factorization identity. These definitions do not assert comonad/monad laws, a realized WFS, lifting, or algebra/coalgebra structure. In ordinary terminology, copointed/pointed endofunctors require only the displayed transformations, so the title is not an unproved monad/comonad generalization.

### 1.3 The 16 public formula lemmas and ordinary consumption

Lines 67--113 contain exactly 16 named public formulas:

1. `lFun_obj`;
2. `lFun_obj_left`, `lFun_obj_right`, `lFun_obj_hom`;
3. `lFun_map_left`, `lFun_map_right`;
4. `rFun_obj`;
5. `rFun_obj_left`, `rFun_obj_right`, `rFun_obj_hom`;
6. `rFun_map_left`, `rFun_map_right`;
7. `copoint_app_left`, `copoint_app_right`;
8. `point_app_left`, `point_app_right`.

Their right sides are respectively `Arrow.mk (F.i.app f)`; `f.left`, `F.Z.obj f`, `F.i.app f`; `φ.left`, `F.Z.map φ`; `Arrow.mk (F.p.app f)`; `F.Z.obj f`, `f.right`, `F.p.app f`; `F.Z.map φ`, `φ.right`; `𝟙 f.left`, `F.p.app f`; and `F.i.app f`, `𝟙 f.right`. All except the bundled object equalities have `[simp]`. The four underlying definitions have `[expose]`, are in `public section`, and are data transformations rather than existence propositions.

Downstream use therefore does not require `import all` or extraction from existential witnesses. Bundled objects are available through `lFun_obj`/`rFun_obj`; maps and components have their formulas. `Arrow.hom_ext` combines component formulas into full morphism characterizations, while `Arrow.w` and `NatTrans.naturality` remain available for squares.

**Remaining full-object-use limitation:** there are no separately named bundled equalities `copoint_app`/`point_app` to an `Arrow.homMk`, nor named specialized factorization-square corollaries. A user seeking those forms uses the public definitions or combines component lemmas with `Arrow.hom_ext`, and uses `.w`/`.naturality` for squares. This is a convenience limitation, not hidden data. The non-public `MorphismProperty.Concrete` import supports internal examples; the public factorization formulas do not make consumers import that concrete construction or `import all`.

## 2. Concrete surjective--injective example

Mathlib's actual `functorialSurjectiveInjectiveFactorizationData` on `Type u` has
$$Z(f)=\operatorname{Set.range}f,\qquad i_f(x)=\langle f(x),\langle x,rfl\rangle\rangle,\qquad p_f(y)=y.val.$$
It is a `FunctorialSurjectiveInjectiveFactorizationData`, not a WFS-premise constructor.

For `Bool ⟶ PUnit` at `PUnit.unit`, lines 119--143 state the correct four formulas:

- `lFun` `.right` is literally `Set.range (fun _ : Bool ↦ PUnit.unit)`;
- `rFun` `.left` is that same range subtype;
- copoint right is literally `↾fun y : Set.range ... ↦ y.val`;
- point left is literally `↾fun b ↦ ⟨PUnit.unit, ⟨b, rfl⟩⟩`.

Thus the decomposition is
$$\mathrm{Bool}\xrightarrow{\;b\mapsto\langle(),\langle b,rfl\rangle\rangle\;}\operatorname{range}(f)\xrightarrow{\;y\mapsto y.val\;}\mathrm{PUnit},$$
whose composite returns `PUnit.unit` for every Boolean, exactly the input. Copoint is $i_f\to f$ with `𝟙 Bool` and `.val`; point is $f\to p_f$ with the explicit range witness and `𝟙 PUnit`. Projection `.val` is not replaced by a constant or opaque choice.

This is semantically non-vacuous: `⟨PUnit.unit, ⟨false, rfl⟩⟩` inhabits the range (`true` also works). The range is a singleton here, while the first map still has both Booleans as domain. The file does **not** package a named `Nonempty` theorem/instance for the range; nonemptiness follows directly from the explicit point formula. The four checks are anonymous `example`s, so they validate intent in place but are not named downstream API. No `IsWeakFactorizationSystem` premise appears.

## 3. AL 1.2.2: exact equifier closure

### 3.1 Characteristic API, non-vacuity, universes

`equifier φ ψ : ObjectProperty K` at lines 43--45 is literally `fun X ↦ φ.app X = ψ.app X`. Public `mem_equifier_iff` is `Iff.rfl`, with named `mem_equifier` and `eq_of_mem_equifier`. The definition is transparently characterized and consumable, not an opaque existence predicate.

`equifier_self : equifier φ φ = ⊤` supplies a meaningful universal case. Arbitrary equifiers can be empty, so blanket nonemptiness is neither expected nor claimed. `jointEquifier` uses `{ι : Type t}` with no smallness bound; `jointEquifier_unit` faithfully reduces a singleton joint family to the single equifier. Joint material is not used as a substitute for single-equifier closure.

Ambient categories have independent object/morphism universes. Every diagram shape is `{J : Type w} [Category.{w'} J]`, independent of `K`/`L`. No `SmallCategory`, `Small J`, `LocallySmall J`, essential-smallness, finite-shape, cardinal, accessibility, presentability, `HasColimit`, or `HasLimit` binder occurs in the requested results.

### 3.2 Repleteness retains source membership

At lines 115--122, `equifier_isClosedUnderIsomorphisms` implements Mathlib's exact field `of_iso {X Y} (e : X ≅ Y) (hX : P X) : P Y`. Both `e` and `hX` remain explicit. After cancellation by $F(e.hom)$, naturality gives
$$F(e.hom)\gg\varphi_Y=\varphi_X\gg G(e.hom),\qquad F(e.hom)\gg\psi_Y=\psi_X\gg G(e.hom),$$
so `hX : φ.app X = ψ.app X` yields equality at `Y`.

`F.map e.hom` is an isomorphism because every functor preserves isomorphisms; cancellation therefore needs no separate `F`/`G` preservation axioms. That general typeclass fact hides no mathematical input. By contrast, no instance supplies `hX`: an isomorphism alone is not claimed to manufacture source agreement.

### 3.3 Colimit closure: only `F` preserves

The literal binders at lines 125--128 are
```lean
mem_equifier_of_isColimit φ ψ
  {J} [Category J] {D : J ⥤ K} {c : Cocone D}
  [PreservesColimit D F] (hc : IsColimit c)
  (hD : ∀ j, equifier φ ψ (D.obj j)) : equifier φ ψ c.pt
```

Public consumption is exactly `mem_equifier_of_isColimit φ ψ hc hD`, with `D`/`c` inferred and preservation visibly retained as an instance premise. There is no preservation premise for `G`.

The leg calculation has the correct orientation:
$$F(c.ι_j)\gg\varphi_{c.pt}=\varphi_{D_j}\gg G(c.ι_j),$$
and similarly for $\psi$. It uses `hD j`, then returns to $F(c.ι_j)\gg\psi_{c.pt}$. `(isColimitOfPreserves F hc).hom_ext` is exactly the preserved-`F` colimit universal property needed to infer equality before precomposition. `G` need not preserve the cocone: the common postcomposite $G(c.ι_j)$ is only compared, not asserted to be a colimit leg.

The `change` exposes the mapped cocone leg, and comments say so. `simpa only [Functor.const_obj_obj]` reduces the constant diagram's object to `c.pt`; comments identify this necessary unfold rather than silently altering naturality.

### 3.4 Limit closure: only `G` preserves

Lines 146--149 are exactly dual:
```lean
mem_equifier_of_isLimit φ ψ
  {J} [Category J] {D : J ⥤ K} {c : Cone D}
  [PreservesLimit D G] (hc : IsLimit c)
  (hD : ∀ j, equifier φ ψ (D.obj j)) : equifier φ ψ c.pt
```

No `F`-preservation premise occurs. Actual leg equations are
$$\varphi_{c.pt}\gg G(c.π_j)=F(c.π_j)\gg\varphi_{D_j},$$
and similarly for $\psi$, using reversed naturality at the first step. `(isLimitOfPreserves G hc).hom_ext` removes postcomposition by all preserved `G`-limit legs. `F` occurs only on the other side of component equations; no `F`-limit or global-limit claim is needed. The `change` and constant-object reductions are explained.

Neither theorem assumes `J` nonempty or finite. For empty `J`, `hD` is vacuous but the statement remains coherent: preservation makes the image of an initial object initial under `F` (respectively terminal under `G`), so the compared maps agree by the appropriate universal property. This edge case does not justify deleting preservation generally.

### 3.5 Shape packages consume the explicit theorems

Instances at lines 167--183 take arbitrary `J : Type w` and respectively `[PreservesColimitsOfShape J F]` and `[PreservesLimitsOfShape J G]`. Mathlib's class fields are `P.colimitsOfShape J ≤ P` and `P.limitsOfShape J ≤ P`. Membership on the left carries `Nonempty` of a `ColimitOfShape`/`LimitOfShape` presentation containing `diag`, legs, `isColimit`/`isLimit`, and `prop_diag_obj`.

Accordingly `rintro X ⟨h⟩` unpacks a real presentation, followed respectively by
```lean
mem_equifier_of_isColimit φ ψ h.isColimit h.prop_diag_obj
mem_equifier_of_isLimit   φ ψ h.isLimit   h.prop_diag_obj.
```
No `hc` or `hD` is hidden or dropped. Mathlib's preservation definitions map limit/colimit (co)cones to such; they do not create or reflect them. The wrappers neither promote to creation nor generalize to all shapes: each target is exactly supplied `J`, with arbitrary universes and no finite-only restriction.

The file reuses `ObjectProperty.FullSubcategory`, `homMk`, `ι`, and the fully faithful inclusion rather than redefining them. The identity-equifier inclusion example invokes `ObjectProperty.ι_obj`; it adds no smallness or inclusion theorem.

## 4. Endofunctor-algebra witness and fixed points

The example at lines 186--194 takes arbitrary `A B : Endofunctor.Algebra (𝟭 (Type u))`, `e : A ≅ B`, and explicitly retains `hA : A.str = 𝟙 A.a`. Its local transformation from `Endofunctor.Algebra.forget (𝟭 (Type u))` to itself has `app A := A.str` and `naturality := fun _ _ f ↦ f.h`.

This is genuinely natural: Mathlib's algebra morphism condition is
$$f.f\gg B.str=A.str\gg f.f$$
for the identity endofunctor, exactly naturality of `A ↦ A.str` over the forgetful functor. Thus `e` must be an isomorphism **of algebras**, not merely carriers. Applying
```lean
(equifier_isClosedUnderIsomorphisms φ (𝟙 _)).of_iso e hA
```
concludes precisely `B.str = 𝟙 B.a`.

Repleteness therefore transports the identity-endomorphism/fixed-point property along `e`; it does not assert equality of algebra objects or carriers, nor that every algebra is identity. Explicit `hA` remains essential. The example is non-vacuous: any type with identity structure map and identity algebra isomorphism instantiates it.

The later fixed-point example uses the same transformation and proves
$$A.str=𝟙_{A.a}\iff\forall x:A.a,\ A.str(x)=x.$$
Its `change` is explained as exposing Type morphisms as functions; both directions use concrete hom equality/extensionality and `ConcreteCategory.id_apply`. This is fixed-point meaning, not equality of algebras. The transformation is reconstructed locally in two anonymous examples rather than exported as named public data; that is an example-API reuse limitation, not a weakened closure theorem.

## 5. Duplicates, documentation, and necessity

### 5.1 Semantic duplicates

Current Mathlib has no declaration/name occurrence of these `lFun`/`rFun` factorization APIs or `equifier`/`jointEquifier` in searched sources. More importantly, formula searches were used rather than treating name absence as proof. Searches for `Arrow.mk (... .i.app ...)`, `Arrow.homMk ... .Z.map`, natural-transformation component object properties, and equifier terminology found no same-statement duplicate.

Actual arrow-endofunctor candidates differ by statement:

- `SmallObject.functor` constructs a specialized small-object step using `πFunctorObj f`, with pushout/colimit premises, and has specialized `ε`; it is not the generic factorization-data construction and does not supply the same four-data package.
- `Abelian.coimageImageComparisonFunctor` uses coimage/image comparison under kernel/cokernel assumptions.
- `Functor.mapArrow` maps arrows along a functor `C ⥤ D`; it does not factor arrows and has different formulas.
- small-object iteration consumes an already given arrow endofunctor; it does not construct one from arbitrary `FunctorialFactorizationData`.

General `IsClosedUnder...` classes and preservation results are dependencies, not semantic duplicates of the equifier closure theorems. No single-equifier component-equality property with these repleteness/(co)limit statements was found in current Mathlib.

On `tauceti/main`, neither target file exists. Exact-name and semantic-formula searches over its CategoryTheory tree returned no matches. This is a scoped duplicate audit, not a proof that no differently expressed general theorem anywhere could imply a special case.

### 5.2 Documentation and deferrals

The factorization module explicitly says WFS realization and later coalgebra/algebra constructions are not proved. It introduces no `llp_rlp`, lifting aliases, monad/comonad laws, or accessibility/presentability claims; the rule that `llp_rlp` mean `T.rlp.llp` therefore has no application in these files.

The equifier module explicitly defers presentability/accessibility and denies creation assertions. It proves single-equifier closures directly and does not pass off `jointEquifier`, later accessibility, or presentability as substitutes. No global (co)limits, model-category, cardinal, essential-smallness, or `SmallCategory` premise appears. “Every colimit preserved by the source functor” and “every limit preserved by the target functor” agree with the universe-polymorphic per-cone results and shape wrappers.

Named reusable data and characteristic membership/formula APIs precede examples; no helper replaces a target declaration. Remaining API limitations are anonymous examples, no named range-`Nonempty` certificate, no bundled copoint/point app lemmas, and no named public structure-map transformation. None changes the requested statements semantically.

### 5.3 What this direction does not claim about Q3 necessity

The source uses `hX`, `hc`, `hD`, and the respective preservation instance, but **proof use is not a necessity counterexample**. These modules contain no adversarial thin-category models establishing that a premise is logically necessary. This source/API audit explicitly declines to certify such necessity claims; it also finds no docstring making those claims. Inspection establishes only the exact facts that none of these premises is omitted from its public signature, and wrappers recover `hc`/diagram membership from Mathlib's presentation structures rather than hiding them.

## Final semantic assessment

- **WFS 3.1.1:** four public data transformations have the intended first/second-factor roles, directions, map components, and naturality equations, with no WFS/accessibility premises. All 16 requested formulas are public. Ordinary consumption is real; only minor bundled-API limitations remain.
- **Concrete factorization:** range subtype, `.val` inclusion, and explicit Boolean witness are the correct decomposition/maps, directly non-vacuous and without a WFS premise.
- **AL 1.2.2:** repleteness retains `hX`; colimit closure retains `PreservesColimit D F`, `hc`, `hD`; limit closure retains `PreservesLimit D G`, `hc`, `hD`. Orientations and preserved `hom_ext` use are correct. Shape packages are arbitrary-universe preservation closures consuming those theorems, not creation or broad-smallness claims.
- **AL example:** `f.h` really gives naturality of the structure-map transformation; repleteness transports `A.str = 𝟙 A.a` to `B.str = 𝟙 B.a`, preserving fixed-point meaning without equating algebra objects.
- **Deferred:** WFS realization, co/monad laws, WFS coalgebra/algebra constructions, lifting, joint-equifier accessibility, accessibility, and presentability remain unproved/unclaimed by these modules. Hypothesis-necessity countermodels are outside what this literal source/API audit certifies.
