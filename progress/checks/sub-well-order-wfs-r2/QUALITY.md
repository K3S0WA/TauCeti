# Fresh declaration-specific quality pass

- Exact source declarations: **175** (87 public, 88 private).
- Environment declarations checked by scoped lint and native axiom audit: **483** (including generated declarations).
- Public signatures: `signatures-public-final.log`; private signatures: `signatures/*-Private.log`.
- Reuse evidence: `reuse-initial.log` and `reuse-final.log` (348 literal statement/goal/have searches, including dual-family searches).
- Source spans: `declaration-spans-final.log`; maximum span **49** lines. All nine sources pass `long_lines.py` and a separate Python character count at 100.

Quality pass:
- Q1 changed — every declaration was checked against the full pinned Mathlib text by name-independent statement fragments; no existing direct replacement was found, and the recursion/cocone/pushout APIs identified by the searches were reused.
- Q2 changed — every declaration was checked against full Tau Ceti text. Cross-file hits were consumers or shared proof shapes in this PR; the existing WFS retract lemmas are used. Ceramic returned no overlapping implementation and Linkup returned only unrelated repositories, so no overlapping open-PR implementation was found.
- Q3 declined — every exact elaborated binder is listed below; no hypothesis-weakening counterexample is claimed. The previously checked empty-class counterexample remains available for the final WFS: on `Type 0`, `J = Fin 2`, `L = R = ∅`, identity on `PUnit` has no factorization, while the other structural hypotheses hold.
- Q4 checked — all section variables, including instance binders and the deliberate `include hφ hlift hπ`, were compared with the 175 exact elaborated signatures; no hidden premise was added.
- Q5 checked — every declaration span is at most 49 lines and every source line is at most 100 characters.

Each Q3 entry starts `declined` because it supplies no new counterexample. Data/parameters are distinguished from instance and explicit proof hypotheses; all are still enumerated.

## D001 `CategoryTheory.NatTrans.app_eq_of_iso`

Module: `CategoryTheory/NatTrans`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D001-S `{X Y : C} (e : X ≅ Y) (h : τ.app X = τ'.app X) : τ.app Y = τ'.app Y`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{C : Type u_2}` — explicit index, diagram, witness, or construction input retained.
  - `{D : Type u_4}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : CategoryTheory.Category.{u_1, u_2} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : CategoryTheory.Category.{u_3, u_4} D]` — instance hypothesis retained; no weaker instance checked.
  - `{F G : CategoryTheory.Functor C D}` — explicit index, diagram, witness, or construction input retained.
  - `(τ τ' : F ⟶ G)` — explicit index, diagram, witness, or construction input retained.
  - `{X Y : C}` — explicit index, diagram, witness, or construction input retained.
  - `(e : X ≅ Y)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 39–41, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D002 `CategoryTheory.NatTrans.heq_of_heq_app`

Module: `CategoryTheory/NatTrans`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D002-S `heq_of_heq_app {C D : Type*} [Category* C] [Category* D] {F G H K : D ⥤ C}`; D002-G `heq_of_heq_app {C D : Type*} [Category* C] [Category* D] {F G H K : D ⥤ C}`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{C : Type u_2}` — explicit index, diagram, witness, or construction input retained.
  - `{D : Type u_4}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : CategoryTheory.Category.{u_1, u_2} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : CategoryTheory.Category.{u_3, u_4} D]` — instance hypothesis retained; no weaker instance checked.
  - `{F G H K : CategoryTheory.Functor D C}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 28–36, span 9 ≤ 50; all lines in this source have Python character length ≤ 100.

## D003 `TauCeti.extendOfObjectPresentations`

Module: `CategoryTheory/NatTrans`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D003-S `extendOfObjectPresentations {P Q : C ⥤ A} (u : ∀ i, D i ⥤ C)`; D003-G `extendOfObjectPresentations {P Q : C ⥤ A} (u : ∀ i, D i ⥤ C)`; D003-H1 `: P.map (iso X).hom ≫ P.map (iso X).inv = 𝟙 _`; D003-H2 `: Q.map (iso Y).hom ≫ Q.map (iso Y).inv = 𝟙 _`; D003-H3 `:= mixed (U X) (U Y) ((iso X).hom ≫ f ≫ (iso Y).inv)`; D003-H4 `: (σ (stage Y)).app (U Y) ≫ 𝟙 (Q.obj ((u (stage Y)).obj (U Y))) =`; D003-H5 `:= Category.id_comp ((σ (stage X)).app (U X) ≫`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{I : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `{A : Type u_5}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : CategoryTheory.Category.{u_4, u_5} A]` — instance hypothesis retained; no weaker instance checked.
  - `{D : I → Type u_6}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : (i : I) → CategoryTheory.Category.{u_7, u_6} (D i)]` — instance hypothesis retained; no weaker instance checked.
  - `{P Q : CategoryTheory.Functor C A}` — explicit index, diagram, witness, or construction input retained.
  - `(u : (i : I) → CategoryTheory.Functor (D i) C)` — explicit index, diagram, witness, or construction input retained.
  - `(σ : (i : I) → (u i).comp P ⟶ (u i).comp Q)` — explicit index, diagram, witness, or construction input retained.
  - `(∀ (X : C), ∃ i V, Nonempty ((u i).obj V ≅ X))` — explicit index, diagram, witness, or construction input retained.
  - `(∀ ⦃i j : I⦄ (V : D i) (W : D j) (f : (u i).obj V ⟶ (u j).obj W), CategoryTheory.CategoryStruct.comp (P.map f) ((σ j).app W) = CategoryTheory.CategoryStruct.comp ((σ i).app V) (Q.map f))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 94–128, span 35 ≤ 50; all lines in this source have Python character length ≤ 100.

## D004 `TauCeti.stageNaturalOfCommonPresentations`

Module: `CategoryTheory/NatTrans`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D004-S `∃ (k : I) (a : i ⟶ k) (b : j ⟶ k) (g : (T a).obj V ⟶ (T b).obj W),`; D004-G `∃ (k : I) (a : i ⟶ k) (b : j ⟶ k) (g : (T a).obj V ⟶ (T b).obj W),`; D004-H1 `: f = (e a).inv.app V ≫ (u k).map g ≫ (e b).hom.app W`; D004-H2 `:= (σ k).naturality g`; D004-H3 `: P.map ((e b).hom.app W) ≫ P.map ((e b).inv.app W) = 𝟙 _`; D004-H4 `: Q.map ((e a).hom.app V) ≫ Q.map ((e a).inv.app V) = 𝟙 _`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{I : Type u_2}` — explicit index, diagram, witness, or construction input retained.
  - `{C : Type u_4}` — explicit index, diagram, witness, or construction input retained.
  - `{A : Type u_6}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : CategoryTheory.Category.{u_3, u_4} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : CategoryTheory.Category.{u_5, u_6} A]` — instance hypothesis retained; no weaker instance checked.
  - `{D : I → Type u_7}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : (i : I) → CategoryTheory.Category.{u_8, u_7} (D i)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Category.{u_1, u_2} I]` — instance hypothesis retained; no weaker instance checked.
  - `(u : (i : I) → CategoryTheory.Functor (D i) C)` — explicit index, diagram, witness, or construction input retained.
  - `(T : ⦃i j : I⦄ → (i ⟶ j) → CategoryTheory.Functor (D i) (D j))` — explicit index, diagram, witness, or construction input retained.
  - `(e : ⦃i j : I⦄ → (a : i ⟶ j) → (T a).comp (u j) ≅ u i)` — explicit index, diagram, witness, or construction input retained.
  - `{P Q : CategoryTheory.Functor C A}` — explicit index, diagram, witness, or construction input retained.
  - `(σ : (i : I) → (u i).comp P ⟶ (u i).comp Q)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 61–87, span 27 ≤ 50; all lines in this source have Python character length ≤ 100.

## D005 `CategoryTheory.MorphismProperty.WellOrder.iicTopIioEquiv`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D005-S `iicTopIioEquiv (j : J) : Set.Iio j ≃o Set.Iio (⟨j, le_rfl⟩ : Set.Iic j) where`; D005-G `iicTopIioEquiv (j : J) : Set.Iio j ≃o Set.Iio (⟨j, le_rfl⟩ : Set.Iic j) where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 128–139, span 12 ≤ 50; all lines in this source have Python character length ≤ 100.

## D006 `CategoryTheory.MorphismProperty.WellOrder.iicTopLatchingEquivalence`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D006-S `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).symm.trans`; D006-G `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).symm.trans`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 144–149, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D007 `CategoryTheory.MorphismProperty.WellOrder.latchingIndexIioFunctor`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D007-S `Set.Iio j ⥤ (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory where`; D007-G `Set.Iio j ⥤ (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 45–55, span 11 ≤ 50; all lines in this source have Python character length ≤ 100.

## D008 `CategoryTheory.MorphismProperty.WellOrder.latchingIndexIioInverse`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D008-S `(latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory ⥤ Set.Iio j where`; D008-G `(latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory ⥤ Set.Iio j where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 60–68, span 9 ≤ 50; all lines in this source have Python character length ≤ 100.

## D009 `CategoryTheory.MorphismProperty.WellOrder.restriction`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D009-S `restriction (X : J ⥤ C) (t : J) : Set.Iio t ⥤ C :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 34–35, span 2 ≤ 50; all lines in this source have Python character length ≤ 100.

## D010 `CategoryTheory.MorphismProperty.WellOrder.restrictionMap`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D010-S `restriction S t ⟶ restriction T t :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `(S ⟶ T)` — explicit index, diagram, witness, or construction input retained.
  - `(t : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 38–40, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D011 `CategoryTheory.MorphismProperty.latchingIndexIioEquivalence`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D011-S `Set.Iio j ≌ (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory where`; D011-G `Set.Iio j ≌ (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 82–98, span 17 ≤ 50; all lines in this source have Python character length ≤ 100.

## D012 `CategoryTheory.MorphismProperty.latchingIndexIioEquivalence_functor_obj_inverse_obj`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D012-S `((latchingIndexIioEquivalence j).inverse.obj u) = u`; D012-G `((latchingIndexIioEquivalence j).inverse.obj u) = u`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
  - `(u : (⊤.latchingIndex j).FullSubcategory)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 111–117, span 7 ≤ 50; all lines in this source have Python character length ≤ 100.

## D013 `CategoryTheory.MorphismProperty.latchingIndexIioEquivalence_inverse_obj_functor_obj`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D013-S `latchingIndexIioEquivalence_inverse_obj_functor_obj (j : J) (s : Set.Iio j) :`; D013-G `latchingIndexIioEquivalence_inverse_obj_functor_obj (j : J) (s : Set.Iio j) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
  - `(s : ↑(Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 102–107, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D014 `CategoryTheory.MorphismProperty.WellOrder.FromLast.Compatible`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D014-S `c.ι.app ⟨i, hi⟩ ≫ top = τ.app ⟨i, hi⟩ ≫ Y.map (homOfLE hi.le)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{Z : CategoryTheory.Functor (↑(Set.Iio j)) C}` — explicit index, diagram, witness, or construction input retained.
  - `(Z ⟶ CategoryTheory.MorphismProperty.WellOrder.restriction Y j)` — explicit index, diagram, witness, or construction input retained.
  - `(c : CategoryTheory.Limits.Cocone Z)` — explicit index, diagram, witness, or construction input retained.
  - `(c.pt ⟶ Y.obj j)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 224–225, span 2 ≤ 50; all lines in this source have Python character length ≤ 100.

## D015 `CategoryTheory.MorphismProperty.WellOrder.ToLast.Compatible`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D015-S `X.map (homOfLE hi.le) ≫ top = τ.app ⟨i, hi⟩ ≫ c.ι.app ⟨i, hi⟩`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{X : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{Z : CategoryTheory.Functor (↑(Set.Iio j)) C}` — explicit index, diagram, witness, or construction input retained.
  - `(CategoryTheory.MorphismProperty.WellOrder.restriction X j ⟶ Z)` — explicit index, diagram, witness, or construction input retained.
  - `(c : CategoryTheory.Limits.Cocone Z)` — explicit index, diagram, witness, or construction input retained.
  - `(X.obj j ⟶ c.pt)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 174–175, span 2 ≤ 50; all lines in this source have Python character length ≤ 100.

## D016 `CategoryTheory.MorphismProperty.WellOrder.fixedCocone`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D016-S `fixedCocone (X : J ⥤ C) (j : J) : Cocone (restriction X j) :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : CategoryTheory.Functor J C)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 310–311, span 2 ≤ 50; all lines in this source have Python character length ≤ 100.

## D017 `CategoryTheory.MorphismProperty.WellOrder.fromLast`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D017-S `fromLast {j : J} {Y : J ⥤ C} {Z : Set.Iio j ⥤ C} (τ : Z ⟶ restriction Y j)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{Z : CategoryTheory.Functor (↑(Set.Iio j)) C}` — explicit index, diagram, witness, or construction input retained.
  - `(τ : Z ⟶ CategoryTheory.MorphismProperty.WellOrder.restriction Y j)` — explicit index, diagram, witness, or construction input retained.
  - `(c : CategoryTheory.Limits.Cocone Z)` — explicit index, diagram, witness, or construction input retained.
  - `(top : c.pt ⟶ Y.obj j)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 247–251, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D018 `CategoryTheory.MorphismProperty.WellOrder.fromLast_app_of_lt`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D018-S `(fromLast τ c top h).app ⟨i, hi.le⟩ = (ofCoconeObjIso c i hi).hom ≫ τ.app ⟨i, hi⟩`; D018-G `(fromLast τ c top h).app ⟨i, hi.le⟩ = (ofCoconeObjIso c i hi).hom ≫ τ.app ⟨i, hi⟩`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{Z : CategoryTheory.Functor (↑(Set.Iio j)) C}` — explicit index, diagram, witness, or construction input retained.
  - `(τ : Z ⟶ CategoryTheory.MorphismProperty.WellOrder.restriction Y j)` — explicit index, diagram, witness, or construction input retained.
  - `(c : CategoryTheory.Limits.Cocone Z)` — explicit index, diagram, witness, or construction input retained.
  - `(top : c.pt ⟶ Y.obj j)` — explicit index, diagram, witness, or construction input retained.
  - `(h : CategoryTheory.MorphismProperty.WellOrder.FromLast.Compatible τ c top)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(i : J)` — explicit index, diagram, witness, or construction input retained.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 282–287, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D019 `CategoryTheory.MorphismProperty.WellOrder.fromLast_app_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D019-S `(fromLast τ c top h).app ⟨j, by simp⟩ = (ofCoconeObjIsoPt c).hom ≫ top`; D019-G `(fromLast τ c top h).app ⟨j, by simp⟩ = (ofCoconeObjIsoPt c).hom ≫ top`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{Z : CategoryTheory.Functor (↑(Set.Iio j)) C}` — explicit index, diagram, witness, or construction input retained.
  - `(τ : Z ⟶ CategoryTheory.MorphismProperty.WellOrder.restriction Y j)` — explicit index, diagram, witness, or construction input retained.
  - `(c : CategoryTheory.Limits.Cocone Z)` — explicit index, diagram, witness, or construction input retained.
  - `(top : c.pt ⟶ Y.obj j)` — explicit index, diagram, witness, or construction input retained.
  - `(h : CategoryTheory.MorphismProperty.WellOrder.FromLast.Compatible τ c top)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 291–297, span 7 ≤ 50; all lines in this source have Python character length ≤ 100.

## D020 `CategoryTheory.MorphismProperty.WellOrder.iicDiagram`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D020-S `iicDiagram (X : J ⥤ C) (j : J) : Set.Iic j ⥤ C :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 36–37, span 2 ≤ 50; all lines in this source have Python character length ≤ 100.

## D021 `CategoryTheory.MorphismProperty.WellOrder.iicIioSuccEquiv`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D021-S `Set.Iic j ≃o Set.Iio (Order.succ j) where`; D021-G `Set.Iic j ≃o Set.Iio (Order.succ j) where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 72–85, span 14 ≤ 50; all lines in this source have Python character length ≤ 100.

## D022 `CategoryTheory.MorphismProperty.WellOrder.iicIioSuccEquiv_symm_apply`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D022-S `iicIioSuccEquiv_symm_apply [SuccOrder J] {j : J} (hj : ¬IsMax j)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(hj : ¬IsMax j)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(k : ↑(Set.Iio (Order.succ j)))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 89–92, span 4 ≤ 50; all lines in this source have Python character length ≤ 100.

## D023 `CategoryTheory.MorphismProperty.WellOrder.iicToIio`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D023-S `iicToIio {i j : J} (h : i < j) : Set.Iic i →o Set.Iio j where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{i j : J}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 50–52, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D024 `CategoryTheory.MorphismProperty.WellOrder.iicToIio_apply`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D024-S `iicToIio_apply {i j : J} (h : i < j) (k : Set.Iic i) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{i j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(h : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(k : ↑(Set.Iic i))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 56–57, span 2 ≤ 50; all lines in this source have Python character length ≤ 100.

## D025 `CategoryTheory.MorphismProperty.WellOrder.iicToIio_le`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D025-S `iicToIio_le {i j : J} (hi : i < j) (a : Set.Iic i) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{i j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(a : ↑(Set.Iic i))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 60–61, span 2 ≤ 50; all lines in this source have Python character length ≤ 100.

## D026 `CategoryTheory.MorphismProperty.WellOrder.iicTopLatchingDiagramIso`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D026-S `latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙ iicDiagram X j :=`; D026-G `latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙ iicDiagram X j :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : CategoryTheory.Functor J C)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 95–102, span 8 ≤ 50; all lines in this source have Python character length ≤ 100.

## D027 `CategoryTheory.MorphismProperty.WellOrder.iicTopLatchingDiagramIso_hom_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D027-S `iicTopLatchingDiagramIso_hom_app (X : J ⥤ C) (j : J)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : CategoryTheory.Functor J C)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
  - `(u : (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 106–109, span 4 ≤ 50; all lines in this source have Python character length ≤ 100.

## D028 `CategoryTheory.MorphismProperty.WellOrder.iicTopLatchingDiagramIso_inv_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D028-S `iicTopLatchingDiagramIso_inv_app (X : J ⥤ C) (j : J)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : CategoryTheory.Functor J C)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
  - `(u : (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 113–116, span 4 ≤ 50; all lines in this source have Python character length ≤ 100.

## D029 `CategoryTheory.MorphismProperty.WellOrder.iicTopLatchingObjIso`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D029-S `MorphismProperty.latchingObj (⊤ : MorphismProperty (Set.Iic j)) (iicDiagram X j)`; D029-G `MorphismProperty.latchingObj (⊤ : MorphismProperty (Set.Iic j)) (iicDiagram X j)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : CategoryTheory.Functor J C)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram j).comp X)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram ⟨j, ⋯⟩).comp (CategoryTheory.MorphismProperty.WellOrder.iicDiagram X j))]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 119–125, span 7 ≤ 50; all lines in this source have Python character length ≤ 100.

## D030 `CategoryTheory.MorphismProperty.WellOrder.natTransIioBot`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D030-S `natTransIioBot [OrderBot J] {X Y : Set.Iio (⊥ : J) ⥤ C} : X ⟶ Y where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor (↑(Set.Iio ⊥)) C}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 41–45, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D031 `CategoryTheory.MorphismProperty.WellOrder.toLast`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D031-S `toLast {j : J} {X : J ⥤ C} {Z : Set.Iio j ⥤ C} (τ : restriction X j ⟶ Z)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{X : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{Z : CategoryTheory.Functor (↑(Set.Iio j)) C}` — explicit index, diagram, witness, or construction input retained.
  - `(τ : CategoryTheory.MorphismProperty.WellOrder.restriction X j ⟶ Z)` — explicit index, diagram, witness, or construction input retained.
  - `(c : CategoryTheory.Limits.Cocone Z)` — explicit index, diagram, witness, or construction input retained.
  - `(top : X.obj j ⟶ c.pt)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 198–202, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D032 `CategoryTheory.MorphismProperty.WellOrder.toLastFixed`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D032-S `toLastFixed {j : J} {T X : J ⥤ C} (τ : restriction T j ⟶ restriction X j)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{T X : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `(τ : CategoryTheory.MorphismProperty.WellOrder.restriction T j ⟶ CategoryTheory.MorphismProperty.WellOrder.restriction X j)` — explicit index, diagram, witness, or construction input retained.
  - `(top : T.obj j ⟶ X.obj j)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 357–360, span 4 ≤ 50; all lines in this source have Python character length ≤ 100.

## D033 `CategoryTheory.MorphismProperty.WellOrder.toLastFixed_app_of_lt`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D033-S `(toLastFixed τ top h).app ⟨i, hi.le⟩ = τ.app ⟨i, hi⟩`; D033-G `(toLastFixed τ top h).app ⟨i, hi.le⟩ = τ.app ⟨i, hi⟩`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{T X : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `(τ : CategoryTheory.MorphismProperty.WellOrder.restriction T j ⟶ CategoryTheory.MorphismProperty.WellOrder.restriction X j)` — explicit index, diagram, witness, or construction input retained.
  - `(top : T.obj j ⟶ X.obj j)` — explicit index, diagram, witness, or construction input retained.
  - `(h : CategoryTheory.MorphismProperty.WellOrder.ToLast.Compatible τ (CategoryTheory.MorphismProperty.WellOrder.fixedCocone X j) top)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(i : J)` — explicit index, diagram, witness, or construction input retained.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 364–371, span 8 ≤ 50; all lines in this source have Python character length ≤ 100.

## D034 `CategoryTheory.MorphismProperty.WellOrder.toLastFixed_app_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D034-S `(toLastFixed τ top h).app ⟨j, by simp⟩ = top`; D034-G `(toLastFixed τ top h).app ⟨j, by simp⟩ = top`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{T X : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `(τ : CategoryTheory.MorphismProperty.WellOrder.restriction T j ⟶ CategoryTheory.MorphismProperty.WellOrder.restriction X j)` — explicit index, diagram, witness, or construction input retained.
  - `(top : T.obj j ⟶ X.obj j)` — explicit index, diagram, witness, or construction input retained.
  - `(h : CategoryTheory.MorphismProperty.WellOrder.ToLast.Compatible τ (CategoryTheory.MorphismProperty.WellOrder.fixedCocone X j) top)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 375–380, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D035 `CategoryTheory.MorphismProperty.WellOrder.toLast_app_of_lt`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D035-S `(toLast τ c top h).app ⟨i, hi.le⟩ = τ.app ⟨i, hi⟩ ≫ (ofCoconeObjIso c i hi).inv`; D035-G `(toLast τ c top h).app ⟨i, hi.le⟩ = τ.app ⟨i, hi⟩ ≫ (ofCoconeObjIso c i hi).inv`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{X : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{Z : CategoryTheory.Functor (↑(Set.Iio j)) C}` — explicit index, diagram, witness, or construction input retained.
  - `(τ : CategoryTheory.MorphismProperty.WellOrder.restriction X j ⟶ Z)` — explicit index, diagram, witness, or construction input retained.
  - `(c : CategoryTheory.Limits.Cocone Z)` — explicit index, diagram, witness, or construction input retained.
  - `(top : X.obj j ⟶ c.pt)` — explicit index, diagram, witness, or construction input retained.
  - `(h : CategoryTheory.MorphismProperty.WellOrder.ToLast.Compatible τ c top)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(i : J)` — explicit index, diagram, witness, or construction input retained.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 263–268, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D036 `CategoryTheory.MorphismProperty.WellOrder.toLast_app_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D036-S `(toLast τ c top h).app ⟨j, by simp⟩ = top ≫ (ofCoconeObjIsoPt c).inv`; D036-G `(toLast τ c top h).app ⟨j, by simp⟩ = top ≫ (ofCoconeObjIsoPt c).inv`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{X : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{Z : CategoryTheory.Functor (↑(Set.Iio j)) C}` — explicit index, diagram, witness, or construction input retained.
  - `(τ : CategoryTheory.MorphismProperty.WellOrder.restriction X j ⟶ Z)` — explicit index, diagram, witness, or construction input retained.
  - `(c : CategoryTheory.Limits.Cocone Z)` — explicit index, diagram, witness, or construction input retained.
  - `(top : X.obj j ⟶ c.pt)` — explicit index, diagram, witness, or construction input retained.
  - `(h : CategoryTheory.MorphismProperty.WellOrder.ToLast.Compatible τ c top)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 272–278, span 7 ≤ 50; all lines in this source have Python character length ≤ 100.

## D037 `CategoryTheory.MorphismProperty.WellOrder.topIio`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D037-S `topIio (s : J) (hs : s < j) : Set.Iio (⟨j, le_rfl⟩ : Set.Iic j) :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(s : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 66–67, span 2 ≤ 50; all lines in this source have Python character length ≤ 100.

## D038 `CategoryTheory.MorphismProperty.WellOrder.ι_iicTopLatchingObjIso_hom`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D038-S `[HasColimit (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙`; D038-G `[HasColimit (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : CategoryTheory.Functor J C)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram j).comp X)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram ⟨j, ⋯⟩).comp (CategoryTheory.MorphismProperty.WellOrder.iicDiagram X j))]` — instance hypothesis retained; no weaker instance checked.
  - `(u : (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 129–140, span 12 ≤ 50; all lines in this source have Python character length ≤ 100.

## D039 `CategoryTheory.MorphismProperty.WellOrder.FromLast.app`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D039-S `app (i : J) (hi : i ≤ j) : (ofCocone c).obj ⟨i, hi⟩ ⟶ Y.obj i :=`; D039-G `app (i : J) (hi : i ≤ j) : (ofCocone c).obj ⟨i, hi⟩ ⟶ Y.obj i :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{Z : ↑(Set.Iio j) ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `(Z ⟶ WellOrder.restriction Y j)` — explicit index, diagram, witness, or construction input retained.
  - `(c : Cocone Z)` — explicit index, diagram, witness, or construction input retained.
  - `(c.pt ⟶ Y.obj j)` — explicit index, diagram, witness, or construction input retained.
  - `(i : J)` — explicit index, diagram, witness, or construction input retained.
  - `(hi : i ≤ j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 210–219, span 10 ≤ 50; all lines in this source have Python character length ≤ 100.

## D040 `CategoryTheory.MorphismProperty.WellOrder.FromLast.naturality`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D040-S `(ofCocone c).map (homOfLE f : (⟨i₁, f.trans hi₂⟩ : Set.Iic j) ⟶ ⟨i₂, hi₂⟩) ≫`; D040-G `(ofCocone c).map (homOfLE f : (⟨i₁, f.trans hi₂⟩ : Set.Iic j) ⟶ ⟨i₂, hi₂⟩) ≫`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{Z : ↑(Set.Iio j) ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `(τ : Z ⟶ WellOrder.restriction Y j)` — explicit index, diagram, witness, or construction input retained.
  - `(c : Cocone Z)` — explicit index, diagram, witness, or construction input retained.
  - `(top : c.pt ⟶ Y.obj j)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 227–242, span 16 ≤ 50; all lines in this source have Python character length ≤ 100.

## D041 `CategoryTheory.MorphismProperty.WellOrder.ToLast.app`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D041-S `app (i : J) (hi : i ≤ j) : X.obj i ⟶ (ofCocone c).obj ⟨i, hi⟩ :=`; D041-G `app (i : J) (hi : i ≤ j) : X.obj i ⟶ (ofCocone c).obj ⟨i, hi⟩ :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{X : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{Z : ↑(Set.Iio j) ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `(WellOrder.restriction X j ⟶ Z)` — explicit index, diagram, witness, or construction input retained.
  - `(c : Cocone Z)` — explicit index, diagram, witness, or construction input retained.
  - `(X.obj j ⟶ c.pt)` — explicit index, diagram, witness, or construction input retained.
  - `(i : J)` — explicit index, diagram, witness, or construction input retained.
  - `(hi : i ≤ j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 157–169, span 13 ≤ 50; all lines in this source have Python character length ≤ 100.

## D042 `CategoryTheory.MorphismProperty.WellOrder.ToLast.naturality`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D042-S `(ofCocone c).map (homOfLE f : (⟨i₁, f.trans hi₂⟩ : Set.Iic j) ⟶ ⟨i₂, hi₂⟩)`; D042-G `(ofCocone c).map (homOfLE f : (⟨i₁, f.trans hi₂⟩ : Set.Iic j) ⟶ ⟨i₂, hi₂⟩)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{X : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{Z : ↑(Set.Iio j) ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `(τ : WellOrder.restriction X j ⟶ Z)` — explicit index, diagram, witness, or construction input retained.
  - `(c : Cocone Z)` — explicit index, diagram, witness, or construction input retained.
  - `(top : X.obj j ⟶ c.pt)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 177–193, span 17 ≤ 50; all lines in this source have Python character length ≤ 100.

## D043 `CategoryTheory.MorphismProperty.WellOrder.lt_or_eq_and_lt_or_eq_of_le_of_le`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D043-S `i₂ < j ∨ (i₂ = j ∧ (i₁ < j ∨ i₁ = j))`; D043-G `i₂ < j ∨ (i₂ = j ∧ (i₁ < j ∨ i₁ = j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{i₁ i₂ j : J}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 144–149, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D044 `CategoryTheory.MorphismProperty.WellOrder.ofCoconeFixedIso`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D044-S `ofCoconeFixedIso (X : J ⥤ C) (j : J) : ofCocone (fixedCocone X j) ≅ iicDiagram X j where`; D044-G `ofCoconeFixedIso (X : J ⥤ C) (j : J) : ofCocone (fixedCocone X j) ≅ iicDiagram X j where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : J ⥤ C)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 314–338, span 25 ≤ 50; all lines in this source have Python character length ≤ 100.

## D045 `CategoryTheory.MorphismProperty.WellOrder.ofCoconeFixedIso_hom_app_of_lt`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D045-S `(ofCoconeObjIso (fixedCocone X j) i hi).hom`; D045-G `(ofCoconeObjIso (fixedCocone X j) i hi).hom`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : J ⥤ C)` — explicit index, diagram, witness, or construction input retained.
  - `(j i : J)` — explicit index, diagram, witness, or construction input retained.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 341–346, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D046 `CategoryTheory.MorphismProperty.WellOrder.ofCoconeFixedIso_hom_app_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D046-S `(ofCoconeObjIsoPt (fixedCocone X j)).hom`; D046-G `(ofCoconeObjIsoPt (fixedCocone X j)).hom`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : J ⥤ C)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 349–354, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D047 `CategoryTheory.MorphismProperty.WellOrder.LiftOn`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D047-S `LiftOn {S T X Y : J ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y) (a : S ⟶ X) (b : T ⟶ Y)`; D047-G `LiftOn {S T X Y : J ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y) (a : S ⟶ X) (b : T ⟶ Y)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `(φ : S ⟶ T)` — explicit index, diagram, witness, or construction input retained.
  - `(π : X ⟶ Y)` — explicit index, diagram, witness, or construction input retained.
  - `(a : S ⟶ X)` — explicit index, diagram, witness, or construction input retained.
  - `(b : T ⟶ Y)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 35–40, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D048 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.extend`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D048-S `extend (d : LiftOn φ π a b sq (Set.Iio j))`; D048-G `extend (d : LiftOn φ π a b sq (Set.Iio j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : CategoryTheory.CategoryStruct.comp a π = CategoryTheory.CategoryStruct.comp φ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_3 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram j).comp S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram j).comp T)]` — instance hypothesis retained; no weaker instance checked.
  - `[CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram j).comp X)]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 161–185, span 25 ≤ 50; all lines in this source have Python character length ≤ 100.

## D049 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.extend_l_app_of_lt`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D049-S `extend_l_app_of_lt (d : LiftOn φ π a b sq (Set.Iio j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : CategoryTheory.CategoryStruct.comp a π = CategoryTheory.CategoryStruct.comp φ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_3 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram j).comp S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram j).comp T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram j).comp X)]` — instance hypothesis retained; no weaker instance checked.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.LiftOn φ π a b sq (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `(hlift : CategoryTheory.HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))` — explicit proof hypothesis retained; no counterexample supplied.
  - `(i : J)` — explicit index, diagram, witness, or construction input retained.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 195–199, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D050 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.compatible_newLift`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D050-S `ToLast.Compatible d.l (fixedCocone X j) (newLift d hlift)`; D050-G `ToLast.Compatible d.l (fixedCocone X j) (newLift d hlift)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `(d : WellOrder.LiftOn φ π a b sq (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `(hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 136–157, span 22 ≤ 50; all lines in this source have Python character length ≤ 100.

## D051 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.cornerSquare`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D051-S `CommSq (upper d) (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j) (b.app j)`; D051-G `CommSq (upper d) (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j) (b.app j)`; D051-H1 `:= congr_app d.fac_right ((latchingIndexIioEquivalence j).inverse.obj u)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `(d : WellOrder.LiftOn φ π a b sq (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 93–112, span 20 ≤ 50; all lines in this source have Python character length ≤ 100.

## D052 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.corner_newLift`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D052-S `corner_newLift (d : LiftOn φ π a b sq (Set.Iio j))`; D052-G `corner_newLift (d : LiftOn φ π a b sq (Set.Iio j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `(d : WellOrder.LiftOn φ π a b sq (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `(hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 122–127, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D053 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.extend_l_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D053-S `extend_l_app (d : LiftOn φ π a b sq (Set.Iio j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `(d : WellOrder.LiftOn φ π a b sq (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `(hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))` — explicit proof hypothesis retained; no counterexample supplied.
  - `(k : ↑(Set.Iic j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 187–191, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D054 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.inl_upper`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D054-S `inl_upper (d : LiftOn φ π a b sq (Set.Iio j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `(d : WellOrder.LiftOn φ π a b sq (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 79–83, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D055 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.inr_upper`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D055-S `upper d = colimMap (reindex d.l) ≫ MorphismProperty.latchingMap ⊤ X j`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `(d : WellOrder.LiftOn φ π a b sq (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 86–90, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D056 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.newLift`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D056-S `newLift (d : LiftOn φ π a b sq (Set.Iio j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 116–120, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D057 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.newLift_fac_right`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D057-S `newLift_fac_right (d : LiftOn φ π a b sq (Set.Iio j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `(d : WellOrder.LiftOn φ π a b sq (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `(hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 129–133, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D058 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.reindex`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D058-S `reindex {S T : J ⥤ C} (τ : subsetDiagram S (Set.Iio j) ⟶ subsetDiagram T (Set.Iio j)) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{S T : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `(WellOrder.subsetDiagram S (Set.Iio j) ⟶ WellOrder.subsetDiagram T (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 48–52, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D059 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.upper`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D059-S `:= congr_app d.fac_left ((latchingIndexIioEquivalence j).inverse.obj u)`; D059-G `:= congr_app d.fac_left ((latchingIndexIioEquivalence j).inverse.obj u)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 61–76, span 16 ≤ 50; all lines in this source have Python character length ≤ 100.

## D060 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.compareObj`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D060-S `factorizationPresheaf φ).sections) {i₁ i₂ : Set.Iio j} (h : i₁ ≤ i₂) :`; D060-G `factorizationPresheaf φ).sections) {i₁ i₂ : Set.Iio j} (h : i₁ ≤ i₂) :`; D060-H1 `:= x.property (homOfLE h).op`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(⋯.functor.op.comp (CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf φ)).sections)` — explicit index, diagram, witness, or construction input retained.
  - `{i₁ i₂ : ↑(Set.Iio j)}` — explicit index, diagram, witness, or construction input retained.
  - `(h : i₁ ≤ i₂)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 435–440, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D061 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.congr_Z_map`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D061-S `congr_Z_map {s : Set J} {d d' : FactorizationOn φ s} (h : d = d') {a b : s}`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{s : Set J}` — explicit index, diagram, witness, or construction input retained.
  - `{d d' : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ s}` — explicit index, diagram, witness, or construction input retained.
  - `(h : d = d')` — explicit proof hypothesis retained; no counterexample supplied.
  - `{a b : ↑s}` — explicit index, diagram, witness, or construction input retained.
  - `(f : a ⟶ b)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 416–420, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D062 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.congr_i_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D062-S `congr_i_app {s : Set J} {d d' : FactorizationOn φ s} (h : d = d') (a : s) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{s : Set J}` — explicit index, diagram, witness, or construction input retained.
  - `{d d' : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ s}` — explicit index, diagram, witness, or construction input retained.
  - `(h : d = d')` — explicit proof hypothesis retained; no counterexample supplied.
  - `(a : ↑s)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 423–426, span 4 ≤ 50; all lines in this source have Python character length ≤ 100.

## D063 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.congr_p_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D063-S `congr_p_app {s : Set J} {d d' : FactorizationOn φ s} (h : d = d') (a : s) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{s : Set J}` — explicit index, diagram, witness, or construction input retained.
  - `{d d' : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ s}` — explicit index, diagram, witness, or construction input retained.
  - `(h : d = d')` — explicit proof hypothesis retained; no counterexample supplied.
  - `(a : ↑s)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 429–432, span 4 ≤ 50; all lines in this source have Python character length ≤ 100.

## D064 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.glue`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D064-S `factorizationPresheaf φ).sections) : FactorizationOn φ (Set.Iio j) where`; D064-G `factorizationPresheaf φ).sections) : FactorizationOn φ (Set.Iio j) where`; D064-H1 `:= (stage x i₃).Z.map_comp`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 514–552, span 39 ≤ 50; all lines in this source have Python character length ≤ 100.

## D065 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.glue_Z_obj`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D065-S `glue_Z_obj (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(⋯.functor.op.comp (CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf φ)).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(i : ↑(Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 556–558, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D066 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.glue_i_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D066-S `glue_i_app (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(⋯.functor.op.comp (CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf φ)).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(i : ↑(Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 562–564, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D067 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.glue_p_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D067-S `glue_p_app (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(⋯.functor.op.comp (CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf φ)).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(i : ↑(Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 568–570, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D068 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrictIic`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D068-S `restrictIic (d : FactorizationOn φ (Set.Iic j)) {i : J} (h : i ≤ j) :`; D068-G `restrictIic (d : FactorizationOn φ (Set.Iic j)) {i : J} (h : i ≤ j) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 339–350, span 12 ≤ 50; all lines in this source have Python character length ≤ 100.

## D069 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrictIicOfLT`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D069-S `restrictIicOfLT (d : FactorizationOn φ (Set.Iio j)) {i : J} (h : i < j) :`; D069-G `restrictIicOfLT (d : FactorizationOn φ (Set.Iio j)) {i : J} (h : i < j) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 575–585, span 11 ≤ 50; all lines in this source have Python character length ≤ 100.

## D070 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrictIicOfLT_Z_obj`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D070-S `restrictIicOfLT_Z_obj (d : FactorizationOn φ (Set.Iio j)) {i : J} (h : i < j)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `{i : J}` — explicit index, diagram, witness, or construction input retained.
  - `(h : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(k : ↑(Set.Iic i))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 589–590, span 2 ≤ 50; all lines in this source have Python character length ≤ 100.

## D071 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrictIicOfLT_glue`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D071-S `restrictIicOfLT_glue (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙`; D071-G `restrictIicOfLT_glue (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙`; D071-H1 `:= restrictIicOfLT_glue_Z x hi`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(⋯.functor.op.comp (CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf φ)).sections)` — explicit index, diagram, witness, or construction input retained.
  - `{i : J}` — explicit index, diagram, witness, or construction input retained.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 622–648, span 27 ≤ 50; all lines in this source have Python character length ≤ 100.

## D072 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrictIicOfLT_i_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D072-S `restrictIicOfLT_i_app (d : FactorizationOn φ (Set.Iio j)) {i : J} (h : i < j)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `{i : J}` — explicit index, diagram, witness, or construction input retained.
  - `(h : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(k : ↑(Set.Iic i))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 594–595, span 2 ≤ 50; all lines in this source have Python character length ≤ 100.

## D073 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrictIicOfLT_p_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D073-S `restrictIicOfLT_p_app (d : FactorizationOn φ (Set.Iio j)) {i : J} (h : i < j)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `{i : J}` — explicit index, diagram, witness, or construction input retained.
  - `(h : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(k : ↑(Set.Iic i))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 599–600, span 2 ≤ 50; all lines in this source have Python character length ≤ 100.

## D074 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrictIic_Z_obj`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D074-S `restrictIic_Z_obj (d : FactorizationOn φ (Set.Iic j)) {i : J} (h : i ≤ j)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iic j))` — explicit index, diagram, witness, or construction input retained.
  - `{i : J}` — explicit index, diagram, witness, or construction input retained.
  - `(h : i ≤ j)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(k : ↑(Set.Iic i))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 354–355, span 2 ≤ 50; all lines in this source have Python character length ≤ 100.

## D075 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrictIic_i_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D075-S `restrictIic_i_app (d : FactorizationOn φ (Set.Iic j)) {i : J} (h : i ≤ j)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iic j))` — explicit index, diagram, witness, or construction input retained.
  - `{i : J}` — explicit index, diagram, witness, or construction input retained.
  - `(h : i ≤ j)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(k : ↑(Set.Iic i))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 359–361, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D076 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrictIic_p_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D076-S `restrictIic_p_app (d : FactorizationOn φ (Set.Iic j)) {i : J} (h : i ≤ j)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iic j))` — explicit index, diagram, witness, or construction input retained.
  - `{i : J}` — explicit index, diagram, witness, or construction input retained.
  - `(h : i ≤ j)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(k : ↑(Set.Iic i))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 365–367, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D077 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.stage`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D077-S `factorizationPresheaf φ).sections) (i : Set.Iio j) : FactorizationOn φ (Set.Iic i.val) :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 411–413, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D078 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.hasLiftingProperty_of_reedyLeft`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D078-S `hasLiftingProperty_of_reedyLeft [WellFoundedLT J] : HasLiftingProperty φ π`; D078-G `hasLiftingProperty_of_reedyLeft [WellFoundedLT J] : HasLiftingProperty φ π`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I K : CategoryTheory.MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 299–319, span 21 ≤ 50; all lines in this source have Python character length ≤ 100.

## D079 `CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D079-S `factorizationPresheaf {X Y : J ⥤ C} (φ : X ⟶ Y) : Jᵒᵖ ⥤ Type (max (max u v) w) where`; D079-G `factorizationPresheaf {X Y : J ⥤ C} (φ : X ⟶ Y) : Jᵒᵖ ⥤ Type (max (max u v) w) where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `(X ⟶ Y)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 374–399, span 26 ≤ 50; all lines in this source have Python character length ≤ 100.

## D080 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.glue_i_naturality`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D080-S `factorizationPresheaf φ).sections) {i₁ i₂ : Set.Iio j} (f : i₁ ⟶ i₂) :`; D080-G `factorizationPresheaf φ).sections) {i₁ i₂ : Set.Iio j} (f : i₁ ⟶ i₂) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(⋯.functor.op ⋙ WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `{i₁ i₂ : ↑(Set.Iio j)}` — explicit index, diagram, witness, or construction input retained.
  - `(f : i₁ ⟶ i₂)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 482–494, span 13 ≤ 50; all lines in this source have Python character length ≤ 100.

## D081 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.glue_p_naturality`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D081-S `factorizationPresheaf φ).sections) {i₁ i₂ : Set.Iio j} (f : i₁ ⟶ i₂) :`; D081-G `factorizationPresheaf φ).sections) {i₁ i₂ : Set.Iio j} (f : i₁ ⟶ i₂) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(⋯.functor.op ⋙ WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `{i₁ i₂ : ↑(Set.Iio j)}` — explicit index, diagram, witness, or construction input retained.
  - `(f : i₁ ⟶ i₂)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 496–509, span 14 ≤ 50; all lines in this source have Python character length ≤ 100.

## D082 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrictIicOfLT_glue_Z`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D082-S `restrictIicOfLT_glue_Z (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙`; D082-G `restrictIicOfLT_glue_Z (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(⋯.functor.op ⋙ WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `{i : J}` — explicit index, diagram, witness, or construction input retained.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 603–619, span 17 ≤ 50; all lines in this source have Python character length ≤ 100.

## D083 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.stage_Z_map_to_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D083-S `(⟨i₁.val, h₁₂⟩ : Set.Iic i₂.val) ⟶ ⟨i₂.val, le_rfl⟩) =`; D083-G `(⟨i₁.val, h₁₂⟩ : Set.Iic i₂.val) ⟶ ⟨i₂.val, le_rfl⟩) =`; D083-H1 `:= x.property (homOfLE h₂₃).op`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(⋯.functor.op ⋙ WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `{i₁ i₂ i₃ : ↑(Set.Iio j)}` — explicit index, diagram, witness, or construction input retained.
  - `(h₁₂ : i₁ ≤ i₂)` — explicit index, diagram, witness, or construction input retained.
  - `(h₂₃ : i₂ ≤ i₃)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 443–454, span 12 ≤ 50; all lines in this source have Python character length ≤ 100.

## D084 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.stage_i_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D084-S `factorizationPresheaf φ).sections) {i₁ i₂ : Set.Iio j} (h : i₁ ≤ i₂) :`; D084-G `factorizationPresheaf φ).sections) {i₁ i₂ : Set.Iio j} (h : i₁ ≤ i₂) :`; D084-H1 `:= x.property (homOfLE h).op`; D084-H2 `:= congr_i_app hx ⟨i₁.val, le_rfl⟩`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(⋯.functor.op ⋙ WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `{i₁ i₂ : ↑(Set.Iio j)}` — explicit index, diagram, witness, or construction input retained.
  - `(h : i₁ ≤ i₂)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 457–467, span 11 ≤ 50; all lines in this source have Python character length ≤ 100.

## D085 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.stage_p_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D085-S `factorizationPresheaf φ).sections) {i₁ i₂ : Set.Iio j} (h : i₁ ≤ i₂) :`; D085-G `factorizationPresheaf φ).sections) {i₁ i₂ : Set.Iio j} (h : i₁ ≤ i₂) :`; D085-H1 `:= x.property (homOfLE h).op`; D085-H2 `:= congr_p_app hx ⟨i₁.val, le_rfl⟩`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(⋯.functor.op ⋙ WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `{i₁ i₂ : ↑(Set.Iio j)}` — explicit index, diagram, witness, or construction input retained.
  - `(h : i₁ ≤ i₂)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 470–480, span 11 ≤ 50; all lines in this source have Python character length ≤ 100.

## D086 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.empty`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D086-S `empty [OrderBot J] : LiftOn φ π a b sq (Set.Iio (⊥ : J)) where`; D086-G `empty [OrderBot J] : LiftOn φ π a b sq (Set.Iio (⊥ : J)) where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `[inst_2 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 63–72, span 10 ≤ 50; all lines in this source have Python character length ≤ 100.

## D087 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.glue`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D087-S `liftPresheaf φ π a b sq).sections) : LiftOn φ π a b sq (Set.Iio j) where`; D087-G `liftPresheaf φ π a b sq).sections) : LiftOn φ π a b sq (Set.Iio j) where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 188–198, span 11 ≤ 50; all lines in this source have Python character length ≤ 100.

## D088 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.glueL`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D088-S `glueL {j : J} (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙`; D088-G `glueL {j : J} (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙`; D088-H1 `:= x.property (homOfLE (leOfHom f)).op`; D088-H2 `:= congr_app (congrArg LiftOn.l hx) ⟨i₁, le_rfl⟩`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 173–185, span 13 ≤ 50; all lines in this source have Python character length ≤ 100.

## D089 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.glue_l_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D089-S `glue_l_app {j : J} (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(⋯.functor.op ⋙ WellOrder.liftPresheaf φ π a b sq).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(i : ↑(Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 201–203, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D090 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.hasLiftingProperty_of_reedyLeft_nonempty`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D090-S `hasLiftingProperty_of_reedyLeft_nonempty [OrderBot J] [SuccOrder J]`; D090-G `hasLiftingProperty_of_reedyLeft_nonempty [OrderBot J] [SuccOrder J]`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I K : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 286–295, span 10 ≤ 50; all lines in this source have Python character length ≤ 100.

## D091 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.hasLiftingProperty_relativeLatchingMap`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D091-S `HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j) :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I K : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 251–253, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D092 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.inductionData`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D092-S `(liftPresheaf φ π a b sq).WellOrderInductionData where`; D092-G `(liftPresheaf φ π a b sq).WellOrderInductionData where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{I K : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 260–282, span 23 ≤ 50; all lines in this source have Python character length ≤ 100.

## D093 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.initial`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D093-S `initial [OrderBot J] : LiftOn φ π a b sq (Set.Iic (⊥ : J)) :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{I K : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 256–257, span 2 ≤ 50; all lines in this source have Python character length ≤ 100.

## D094 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.reindexSucc`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D094-S `reindexSucc [SuccOrder J] {j : J} (hj : ¬IsMax j)`; D094-G `reindexSucc [SuccOrder J] {j : J} (hj : ¬IsMax j)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `[inst_2 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 226–240, span 15 ≤ 50; all lines in this source have Python character length ≤ 100.

## D095 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.restrictIic`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D095-S `restrictIic (d : LiftOn φ π a b sq (Set.Iic j)) {i : J} (h : i ≤ j) :`; D095-G `restrictIic (d : LiftOn φ π a b sq (Set.Iic j)) {i : J} (h : i ≤ j) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 41–55, span 15 ≤ 50; all lines in this source have Python character length ≤ 100.

## D096 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.restrictIicOfLT`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D096-S `restrictIicOfLT (d : LiftOn φ π a b sq (Set.Iio j)) {i : J} (h : i < j) :`; D096-G `restrictIicOfLT (d : LiftOn φ π a b sq (Set.Iio j)) {i : J} (h : i < j) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 136–150, span 15 ≤ 50; all lines in this source have Python character length ≤ 100.

## D097 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.restrictIicOfLT_extend`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D097-S `restrictIicOfLT_extend {j : J} (d : LiftOn φ π a b sq (Set.Iio j))`; D097-G `restrictIicOfLT_extend {j : J} (d : LiftOn φ π a b sq (Set.Iio j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(d : WellOrder.LiftOn φ π a b sq (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))` — explicit proof hypothesis retained; no counterexample supplied.
  - `{i : J}` — explicit index, diagram, witness, or construction input retained.
  - `(h : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 158–170, span 13 ≤ 50; all lines in this source have Python character length ≤ 100.

## D098 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.restrictIicOfLT_glue`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D098-S `restrictIicOfLT_glue {j : J} (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙`; D098-G `restrictIicOfLT_glue {j : J} (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙`; D098-H1 `: k ≤ i := hk`; D098-H2 `:= x.property (homOfLE hki :`; D098-H3 `:= congr_app (congrArg LiftOn.l hx) ⟨k, le_rfl⟩`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(⋯.functor.op ⋙ WellOrder.liftPresheaf φ π a b sq).sections)` — explicit index, diagram, witness, or construction input retained.
  - `{i : J}` — explicit index, diagram, witness, or construction input retained.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 206–216, span 11 ≤ 50; all lines in this source have Python character length ≤ 100.

## D099 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.restrictIicOfLT_l_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D099-S `restrictIicOfLT_l_app (d : LiftOn φ π a b sq (Set.Iio j)) {i : J} (h : i < j)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(d : WellOrder.LiftOn φ π a b sq (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `{i : J}` — explicit index, diagram, witness, or construction input retained.
  - `(h : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(k : ↑(Set.Iic i))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 153–155, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D100 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.restrictIic_l_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D100-S `restrictIic_l_app (d : LiftOn φ π a b sq (Set.Iic j)) {i : J} (h : i ≤ j)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(d : WellOrder.LiftOn φ π a b sq (Set.Iic j))` — explicit index, diagram, witness, or construction input retained.
  - `{i : J}` — explicit index, diagram, witness, or construction input retained.
  - `(h : i ≤ j)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(k : ↑(Set.Iic i))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 58–60, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D101 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.sectionLift`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D101-S `sectionLift {K : Type w} [LinearOrder K] {S T X Y : K ⥤ C} {φ : S ⟶ T}`; D101-G `sectionLift {K : Type w} [LinearOrder K] {S T X Y : K ⥤ C} {φ : S ⟶ T}`; D101-H1 `:= x.property (homOfLE (leOfHom f)).op`; D101-H2 `:= congr_app (congrArg LiftOn.l hx) ⟨j₁, le_rfl⟩`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{K : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : LinearOrder K]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : K ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 101–113, span 13 ≤ 50; all lines in this source have Python character length ≤ 100.

## D102 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.sectionLift_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D102-S `sectionLift_app {K : Type w} [LinearOrder K] {S T X Y : K ⥤ C} {φ : S ⟶ T}`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{K : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : LinearOrder K]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : K ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `(x : ↑(WellOrder.liftPresheaf φ π a b sq).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(j : K)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 116–119, span 4 ≤ 50; all lines in this source have Python character length ≤ 100.

## D103 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.sectionLift_fac_left`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D103-S `sectionLift_fac_left {K : Type w} [LinearOrder K] {S T X Y : K ⥤ C} {φ : S ⟶ T}`; D103-G `sectionLift_fac_left {K : Type w} [LinearOrder K] {S T X Y : K ⥤ C} {φ : S ⟶ T}`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{K : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : LinearOrder K]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : K ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `(x : ↑(WellOrder.liftPresheaf φ π a b sq).sections)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 121–126, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D104 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.sectionLift_fac_right`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D104-S `sectionLift_fac_right {K : Type w} [LinearOrder K] {S T X Y : K ⥤ C} {φ : S ⟶ T}`; D104-G `sectionLift_fac_right {K : Type w} [LinearOrder K] {S T X Y : K ⥤ C} {φ : S ⟶ T}`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{K : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : LinearOrder K]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : K ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : S ⟶ T}` — explicit index, diagram, witness, or construction input retained.
  - `{π : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{a : S ⟶ X}` — explicit index, diagram, witness, or construction input retained.
  - `{b : T ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `(x : ↑(WellOrder.liftPresheaf φ π a b sq).sections)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 128–133, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D105 `CategoryTheory.MorphismProperty.WellOrder.liftPresheaf`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D105-S `liftPresheaf {S T X Y : J ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y) (a : S ⟶ X) (b : T ⟶ Y)`; D105-G `liftPresheaf {S T X Y : J ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y) (a : S ⟶ X) (b : T ⟶ Y)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `(φ : S ⟶ T)` — explicit index, diagram, witness, or construction input retained.
  - `(π : X ⟶ Y)` — explicit index, diagram, witness, or construction input retained.
  - `(a : S ⟶ X)` — explicit index, diagram, witness, or construction input retained.
  - `(b : T ⟶ Y)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 78–93, span 16 ≤ 50; all lines in this source have Python character length ≤ 100.

## D106 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D106-S `FactorizationOn {X Y : J ⥤ C} (φ : X ⟶ Y) (s : Set J) where`; D106-G `FactorizationOn {X Y : J ⥤ C} (φ : X ⟶ Y) (s : Set J) where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `(X ⟶ Y)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 49–57, span 9 ≤ 50; all lines in this source have Python character length ≤ 100.

## D107 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.corner`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D107-S `relativeLatchingObj (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ (topI d) ⟶`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 114–118, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D108 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.extend`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D108-S `extend (d : FactorizationOn φ (Set.Iio j))`; D108-G `extend (d : FactorizationOn φ (Set.Iio j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 309–350, span 42 ≤ 50; all lines in this source have Python character length ≤ 100.

## D109 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.extendI`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D109-S `extendI (d : FactorizationOn φ (Set.Iio j))`; D109-G `extendI (d : FactorizationOn φ (Set.Iio j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `(hf : I.MapFactorizationData J' d.corner)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 265–270, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D110 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.extendI_app_of_lt`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D110-S `extendI_app_of_lt (d : FactorizationOn φ (Set.Iio j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `(hf : I.MapFactorizationData J' d.corner)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(s : J)` — explicit index, diagram, witness, or construction input retained.
  - `(hs : s < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 279–283, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D111 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.extendI_app_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D111-S `extendI_app_top (d : FactorizationOn φ (Set.Iio j))`; D111-G `extendI_app_top (d : FactorizationOn φ (Set.Iio j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `(hf : I.MapFactorizationData J' d.corner)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 293–299, span 7 ≤ 50; all lines in this source have Python character length ≤ 100.

## D112 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.extendP`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D112-S `extendP (d : FactorizationOn φ (Set.Iio j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `(hf : I.MapFactorizationData J' d.corner)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 273–276, span 4 ≤ 50; all lines in this source have Python character length ≤ 100.

## D113 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.extendP_app_of_lt`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D113-S `extendP_app_of_lt (d : FactorizationOn φ (Set.Iio j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `(hf : I.MapFactorizationData J' d.corner)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(s : J)` — explicit index, diagram, witness, or construction input retained.
  - `(hs : s < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 286–290, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D114 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.extendP_app_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D114-S `extendP_app_top (d : FactorizationOn φ (Set.Iio j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `(hf : I.MapFactorizationData J' d.corner)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 302–306, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D115 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.fac_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D115-S `fac_app (d : FactorizationOn φ s) (a : s) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{s : Set J}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ s)` — explicit index, diagram, witness, or construction input retained.
  - `(a : ↑s)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 64–66, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D116 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.newCocone`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D116-S `newCocone (d : FactorizationOn φ (Set.Iio j))`; D116-G `newCocone (d : FactorizationOn φ (Set.Iio j))`; D116-H1 `:= colimit.w_assoc (latchingDiagram (⊤ : MorphismProperty (Set.Iic j))`; D116-H2 `:= congrArg (fun q ↦ (ofCoconeObjIso (targetCocone d)`; D116-H3 `: (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 140–170, span 31 ≤ 50; all lines in this source have Python character length ≤ 100.

## D117 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.newCocone_ι_app_heq`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D117-S `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj s) ≫`; D117-G `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj s) ≫`; D117-H1 `: topIio s.val.val s.property = s`; D117-H2 `:= colimit.eqToHom_comp_ι_assoc`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `(hf : I.MapFactorizationData J' d.corner)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(s : ↑(Set.Iio ⟨j, ⋯⟩))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 173–196, span 24 ≤ 50; all lines in this source have Python character length ≤ 100.

## D118 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.targetCocone`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D118-S `targetCocone (d : FactorizationOn φ (Set.Iio j)) : Cocone d.Z where`; D118-G `targetCocone (d : FactorizationOn φ (Set.Iio j)) : Cocone d.Z where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 71–81, span 11 ≤ 50; all lines in this source have Python character length ≤ 100.

## D119 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.topI`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D119-S `iicDiagram X j ⟶ ofCocone (targetCocone d) :=`; D119-G `iicDiagram X j ⟶ ofCocone (targetCocone d) :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 84–92, span 9 ≤ 50; all lines in this source have Python character length ≤ 100.

## D120 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.topI_app_of_lt`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D120-S `topI_app_of_lt (d : FactorizationOn φ (Set.Iio j)) (s : J) (hs : s < j) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `(s : J)` — explicit index, diagram, witness, or construction input retained.
  - `(hs : s < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 96–99, span 4 ≤ 50; all lines in this source have Python character length ≤ 100.

## D121 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.topI_app_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D121-S `topI_app_top (d : FactorizationOn φ (Set.Iio j)) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(d : CategoryTheory.MorphismProperty.WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 103–106, span 4 ≤ 50; all lines in this source have Python character length ≤ 100.

## D122 `CategoryTheory.MorphismProperty.WellOrder.subsetDiagram`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D122-S `subsetDiagram (X : J ⥤ C) (s : Set J) : s ⥤ C :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 34–35, span 2 ≤ 50; all lines in this source have Python character length ≤ 100.

## D123 `CategoryTheory.MorphismProperty.WellOrder.subsetMap`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D123-S `subsetDiagram X s ⟶ subsetDiagram Y s :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `(X ⟶ Y)` — explicit index, diagram, witness, or construction input retained.
  - `(s : Set J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 43–45, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D124 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.compatible_i`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D124-S `(iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i)`; D124-G `(iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i)`; D124-H1 `(ofCoconeObjIso (targetCocone d) s hs).inv :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(d : WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `(hf : I.MapFactorizationData J' d.corner)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 199–219, span 21 ≤ 50; all lines in this source have Python character length ≤ 100.

## D125 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.compatible_p`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D125-S `compatible_p (d : FactorizationOn φ (Set.Iio j))`; D125-G `compatible_p (d : FactorizationOn φ (Set.Iio j))`; D125-H1 `:= congrArg (fun q ↦ (ofCoconeObjIso (targetCocone d) s hs).inv ≫`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(d : WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `(hf : I.MapFactorizationData J' d.corner)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 243–261, span 19 ≤ 50; all lines in this source have Python character length ≤ 100.

## D126 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.inr_corner_comp`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D126-S `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj`; D126-G `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(d : WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `(s : J)` — explicit index, diagram, witness, or construction input retained.
  - `(hs : s < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 222–240, span 19 ≤ 50; all lines in this source have Python character length ≤ 100.

## D127 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.pushout_inl_corner`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D127-S `pushout_inl_corner (d : FactorizationOn φ (Set.Iio j)) :`; D127-G `pushout_inl_corner (d : FactorizationOn φ (Set.Iio j)) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(d : WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 121–126, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D128 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.pushout_inr_corner`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D128-S `corner d = MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))`; D128-G `corner d = MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(d : WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 129–135, span 7 ≤ 50; all lines in this source have Python character length ≤ 100.

## D129 `CategoryTheory.MorphismProperty.WellOrder.subsetDiagram_map`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D129-S `subsetDiagram_map (X : J ⥤ C) (s : Set J) {a b : s} (f : a ⟶ b) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : J ⥤ C)` — explicit index, diagram, witness, or construction input retained.
  - `(s : Set J)` — explicit index, diagram, witness, or construction input retained.
  - `{a b : ↑s}` — explicit index, diagram, witness, or construction input retained.
  - `(f : a ⟶ b)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 37–40, span 4 ≤ 50; all lines in this source have Python character length ≤ 100.

## D130 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.closedSection`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D130-S `closedSection [SuccOrder J] {j : J} (hj : ¬IsMax j)`; D130-G `closedSection [SuccOrder J] {j : J} (hj : ¬IsMax j)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 108–114, span 7 ≤ 50; all lines in this source have Python character length ≤ 100.

## D131 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.empty`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D131-S `empty [OrderBot J] : FactorizationOn φ (Set.Iio (⊥ : J)) where`; D131-G `empty [OrderBot J] : FactorizationOn φ (Set.Iio (⊥ : J)) where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 94–105, span 12 ≤ 50; all lines in this source have Python character length ≤ 100.

## D132 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.inductionData`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D132-S `[HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J'] :`; D132-G `[HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J'] :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `[I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 126–147, span 22 ≤ 50; all lines in this source have Python character length ≤ 100.

## D133 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.initial`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D133-S `[HasFactorization I J'] : FactorizationOn φ (Set.Iic (⊥ : J)) :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `[I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 119–121, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D134 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.transfiniteSection`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D134-S `[HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J'] :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `[OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `[CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `[I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 152–156, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D135 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrictIic_extend`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D135-S `restrictIic_extend (d : FactorizationOn φ (Set.Iio j))`; D135-G `restrictIic_extend (d : FactorizationOn φ (Set.Iio j))`; D135-H1 `:= restrictIic_extend_Z d hf hi`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(d : WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(hf : I.MapFactorizationData J' d.corner)` — explicit proof hypothesis retained; no counterexample supplied.
  - `{i : J}` — explicit index, diagram, witness, or construction input retained.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 67–91, span 25 ≤ 50; all lines in this source have Python character length ≤ 100.

## D136 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrictIic_extend_Z`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D136-S `restrictIic_extend_Z (d : FactorizationOn φ (Set.Iio j))`; D136-G `restrictIic_extend_Z (d : FactorizationOn φ (Set.Iio j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{j : J}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(d : WellOrder.FactorizationOn φ (Set.Iio j))` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(hf : I.MapFactorizationData J' d.corner)` — explicit proof hypothesis retained; no counterexample supplied.
  - `{i : J}` — explicit index, diagram, witness, or construction input retained.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 35–65, span 31 ≤ 50; all lines in this source have Python character length ≤ 100.

## D137 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.hasFactorization_reedyLeft_nonempty`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D137-S `HasFactorization (reedyLeft (⊤ : MorphismProperty J) I) (J'.functorCategory J) where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `[I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
  - `[OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `[I.RespectsIso]` — instance hypothesis retained; no weaker instance checked.
  - `[J'.RespectsIso]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 625–627, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D138 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.ExtendsPrefix`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D138-S `x.val (Opposite.op j) = (prefixFactorization x j).extend hf`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 57–60, span 4 ≤ 50; all lines in this source have Python character length ≤ 100.

## D139 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.iicTopLatchingObjIso_hom_latchingMap`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D139-S `(iicTopLatchingObjIso X j).hom ≫ MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j =`; D139-G `(iicTopLatchingObjIso X j).hom ≫ MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j =`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : J ⥤ C)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 321–334, span 14 ≤ 50; all lines in this source have Python character length ≤ 100.

## D140 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.iicTopLatchingObjIso_hom_latchingObjMap_totalI`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D140-S `(iicTopLatchingObjIso X j).hom ≫ latchingObjMap (⊤ : MorphismProperty J) j (totalI x) =`; D140-G `(iicTopLatchingObjIso X j).hom ≫ latchingObjMap (⊤ : MorphismProperty J) j (totalI x) =`; D140-H1 `:= totalI_app_iicTop x j u`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 372–405, span 34 ≤ 50; all lines in this source have Python character length ≤ 100.

## D141 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.inl_totalCorner`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D141-S `pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)`; D141-G `pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
  - `(hf : I.MapFactorizationData J' (WellOrder.FactorizationOn.prefixFactorization x j).corner)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(hx : ↑x (Opposite.op j) = (WellOrder.FactorizationOn.prefixFactorization x j).extend hf)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 475–488, span 14 ≤ 50; all lines in this source have Python character length ≤ 100.

## D142 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.inl_totalRelativeObjIso_hom`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D142-S `pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))`; D142-G `pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 433–441, span 9 ≤ 50; all lines in this source have Python character length ≤ 100.

## D143 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.inr_totalCorner`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D143-S `MorphismProperty.latchingMap (⊤ : MorphismProperty J) (totalZ x) j`; D143-G `MorphismProperty.latchingMap (⊤ : MorphismProperty J) (totalZ x) j`; D143-H1 `:= latchingIndexIioEquivalence_functor_obj_inverse_obj`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
  - `(hf : I.MapFactorizationData J' (WellOrder.FactorizationOn.prefixFactorization x j).corner)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(hx : ↑x (Opposite.op j) = (WellOrder.FactorizationOn.prefixFactorization x j).extend hf)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 511–556, span 46 ≤ 50; all lines in this source have Python character length ≤ 100.

## D144 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.inr_totalRelativeObjIso_hom`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D144-S `pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))`; D144-G `pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 444–453, span 10 ≤ 50; all lines in this source have Python character length ≤ 100.

## D145 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.inv_ι_totalTargetLatchingObjIso_hom_latchingMap`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D145-S `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj s))) ≫`; D145-G `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj s))) ≫`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
  - `(s : ↑(Set.Iio ⟨j, ⋯⟩))` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 492–507, span 16 ≤ 50; all lines in this source have Python character length ≤ 100.

## D146 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.prefixFactorization`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D146-S `FactorizationOn φ (Set.Iio j) :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 46–48, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D147 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.prefixFactorization_bot`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D147-S `prefixFactorization x (⊥ : J) = empty`; D147-G `prefixFactorization x (⊥ : J) = empty`; D147-H1 `: (prefixFactorization x (⊥ : J)).Z = (empty (φ := φ)).Z`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 67–82, span 16 ≤ 50; all lines in this source have Python character length ≤ 100.

## D148 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.prefixFactorization_restrictIicOfLT`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D148-S `prefixFactorization_restrictIicOfLT (x : (factorizationPresheaf φ).sections) {i j : J}`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `{i j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 53–55, span 3 ≤ 50; all lines in this source have Python character length ≤ 100.

## D149 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.prefixSection`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D149-S `((Set.Iio j).subtypeVal_monotone.functor.op ⋙ factorizationPresheaf φ).sections where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 38–41, span 4 ≤ 50; all lines in this source have Python character length ≤ 100.

## D150 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.recursiveFactorization`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D150-S `MapFactorizationData (reedyLeft (⊤ : MorphismProperty J) I) (J'.functorCategory J) φ where`; D150-G `MapFactorizationData (reedyLeft (⊤ : MorphismProperty J) I) (J'.functorCategory J) φ where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `[I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
  - `[OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `[I.RespectsIso]` — instance hypothesis retained; no weaker instance checked.
  - `[J'.RespectsIso]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 615–622, span 8 ≤ 50; all lines in this source have Python character length ≤ 100.

## D151 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalCompareObj`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D151-S `(x.val (Opposite.op i)).Z.obj ⟨i, le_rfl⟩ = (x.val (Opposite.op j)).Z.obj ⟨i, h⟩`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `{i j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(h : i ≤ j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 163–166, span 4 ≤ 50; all lines in this source have Python character length ≤ 100.

## D152 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalCorner`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D152-S `relativeLatchingObj (⊤ : MorphismProperty J) j (totalI x) ⟶ (totalZ x).obj j :=`; D152-G `relativeLatchingObj (⊤ : MorphismProperty J) j (totalI x) ⟶ (totalZ x).obj j :=`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
  - `(hf : I.MapFactorizationData J' (WellOrder.FactorizationOn.prefixFactorization x j).corner)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 465–471, span 7 ≤ 50; all lines in this source have Python character length ≤ 100.

## D153 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalCorner_eq_relativeLatchingMap`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D153-S `totalCorner x j hf hx = MorphismProperty.relativeLatchingMap (⊤ : MorphismProperty J) j`; D153-G `totalCorner x j hf hx = MorphismProperty.relativeLatchingMap (⊤ : MorphismProperty J) j`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
  - `(hf : I.MapFactorizationData J' (WellOrder.FactorizationOn.prefixFactorization x j).corner)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(hx : ↑x (Opposite.op j) = (WellOrder.FactorizationOn.prefixFactorization x j).extend hf)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 560–567, span 8 ≤ 50; all lines in this source have Python character length ≤ 100.

## D154 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalI`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D154-S `totalI (x : (factorizationPresheaf φ).sections) : X ⟶ totalZ x where`; D154-G `totalI (x : (factorizationPresheaf φ).sections) : X ⟶ totalZ x where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 232–246, span 15 ≤ 50; all lines in this source have Python character length ≤ 100.

## D155 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalI_app_iicTop`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D155-S `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u).val.val`; D155-G `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u).val.val`; D155-H1 `: (topI d).app u.obj.left = d.i.app ⟨(e.inverse.obj u).val.val,`; D155-H2 `d.i.app ⟨(e.inverse.obj u).val.val, (e.inverse.obj u).property⟩ :=`; D155-H3 `: (totalI x).app ((iicTopLatchingEquivalence j).functor.obj u).obj.left =`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
  - `(u : (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 339–368, span 30 ≤ 50; all lines in this source have Python character length ≤ 100.

## D156 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalI_comp_totalP`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D156-S `totalI_comp_totalP (x : (factorizationPresheaf φ).sections) :`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 270–274, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D157 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalI_reedyLeft`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D157-S `totalI_reedyLeft [I.RespectsIso] : reedyLeft (⊤ : MorphismProperty J) I`; D157-G `totalI_reedyLeft [I.RespectsIso] : reedyLeft (⊤ : MorphismProperty J) I`; D157-H1 `(Arrow.mk (totalI (transfiniteSection (φ := φ) (I := I) (J' := J'))))).hom) =`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_4 : I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_6 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_7 : WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `[I.RespectsIso]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 574–593, span 20 ≤ 50; all lines in this source have Python character length ≤ 100.

## D158 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalP`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D158-S `totalP (x : (factorizationPresheaf φ).sections) : totalZ x ⟶ Y where`; D158-G `totalP (x : (factorizationPresheaf φ).sections) : totalZ x ⟶ Y where`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 251–265, span 15 ≤ 50; all lines in this source have Python character length ≤ 100.

## D159 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalP_mem`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D159-S `((totalP (transfiniteSection (φ := φ) (I := I) (J' := J'))).app j)`; D159-G `((totalP (transfiniteSection (φ := φ) (I := I) (J' := J'))).app j)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_4 : I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_6 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_7 : WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `[J'.RespectsIso]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 596–612, span 17 ≤ 50; all lines in this source have Python character length ≤ 100.

## D160 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalRelativeObjIso`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D160-S `relativeLatchingObj (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 426–430, span 5 ≤ 50; all lines in this source have Python character length ≤ 100.

## D161 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalStageIsPushout`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D161-S `(iicTopLatchingObjIso_hom_latchingObjMap_totalI x j) (by simp) (by simp)`; D161-G `(iicTopLatchingObjIso_hom_latchingObjMap_totalI x j) (by simp) (by simp)`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 409–423, span 15 ≤ 50; all lines in this source have Python character length ≤ 100.

## D162 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalStageIso`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D162-S `(ofCocone (newCocone (prefixFactorization x j) hf)).obj ⟨j, le_rfl⟩ ≅`; D162-G `(ofCocone (newCocone (prefixFactorization x j) hf)).obj ⟨j, le_rfl⟩ ≅`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
  - `(hf : I.MapFactorizationData J' (WellOrder.FactorizationOn.prefixFactorization x j).corner)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 457–462, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D163 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalTargetLatchingDiagramIso`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D163-S `totalZ x ≅ latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙`; D163-G `totalZ x ≅ latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 278–290, span 13 ≤ 50; all lines in this source have Python character length ≤ 100.

## D164 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalTargetLatchingObjIso`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D164-S `(ofCocone (targetCocone (prefixFactorization x j))) ⟨j, le_rfl⟩ ≅`; D164-G `(ofCocone (targetCocone (prefixFactorization x j))) ⟨j, le_rfl⟩ ≅`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 294–300, span 7 ≤ 50; all lines in this source have Python character length ≤ 100.

## D165 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalZ`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D165-S `totalZ (x : (factorizationPresheaf φ).sections) : J ⥤ C where`; D165-G `totalZ (x : (factorizationPresheaf φ).sections) : J ⥤ C where`; D165-H1 `:= (x.val (Opposite.op k)).Z.map_comp`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 213–227, span 15 ≤ 50; all lines in this source have Python character length ≤ 100.

## D166 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.total_stage_Z_map_to_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D166-S `(x.val (Opposite.op j)).Z.map (homOfLE hij : (⟨i, hij⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩) =`; D166-G `(x.val (Opposite.op j)).Z.map (homOfLE hij : (⟨i, hij⟩ : Set.Iic j) ⟶ ⟨j, le_rfl⟩) =`; D166-H1 `:= x.property (homOfLE hjk).op`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `{i j k : J}` — explicit index, diagram, witness, or construction input retained.
  - `(hij : i ≤ j)` — explicit index, diagram, witness, or construction input retained.
  - `(hjk : j ≤ k)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 171–180, span 10 ≤ 50; all lines in this source have Python character length ≤ 100.

## D167 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.total_stage_i_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D167-S `(x.val (Opposite.op j)).i.app ⟨i, h⟩ ≫ eqToHom (totalCompareObj x h).symm`; D167-G `(x.val (Opposite.op j)).i.app ⟨i, h⟩ ≫ eqToHom (totalCompareObj x h).symm`; D167-H1 `:= x.property (homOfLE h).op`; D167-H2 `:= congr_i_app hx ⟨i, le_rfl⟩`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `{i j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(h : i ≤ j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 185–194, span 10 ≤ 50; all lines in this source have Python character length ≤ 100.

## D168 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.total_stage_p_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D168-S `eqToHom (totalCompareObj x h) ≫ (x.val (Opposite.op j)).p.app ⟨i, h⟩`; D168-G `eqToHom (totalCompareObj x h) ≫ (x.val (Opposite.op j)).p.app ⟨i, h⟩`; D168-H1 `:= x.property (homOfLE h).op`; D168-H2 `:= congr_p_app hx ⟨i, le_rfl⟩`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `{i j : J}` — explicit index, diagram, witness, or construction input retained.
  - `(h : i ≤ j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 199–208, span 10 ≤ 50; all lines in this source have Python character length ≤ 100.

## D169 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.transfiniteSection_eq_prefixFactorization_extend`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D169-S `ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j`; D169-G `ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_4 : I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_6 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_7 : WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 151–156, span 6 ≤ 50; all lines in this source have Python character length ≤ 100.

## D170 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.transfiniteSection_eq_prefixFactorization_extend_isMin`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D170-S `ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j`; D170-G `ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j`; D170-H1 `:= (inductionData (φ := φ) (I := I) (J' := J')).sectionsMk_val_op_bot`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_4 : I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_6 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_7 : WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 84–95, span 12 ≤ 50; all lines in this source have Python character length ≤ 100.

## D171 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.transfiniteSection_eq_prefixFactorization_extend_isSuccLimit`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D171-S `ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j`; D171-G `ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j`; D171-H1 `: x' = prefixSection x j`; D171-H2 `:= e.map_limit j hj (le_refl j)`; D171-H3 `: prefixFactorization x j = glue x' := (congrArg glue hx).symm`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_4 : I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_6 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_7 : WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 121–147, span 27 ≤ 50; all lines in this source have Python character length ≤ 100.

## D172 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.transfiniteSection_eq_prefixFactorization_extend_succ`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D172-S `transfiniteSection_eq_prefixFactorization_extend_succ`; D172-G `transfiniteSection_eq_prefixFactorization_extend_succ`; D172-H1 `: x' = prefixSection x (Order.succ j)`; D172-H2 `:= e.map_succ j (Order.lt_succ_of_not_isMax hj)`; D172-H3 `: prefixFactorization x (Order.succ j) = glue x' := (congrArg glue hx).symm`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `{I J' : MorphismProperty C}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_4 : I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_6 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_7 : WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 97–119, span 23 ≤ 50; all lines in this source have Python character length ≤ 100.

## D173 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.ι_totalTargetLatchingObjIso_hom`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D173-S `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u).property).hom ≫`; D173-G `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u).property).hom ≫`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit index, diagram, witness, or construction input retained.
  - `{φ : X ⟶ Y}` — explicit index, diagram, witness, or construction input retained.
  - `(x : ↑(WellOrder.factorizationPresheaf φ).sections)` — explicit index, diagram, witness, or construction input retained.
  - `(j : J)` — explicit index, diagram, witness, or construction input retained.
  - `(u : (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory)` — explicit index, diagram, witness, or construction input retained.
- Q4: checked — the complete elaborated binder list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 304–317, span 14 ≤ 50; all lines in this source have Python character length ≤ 100.

## D174 `CategoryTheory.MorphismProperty.hasFactorization_reedyLeft`

Module: `AlgebraicTopology/Reedy/WellOrder/WeakFactorizationSystem`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D174-S `HasFactorization (reedyLeft (⊤ : MorphismProperty J) L) (R.functorCategory J)`; D174-G `HasFactorization (reedyLeft (⊤ : MorphismProperty J) L) (R.functorCategory J)`; D174-H1 `: IsEmpty J := hJ`; D174-H2 `: Nonempty J := hJ`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(L R : CategoryTheory.MorphismProperty C)` — explicit index, diagram, witness, or construction input retained.
  - `[L.HasFactorization R]` — instance hypothesis retained; no weaker instance checked.
  - `[L.RespectsIso]` — instance hypothesis retained; no weaker instance checked.
  - `[R.RespectsIso]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 54–71, span 18 ≤ 50; all lines in this source have Python character length ≤ 100.

## D175 `CategoryTheory.MorphismProperty.isWeakFactorizationSystem_reedyLeft`

Module: `AlgebraicTopology/Reedy/WellOrder/WeakFactorizationSystem`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full Mathlib: D175-S `IsWeakFactorizationSystem (reedyLeft (⊤ : MorphismProperty J) L) (R.functorCategory J)`; D175-G `IsWeakFactorizationSystem (reedyLeft (⊤ : MorphismProperty J) L) (R.functorCategory J)`; D175-H1 `: L.IsStableUnderRetracts`; D175-H2 `: R.IsStableUnderRetracts`. No direct replacement was located; the relevant existing lower-level API is reused.
- Q2: checked — the same literal searches covered full Tau Ceti. Hits are the declaration itself, its consumers, or the reviewed shared proof shapes; no duplicate declaration or overlapping open-PR implementation was found.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit index, diagram, witness, or construction input retained.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit index, diagram, witness, or construction input retained.
  - `[inst_2 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(L R : CategoryTheory.MorphismProperty C)` — explicit index, diagram, witness, or construction input retained.
  - `[L.IsWeakFactorizationSystem R]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated binder list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 76–87, span 12 ≤ 50; all lines in this source have Python character length ≤ 100.
