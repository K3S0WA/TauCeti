# Fresh declaration-specific quality pass

- Final head: `d809336bac9afbdbd87106fc86d6a53694952354`; exact base: `454fb9bf9e66b47ee768e8cc4761c5f3cf6741db`.
- Exact source declarations: **154** (85 public, 69 private). The public count includes three unchanged declarations in `CategoryTheory/NatTrans.lean`; the PR adds 82 public and 69 private source declarations.
- Environment declarations checked by scoped lint and native axiom audit: **394** (including generated declarations).
- Public signatures: `signatures-public-final.log`; private signatures: `signatures/*-Private.log`. Every signature replay used `-DwarningAsError=true`.
- Reuse evidence: `reuse-initial.log`; `reuse-final.log` (302 literal statement/goal/have searches plus six dual-family searches); `reuse-complete.log` (436 complete multiline statement, goal, nested/inferred-have and proof-term searches).
- Exact-base evidence: `reuse-base-final.log` (154 complete declaration-statement searches plus two defining-body searches). Open-PR evidence: `open-pr-final-search.json`, `open-pr-diff-final.log` (the same 154 statements plus two defining bodies over 50 covered PR diffs). Full enumeration found 2,904 open PRs; 2,854 are uncovered after an HTTP 429 stop, so coverage is not exhaustive.
- Source spans: `declaration-spans-final.log`; maximum span **49** lines. All nine changed sources and all 15 remaining external Lean files pass the official long-line checker and an independent Python character count at 100.

Quality pass:
- Q1 changed — every declaration was checked against full current Mathlib by name-independent statement fragments. Complete goals and every extracted nested/inferred `have` and proof term in each proof over five lines were also searched as complete multiline expressions. The 7 complete-expression Mathlib hits are only the generic result `: Prop`, `(rfl)`, local hypothesis identifiers, or `Category.comp_id _`; the two defining predicates have separate body searches with no Mathlib hit. No direct replacement was found.
- Q2 declined — every declaration has a complete-statement search against full current Tau Ceti and exact-base Tau Ceti. Base hits are D001/D003/D004 (unchanged declarations) and generic `: Prop` at D014/D015, whose defining bodies have no base hit. Open-PR diff searches use those same complete statements over 50 of 2,904 enumerated PRs: only D014/D015 have non-self statement hits, all generic `: Prop`, and their defining bodies have no non-self hit. HTTP 429 stopped downloads with no `Retry-After`; 2,854 PRs remain uncovered, so the exhaustive open-PR check is declined.
- Q3 declined — every exact elaborated binder is listed below; no hypothesis-weakening counterexample is claimed except for the final factorization premise. On `Type 0`, `J = Fin 2`, `L = R = ∅`, identity on `PUnit` has no factorization, while the other structural hypotheses hold. All other retained hypotheses and instances are explicitly under `declined`.
- Q4 checked — all section variables, including instance binders and the deliberate `include hφ hlift hπ`, were compared with the 154 exact elaborated signatures; 1,628 top-level argument groups, including 517 instance binders, are enumerated below. No hidden premise was added.
- Q5 checked — every declaration span is at most 49 lines and every line in all 24 checked Lean files is at most 100 characters.

Each Q3 entry starts `declined` because it supplies no new counterexample. Data/parameters are distinguished from instance and explicit proof hypotheses; all are still enumerated. Full query text and actual paths for every hit are in the cited logs.

## D001 `CategoryTheory.NatTrans.app_eq_of_iso`

Module: `CategoryTheory/NatTrans`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D001-S `{X Y : C} (e : X ≅ Y) (h : τ.app X = τ'.app X) : τ.app Y = τ'.app Y`. Complete multiline searches (1): D001-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (τ τ' : F ⟶ G) {X Y : C} (e : X ≅ Y) (h : τ.app X = τ'.app X) : τ.app Y = τ'.app Y` (SHA-256 `ac68e04f21b19b59e5dad5392db9e5a773cf0c5546a03b7d60cb3f3b308d6313`). Exact base: the unchanged declaration itself. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{C : Type u_2}` — explicit argument retained; no counterexample supplied.
  - `{D : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst : CategoryTheory.Category.{u_1, u_2} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : CategoryTheory.Category.{u_3, u_4} D]` — instance hypothesis retained; no weaker instance checked.
  - `{F G : CategoryTheory.Functor C D}` — explicit argument retained; no counterexample supplied.
  - `(τ τ' : F ⟶ G)` — explicit argument retained; no counterexample supplied.
  - `{X Y : C}` — explicit argument retained; no counterexample supplied.
  - `(e : X ≅ Y)` — explicit argument retained; no counterexample supplied.
  - `τ.app X = τ'.app X` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 39–41, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D002 `CategoryTheory.NatTrans.heq_of_heq_app`

Module: `CategoryTheory/NatTrans`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D002-S `heq_of_heq_app {C D : Type*} [Category* C] [Category* D] {F G H K : D ⥤ C}`; D002-G `heq_of_heq_app {C D : Type*} [Category* C] [Category* D] {F G H K : D ⥤ C}`. Complete multiline searches (3): D002-S, D002-G, D002-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{C D : Type*} [Category* C] [Category* D] {F G H K : D ⥤ C} (hF : F = G) (hH : H = K) (α : F ⟶ H) (β : G ⟶ K) (happ : ∀ a, α.app a ≍ β.app a) : α ≍ β` (SHA-256 `f354f6f00c2ae6dcd80e57d64669f6cdb857cd6e3e14891f6aa38b0dd85309cd`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{C : Type u_2}` — explicit argument retained; no counterexample supplied.
  - `{D : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst : CategoryTheory.Category.{u_1, u_2} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : CategoryTheory.Category.{u_3, u_4} D]` — instance hypothesis retained; no weaker instance checked.
  - `{F G H K : CategoryTheory.Functor D C}` — explicit argument retained; no counterexample supplied.
  - `F = G` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `H = K` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `∀ (α : F ⟶ H) (β : G ⟶ K), (∀ (a : D), α.app a ≍ β.app a)` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 28–36, span 9 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D003 `TauCeti.extendOfObjectPresentations`

Module: `CategoryTheory/NatTrans`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D003-S `extendOfObjectPresentations {P Q : C ⥤ A} (u : ∀ i, D i ⥤ C)`; D003-G `extendOfObjectPresentations {P Q : C ⥤ A} (u : ∀ i, D i ⥤ C)`; D003-H1 `: P.map (iso X).hom ≫ P.map (iso X).inv = 𝟙 _`; D003-H2 `: Q.map (iso Y).hom ≫ Q.map (iso Y).inv = 𝟙 _`; D003-H3 `:= mixed (U X) (U Y) ((iso X).hom ≫ f ≫ (iso Y).inv)`; D003-H4 `: (σ (stage Y)).app (U Y) ≫ 𝟙 (Q.obj ((u (stage Y)).obj (U Y))) =`; D003-H5 `:= Category.id_comp ((σ (stage X)).app (U X) ≫`. Complete multiline searches (13): D003-S, D003-G, D003-P, D003-H1-statement, D003-H1-proof-term, D003-H2-statement, D003-H2-proof-term, D003-H3-statement-inferred, D003-H3-proof-term, D003-H4-statement, D003-H4-proof-term, D003-H5-statement-inferred, D003-H5-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{P Q : C ⥤ A} (u : ∀ i, D i ⥤ C) (σ : ∀ i, u i ⋙ P ⟶ u i ⋙ Q) (hObj : ∀ X : C, ∃ i, ∃ V : D i, Nonempty ((u i).obj V ≅ X)) (mixed : ∀ ⦃i j : I⦄ (V : D i) (W : D j) (f : (u i).obj V ⟶ (u j).obj W), P.map f ≫ (σ j).app W = (σ i).app V ≫ Q.map f) : {μ : P ⟶ Q // ∀ (i : I) (V : D i), μ.app ((u i).obj V) = (σ i).app V}` (SHA-256 `2cb5ad4fb961ffed849fbc678b82ffaae1ff6a08befef52f1d7d678a13c688ac`). Exact base: the unchanged declaration itself. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{I : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `{A : Type u_5}` — explicit argument retained; no counterexample supplied.
  - `[inst : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : CategoryTheory.Category.{u_4, u_5} A]` — instance hypothesis retained; no weaker instance checked.
  - `{D : I → Type u_6}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : (i : I) → CategoryTheory.Category.{u_7, u_6} (D i)]` — instance hypothesis retained; no weaker instance checked.
  - `{P Q : CategoryTheory.Functor C A}` — explicit argument retained; no counterexample supplied.
  - `(u : (i : I) → CategoryTheory.Functor (D i) C)` — explicit argument retained; no counterexample supplied.
  - `(σ : (i : I) → (u i).comp P ⟶ (u i).comp Q)` — explicit argument retained; no counterexample supplied.
  - `(∀ (X : C), ∃ i V, Nonempty ((u i).obj V ≅ X))` — explicit argument retained; no counterexample supplied.
  - `(∀ ⦃i j : I⦄ (V : D i) (W : D j) (f : (u i).obj V ⟶ (u j).obj W), CategoryTheory.CategoryStruct.comp (P.map f) ((σ j).app W) = CategoryTheory.CategoryStruct.comp ((σ i).app V) (Q.map f))` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 94–128, span 35 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D004 `TauCeti.stageNaturalOfCommonPresentations`

Module: `CategoryTheory/NatTrans`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D004-S `∃ (k : I) (a : i ⟶ k) (b : j ⟶ k) (g : (T a).obj V ⟶ (T b).obj W),`; D004-G `∃ (k : I) (a : i ⟶ k) (b : j ⟶ k) (g : (T a).obj V ⟶ (T b).obj W),`; D004-H1 `: f = (e a).inv.app V ≫ (u k).map g ≫ (e b).hom.app W`; D004-H2 `:= (σ k).naturality g`; D004-H3 `: P.map ((e b).hom.app W) ≫ P.map ((e b).inv.app W) = 𝟙 _`; D004-H4 `: Q.map ((e a).hom.app V) ≫ Q.map ((e a).inv.app V) = 𝟙 _`. Complete multiline searches (11): D004-S, D004-G, D004-P, D004-H1-statement, D004-H1-proof-term, D004-H2-statement-inferred, D004-H2-proof-term, D004-H3-statement, D004-H3-proof-term, D004-H4-statement, D004-H4-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{P Q : C ⥤ A} (σ : ∀ i, u i ⋙ P ⟶ u i ⋙ Q) (compat : ∀ ⦃i j : I⦄ (a : i ⟶ j) (V : D i), (σ i).app V = P.map ((e a).inv.app V) ≫ (σ j).app ((T a).obj V) ≫ Q.map ((e a).hom.app V)) (hMor : ∀ ⦃i j : I⦄ (V : D i) (W : D j) (f : (u i).obj V ⟶ (u j).obj W), ∃ (k : I) (a : i ⟶ k) (b : j ⟶ k) (g : (T a).obj V ⟶ (T b).obj W), (u k).map g ≫ (e b).hom.app W = (e a).hom.app V ≫ f) {i j : I} (V : D i) (W : D j) (f : (u i).obj V ⟶ (u j).obj W) : P.map f ≫ (σ j).app W = (σ i).app V ≫ Q.map f` (SHA-256 `c24df67ecf58c677f733a03b4ec306ce355c3577c3f4fb7bd1ee72284535c29e`). Exact base: the unchanged declaration itself. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{I : Type u_2}` — explicit argument retained; no counterexample supplied.
  - `{C : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `{A : Type u_6}` — explicit argument retained; no counterexample supplied.
  - `[inst : CategoryTheory.Category.{u_3, u_4} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : CategoryTheory.Category.{u_5, u_6} A]` — instance hypothesis retained; no weaker instance checked.
  - `{D : I → Type u_7}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : (i : I) → CategoryTheory.Category.{u_8, u_7} (D i)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Category.{u_1, u_2} I]` — instance hypothesis retained; no weaker instance checked.
  - `(u : (i : I) → CategoryTheory.Functor (D i) C)` — explicit argument retained; no counterexample supplied.
  - `(T : ⦃i j : I⦄ → (i ⟶ j) → CategoryTheory.Functor (D i) (D j))` — explicit argument retained; no counterexample supplied.
  - `(e : ⦃i j : I⦄ → (a : i ⟶ j) → (T a).comp (u j) ≅ u i)` — explicit argument retained; no counterexample supplied.
  - `{P Q : CategoryTheory.Functor C A}` — explicit argument retained; no counterexample supplied.
  - `(σ : (i : I) → (u i).comp P ⟶ (u i).comp Q)` — explicit argument retained; no counterexample supplied.
  - `(∀ ⦃i j : I⦄ (a : i ⟶ j) (V : D i), (σ i).app V = CategoryTheory.CategoryStruct.comp (P.map ((e a).inv.app V)) (CategoryTheory.CategoryStruct.comp ((σ j).app ((T a).obj V)) (Q.map ((e a).hom.app V))))` — explicit argument retained; no counterexample supplied.
  - `(∀ ⦃i j : I⦄ (V : D i) (W : D j) (f : (u i).obj V ⟶ (u j).obj W), ∃ k a b g, CategoryTheory.CategoryStruct.comp ((u k).map g) ((e b).hom.app W) = CategoryTheory.CategoryStruct.comp ((e a).hom.app V) f)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 61–87, span 27 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D005 `CategoryTheory.MorphismProperty.WellOrder.iicTopIioEquiv`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D005-S `iicTopIioEquiv (j : J) : Set.Iio j ≃o Set.Iio (⟨j, le_rfl⟩ : Set.Iic j) where`; D005-G `iicTopIioEquiv (j : J) : Set.Iio j ≃o Set.Iio (⟨j, le_rfl⟩ : Set.Iic j) where`. Complete multiline searches (2): D005-S, D005-G; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(j : J) : Set.Iio j ≃o Set.Iio (⟨j, le_rfl⟩ : Set.Iic j)` (SHA-256 `8f30095ca7cdf01354cefa6664fbe48d45e3b592f71f3f956132cc7dac5f493b`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 128–139, span 12 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D006 `CategoryTheory.MorphismProperty.WellOrder.iicTopLatchingEquivalence`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D006-S `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).symm.trans`; D006-G `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).symm.trans`. Complete multiline searches (3): D006-S, D006-G, D006-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(j : J) : (latchingIndex (⊤ : MorphismProperty (Set.Iic j)) (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory ≌ (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory` (SHA-256 `1b257808060fdf7cc467511cf60dc7b2caffe236d50aac03636ac4ec26d4abb8`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 144–149, span 6 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D007 `CategoryTheory.MorphismProperty.WellOrder.latchingIndexIioFunctor`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D007-S `Set.Iio j ⥤ (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory where`; D007-G `Set.Iio j ⥤ (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory where`. Complete multiline searches (2): D007-S, D007-G; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(j : J) : Set.Iio j ⥤ (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory` (SHA-256 `67f149aeaf1a2c025a7175af78fa21816e4e932324b2159c36bc9cafddb330c8`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 45–55, span 11 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D008 `CategoryTheory.MorphismProperty.WellOrder.latchingIndexIioInverse`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D008-S `(latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory ⥤ Set.Iio j where`; D008-G `(latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory ⥤ Set.Iio j where`. Complete multiline searches (2): D008-S, D008-G; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(j : J) : (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory ⥤ Set.Iio j` (SHA-256 `14a05599d602bc7a5b3f3edf730571ced60b522f6847a7d72041b6e7e09da333`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 60–68, span 9 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D009 `CategoryTheory.MorphismProperty.WellOrder.restriction`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D009-S `restriction (X : J ⥤ C) (t : J) : Set.Iio t ⥤ C :=`. Complete multiline searches (1): D009-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(X : J ⥤ C) (t : J) : Set.Iio t ⥤ C` (SHA-256 `d16f40e8318810480bc33380561fd49e7c53bb8b16def7d1e4a98926a0c98406`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `CategoryTheory.Functor J C` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `(t : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 34–35, span 2 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D010 `CategoryTheory.MorphismProperty.WellOrder.restrictionMap`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D010-S `restriction S t ⟶ restriction T t :=`. Complete multiline searches (1): D010-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{S T : J ⥤ C} (φ : S ⟶ T) (t : J) : restriction S t ⟶ restriction T t` (SHA-256 `bdf0c34ecb958ae32842c65eaaaef1be422a01d836a67221877a00f0f75810d9`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `(S ⟶ T)` — explicit argument retained; no counterexample supplied.
  - `(t : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 38–40, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D011 `CategoryTheory.MorphismProperty.latchingIndexIioEquivalence`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D011-S `Set.Iio j ≌ (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory where`; D011-G `Set.Iio j ≌ (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory where`. Complete multiline searches (2): D011-S, D011-G; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(j : J) : Set.Iio j ≌ (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory` (SHA-256 `076c5f4a135b301ec86ff0152e45c40b0f968bdc3ee1c6049c81244f23bdd941`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 82–98, span 17 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D012 `CategoryTheory.MorphismProperty.latchingIndexIioEquivalence_functor_obj_inverse_obj`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D012-S `((latchingIndexIioEquivalence j).inverse.obj u) = u`; D012-G `((latchingIndexIioEquivalence j).inverse.obj u) = u`. Complete multiline searches (3): D012-S, D012-G, D012-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(j : J) (u : (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory) : (latchingIndexIioEquivalence j).functor.obj ((latchingIndexIioEquivalence j).inverse.obj u) = u` (SHA-256 `745e4a31bf778f5e25830c20696682acf49efcf4dcc543cdf4b9032d5eee0f6d`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
  - `(u : (⊤.latchingIndex j).FullSubcategory)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 111–117, span 7 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D013 `CategoryTheory.MorphismProperty.latchingIndexIioEquivalence_inverse_obj_functor_obj`

Module: `AlgebraicTopology/Reedy/WellOrder/Latching`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D013-S `latchingIndexIioEquivalence_inverse_obj_functor_obj (j : J) (s : Set.Iio j) :`; D013-G `latchingIndexIioEquivalence_inverse_obj_functor_obj (j : J) (s : Set.Iio j) :`. Complete multiline searches (3): D013-S, D013-G, D013-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(j : J) (s : Set.Iio j) : (latchingIndexIioEquivalence j).inverse.obj ((latchingIndexIioEquivalence j).functor.obj s) = s` (SHA-256 `e727d11560d54802e8f19e33068f5bbd44a7788293bfce39333ddb9fc8788b11`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
  - `(s : ↑(Set.Iio j))` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 102–107, span 6 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D014 `CategoryTheory.MorphismProperty.WellOrder.FromLast.Compatible`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D014-S `c.ι.app ⟨i, hi⟩ ≫ top = τ.app ⟨i, hi⟩ ≫ Y.map (homOfLE hi.le)`. Complete multiline searches (2): D014-S, D014-S-defining-body; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `: Prop` (SHA-256 `ed67660129784c837b5ba4a9e21be61bc0fd5c32db42e4be3039ebe804be72f6`). Exact base: generic `: Prop` in 7355 base files; no defining-body hit. Covered open PRs (50/2904): generic `: Prop` in 9 other covered PRs; defining-body hit only in public #74748 (self), with no non-self body hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{Z : CategoryTheory.Functor (↑(Set.Iio j)) C}` — explicit argument retained; no counterexample supplied.
  - `(Z ⟶ CategoryTheory.MorphismProperty.WellOrder.restriction Y j)` — explicit argument retained; no counterexample supplied.
  - `(c : CategoryTheory.Limits.Cocone Z)` — explicit argument retained; no counterexample supplied.
  - `(c.pt ⟶ Y.obj j)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 204–205, span 2 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D015 `CategoryTheory.MorphismProperty.WellOrder.ToLast.Compatible`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D015-S `X.map (homOfLE hi.le) ≫ top = τ.app ⟨i, hi⟩ ≫ c.ι.app ⟨i, hi⟩`. Complete multiline searches (2): D015-S, D015-S-defining-body; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `: Prop` (SHA-256 `ed67660129784c837b5ba4a9e21be61bc0fd5c32db42e4be3039ebe804be72f6`). Exact base: generic `: Prop` in 7355 base files; no defining-body hit. Covered open PRs (50/2904): generic `: Prop` in 9 other covered PRs; defining-body hit only in public #74748 (self), with no non-self body hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{X : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{Z : CategoryTheory.Functor (↑(Set.Iio j)) C}` — explicit argument retained; no counterexample supplied.
  - `(CategoryTheory.MorphismProperty.WellOrder.restriction X j ⟶ Z)` — explicit argument retained; no counterexample supplied.
  - `(c : CategoryTheory.Limits.Cocone Z)` — explicit argument retained; no counterexample supplied.
  - `(X.obj j ⟶ c.pt)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 154–155, span 2 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D016 `CategoryTheory.MorphismProperty.WellOrder.fixedCocone`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D016-S `fixedCocone (X : J ⥤ C) (j : J) : Cocone (restriction X j) :=`. Complete multiline searches (1): D016-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(X : J ⥤ C) (j : J) : Cocone (restriction X j)` (SHA-256 `963452dc0b9675e5750df688d5e07f09444907f051b5c686a9bfa195076b385d`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : CategoryTheory.Functor J C)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 290–291, span 2 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D017 `CategoryTheory.MorphismProperty.WellOrder.fromLast`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D017-S `fromLast {j : J} {Y : J ⥤ C} {Z : Set.Iio j ⥤ C} (τ : Z ⟶ restriction Y j)`. Complete multiline searches (1): D017-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{j : J} {Y : J ⥤ C} {Z : Set.Iio j ⥤ C} (τ : Z ⟶ restriction Y j) (c : Cocone Z) (top : c.pt ⟶ Y.obj j) (h : FromLast.Compatible τ c top) : ofCocone c ⟶ iicDiagram Y j` (SHA-256 `6431d92bcb289686712b7d5242dba5cec2b04ad6b4565b153745c7c1b06cd3d9`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{Z : CategoryTheory.Functor (↑(Set.Iio j)) C}` — explicit argument retained; no counterexample supplied.
  - `(τ : Z ⟶ CategoryTheory.MorphismProperty.WellOrder.restriction Y j)` — explicit argument retained; no counterexample supplied.
  - `(c : CategoryTheory.Limits.Cocone Z)` — explicit argument retained; no counterexample supplied.
  - `(top : c.pt ⟶ Y.obj j)` — explicit argument retained; no counterexample supplied.
  - `CategoryTheory.MorphismProperty.WellOrder.FromLast.Compatible τ c top` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 227–231, span 5 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D018 `CategoryTheory.MorphismProperty.WellOrder.fromLast_app_of_lt`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D018-S `(fromLast τ c top h).app ⟨i, hi.le⟩ = (ofCoconeObjIso c i hi).hom ≫ τ.app ⟨i, hi⟩`; D018-G `(fromLast τ c top h).app ⟨i, hi.le⟩ = (ofCoconeObjIso c i hi).hom ≫ τ.app ⟨i, hi⟩`. Complete multiline searches (3): D018-S, D018-G, D018-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{j : J} {Y : J ⥤ C} {Z : Set.Iio j ⥤ C} (τ : Z ⟶ restriction Y j) (c : Cocone Z) (top : c.pt ⟶ Y.obj j) (h : FromLast.Compatible τ c top) (i : J) (hi : i < j) : (fromLast τ c top h).app ⟨i, hi.le⟩ = (ofCoconeObjIso c i hi).hom ≫ τ.app ⟨i, hi⟩` (SHA-256 `dacd45711295874a8072fb2498a1842d0c72770736a01ca55ad7fdccc93c7b0e`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{Z : CategoryTheory.Functor (↑(Set.Iio j)) C}` — explicit argument retained; no counterexample supplied.
  - `(τ : Z ⟶ CategoryTheory.MorphismProperty.WellOrder.restriction Y j)` — explicit argument retained; no counterexample supplied.
  - `(c : CategoryTheory.Limits.Cocone Z)` — explicit argument retained; no counterexample supplied.
  - `(top : c.pt ⟶ Y.obj j)` — explicit argument retained; no counterexample supplied.
  - `(h : CategoryTheory.MorphismProperty.WellOrder.FromLast.Compatible τ c top)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(i : J)` — explicit argument retained; no counterexample supplied.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 262–267, span 6 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D019 `CategoryTheory.MorphismProperty.WellOrder.fromLast_app_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D019-S `(fromLast τ c top h).app ⟨j, by simp⟩ = (ofCoconeObjIsoPt c).hom ≫ top`; D019-G `(fromLast τ c top h).app ⟨j, by simp⟩ = (ofCoconeObjIsoPt c).hom ≫ top`. Complete multiline searches (3): D019-S, D019-G, D019-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{j : J} {Y : J ⥤ C} {Z : Set.Iio j ⥤ C} (τ : Z ⟶ restriction Y j) (c : Cocone Z) (top : c.pt ⟶ Y.obj j) (h : FromLast.Compatible τ c top) : (fromLast τ c top h).app ⟨j, by simp⟩ = (ofCoconeObjIsoPt c).hom ≫ top` (SHA-256 `063989c41f279c8feb42f81915dd0ddfee8d642bfdc626761539657b02160620`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{Z : CategoryTheory.Functor (↑(Set.Iio j)) C}` — explicit argument retained; no counterexample supplied.
  - `(τ : Z ⟶ CategoryTheory.MorphismProperty.WellOrder.restriction Y j)` — explicit argument retained; no counterexample supplied.
  - `(c : CategoryTheory.Limits.Cocone Z)` — explicit argument retained; no counterexample supplied.
  - `(top : c.pt ⟶ Y.obj j)` — explicit argument retained; no counterexample supplied.
  - `(h : CategoryTheory.MorphismProperty.WellOrder.FromLast.Compatible τ c top)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 271–277, span 7 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D020 `CategoryTheory.MorphismProperty.WellOrder.iicDiagram`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D020-S `iicDiagram (X : J ⥤ C) (j : J) : Set.Iic j ⥤ C :=`. Complete multiline searches (1): D020-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(X : J ⥤ C) (j : J) : Set.Iic j ⥤ C` (SHA-256 `c16bd208691acde5378a9c9d9eeea3fbbeeb9c32e1815e435e9e567e5f68b9eb`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `CategoryTheory.Functor J C` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 36–37, span 2 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D021 `CategoryTheory.MorphismProperty.WellOrder.iicIioSuccEquiv`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D021-S `Set.Iic j ≃o Set.Iio (Order.succ j) :=`. Complete multiline searches (1): D021-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[SuccOrder J] {j : J} (hj : ¬IsMax j) : Set.Iic j ≃o Set.Iio (Order.succ j)` (SHA-256 `b04560a428a410cdb571d9f42ec9edc635c4f0723a2d52020d33a3079a418be6`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `¬IsMax j` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 65–67, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D022 `CategoryTheory.MorphismProperty.WellOrder.iicIioSuccEquiv_symm_apply`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D022-S `iicIioSuccEquiv_symm_apply [SuccOrder J] {j : J} (hj : ¬IsMax j)`. Complete multiline searches (1): D022-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[SuccOrder J] {j : J} (hj : ¬IsMax j) (k : Set.Iio (Order.succ j)) : (iicIioSuccEquiv hj).symm k = ⟨k.val, (Order.lt_succ_iff_of_not_isMax hj).1 k.property⟩` (SHA-256 `3c3add21effe76f71c74bcfd7bac2bb1c727220443322c2e1b98408675e642bd`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `(hj : ¬IsMax j)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(k : ↑(Set.Iio (Order.succ j)))` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 71–74, span 4 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D023 `CategoryTheory.MorphismProperty.WellOrder.iicToIio`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D023-S `iicToIio {i j : J} (h : i < j) : Set.Iic i ↪o Set.Iio j :=`. Complete multiline searches (1): D023-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{i j : J} (h : i < j) : Set.Iic i ↪o Set.Iio j` (SHA-256 `ab156c3d68f47a60192bcc2c958ac297a96ce088a681d4b3e1728219018ccdb1`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{i j : J}` — explicit argument retained; no counterexample supplied.
  - `i < j` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 50–51, span 2 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D024 `CategoryTheory.MorphismProperty.WellOrder.iicToIio_apply`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D024-S `iicToIio_apply {i j : J} (h : i < j) (k : Set.Iic i) :`. Complete multiline searches (1): D024-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{i j : J} (h : i < j) (k : Set.Iic i) : iicToIio h k = ⟨k.val, lt_of_le_of_lt k.property h⟩` (SHA-256 `4c35d283955566e001e6e671b8733217a6a9754ddfe5d3ca8dd6dd6d10420f2d`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{i j : J}` — explicit argument retained; no counterexample supplied.
  - `(h : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(k : ↑(Set.Iic i))` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 55–56, span 2 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D025 `CategoryTheory.MorphismProperty.WellOrder.iicToIio_le`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D025-S `iicToIio_le {i j : J} (hi : i < j) (a : Set.Iic i) :`. Complete multiline searches (1): D025-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{i j : J} (hi : i < j) (a : Set.Iic i) : iicToIio hi a ≤ ⟨i, hi⟩` (SHA-256 `004dd1b0e7a4afd3a00547cfebf441ce868d203da864b67a069a558978a343be`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{i j : J}` — explicit argument retained; no counterexample supplied.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(a : ↑(Set.Iic i))` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 59–60, span 2 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D026 `CategoryTheory.MorphismProperty.WellOrder.iicTopLatchingDiagramIso`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D026-S `latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙ iicDiagram X j :=`; D026-G `latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙ iicDiagram X j :=`. Complete multiline searches (3): D026-S, D026-G, D026-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(X : J ⥤ C) (j : J) : (iicTopLatchingEquivalence j).functor ⋙ latchingDiagram (⊤ : MorphismProperty J) j ⋙ X ≅ latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙ iicDiagram X j` (SHA-256 `4d30b283a4266c548c3541147ccd9190de40ccaa54e24c29a9db9a79fc60df68`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : CategoryTheory.Functor J C)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 77–84, span 8 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D027 `CategoryTheory.MorphismProperty.WellOrder.iicTopLatchingDiagramIso_hom_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D027-S `iicTopLatchingDiagramIso_hom_app (X : J ⥤ C) (j : J)`. Complete multiline searches (1): D027-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(X : J ⥤ C) (j : J) (u : (latchingIndex (⊤ : MorphismProperty (Set.Iic j)) (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory) : (iicTopLatchingDiagramIso X j).hom.app u = 𝟙 _` (SHA-256 `4ee214da73866795bc2ab956fa0cd6ee8fcc0d92d6718e1bd7d712042f42c2f0`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : CategoryTheory.Functor J C)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
  - `(u : (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 88–91, span 4 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D028 `CategoryTheory.MorphismProperty.WellOrder.iicTopLatchingDiagramIso_inv_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D028-S `iicTopLatchingDiagramIso_inv_app (X : J ⥤ C) (j : J)`. Complete multiline searches (1): D028-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(X : J ⥤ C) (j : J) (u : (latchingIndex (⊤ : MorphismProperty (Set.Iic j)) (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory) : (iicTopLatchingDiagramIso X j).inv.app u = 𝟙 _` (SHA-256 `b563f3810ea81f5f814377c69e50b1272b23f9da1d2b54ec8dc2af74c7c1bbda`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : CategoryTheory.Functor J C)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
  - `(u : (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 95–98, span 4 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D029 `CategoryTheory.MorphismProperty.WellOrder.iicTopLatchingObjIso`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D029-S `MorphismProperty.latchingObj (⊤ : MorphismProperty (Set.Iic j)) (iicDiagram X j)`; D029-G `MorphismProperty.latchingObj (⊤ : MorphismProperty (Set.Iic j)) (iicDiagram X j)`. Complete multiline searches (3): D029-S, D029-G, D029-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(X : J ⥤ C) (j : J) [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)] [HasColimit (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙ iicDiagram X j)] : MorphismProperty.latchingObj (⊤ : MorphismProperty (Set.Iic j)) (iicDiagram X j) ⟨j, le_rfl⟩ ≅ MorphismProperty.latchingObj (⊤ : MorphismProperty J) X j` (SHA-256 `e6c9db9b5875b0d777ad3520ed24101a9553e72e4dddffc2c0020a7c8dbc36ca`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : CategoryTheory.Functor J C)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram j).comp X)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram ⟨j, ⋯⟩).comp (CategoryTheory.MorphismProperty.WellOrder.iicDiagram X j))]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 101–107, span 7 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D030 `CategoryTheory.MorphismProperty.WellOrder.natTransIioBot`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D030-S `natTransIioBot [OrderBot J] {X Y : Set.Iio (⊥ : J) ⥤ C} : X ⟶ Y where`. Complete multiline searches (1): D030-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[OrderBot J] {X Y : Set.Iio (⊥ : J) ⥤ C} : X ⟶ Y` (SHA-256 `429e751ed49d68c6aa66a6f92fb5ce60a218d39227f15e382eb3354cc65bfc33`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor (↑(Set.Iio ⊥)) C}` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 41–45, span 5 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D031 `CategoryTheory.MorphismProperty.WellOrder.toLast`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D031-S `toLast {j : J} {X : J ⥤ C} {Z : Set.Iio j ⥤ C} (τ : restriction X j ⟶ Z)`. Complete multiline searches (1): D031-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{j : J} {X : J ⥤ C} {Z : Set.Iio j ⥤ C} (τ : restriction X j ⟶ Z) (c : Cocone Z) (top : X.obj j ⟶ c.pt) (h : ToLast.Compatible τ c top) : iicDiagram X j ⟶ ofCocone c` (SHA-256 `b6ddd60eb7baeba9950eaa2bc2f1fa559932f6e7a573efac2b3154c81cd4cc11`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{X : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{Z : CategoryTheory.Functor (↑(Set.Iio j)) C}` — explicit argument retained; no counterexample supplied.
  - `(τ : CategoryTheory.MorphismProperty.WellOrder.restriction X j ⟶ Z)` — explicit argument retained; no counterexample supplied.
  - `(c : CategoryTheory.Limits.Cocone Z)` — explicit argument retained; no counterexample supplied.
  - `(top : X.obj j ⟶ c.pt)` — explicit argument retained; no counterexample supplied.
  - `CategoryTheory.MorphismProperty.WellOrder.ToLast.Compatible τ c top` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 178–182, span 5 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D032 `CategoryTheory.MorphismProperty.WellOrder.toLastFixed`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D032-S `toLastFixed {j : J} {T X : J ⥤ C} (τ : restriction T j ⟶ restriction X j)`. Complete multiline searches (1): D032-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{j : J} {T X : J ⥤ C} (τ : restriction T j ⟶ restriction X j) (top : T.obj j ⟶ X.obj j) (h : ToLast.Compatible τ (fixedCocone X j) top) : iicDiagram T j ⟶ iicDiagram X j` (SHA-256 `a06f05c00c6e86551f1076b0c0804ea3eaac0b9f95af3528d767f6fade0cd779`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{T X : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `(τ : CategoryTheory.MorphismProperty.WellOrder.restriction T j ⟶ CategoryTheory.MorphismProperty.WellOrder.restriction X j)` — explicit argument retained; no counterexample supplied.
  - `(top : T.obj j ⟶ X.obj j)` — explicit argument retained; no counterexample supplied.
  - `CategoryTheory.MorphismProperty.WellOrder.ToLast.Compatible τ (CategoryTheory.MorphismProperty.WellOrder.fixedCocone X j) top` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 337–340, span 4 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D033 `CategoryTheory.MorphismProperty.WellOrder.toLastFixed_app_of_lt`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D033-S `(toLastFixed τ top h).app ⟨i, hi.le⟩ = τ.app ⟨i, hi⟩`; D033-G `(toLastFixed τ top h).app ⟨i, hi.le⟩ = τ.app ⟨i, hi⟩`. Complete multiline searches (3): D033-S, D033-G, D033-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{j : J} {T X : J ⥤ C} (τ : restriction T j ⟶ restriction X j) (top : T.obj j ⟶ X.obj j) (h : ToLast.Compatible τ (fixedCocone X j) top) (i : J) (hi : i < j) : (toLastFixed τ top h).app ⟨i, hi.le⟩ = τ.app ⟨i, hi⟩` (SHA-256 `ff045b2807ed411b037685fcfacce8be0329e337361aa1aea0235b33979a7ddf`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{T X : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `(τ : CategoryTheory.MorphismProperty.WellOrder.restriction T j ⟶ CategoryTheory.MorphismProperty.WellOrder.restriction X j)` — explicit argument retained; no counterexample supplied.
  - `(top : T.obj j ⟶ X.obj j)` — explicit argument retained; no counterexample supplied.
  - `(h : CategoryTheory.MorphismProperty.WellOrder.ToLast.Compatible τ (CategoryTheory.MorphismProperty.WellOrder.fixedCocone X j) top)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(i : J)` — explicit argument retained; no counterexample supplied.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 344–351, span 8 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D034 `CategoryTheory.MorphismProperty.WellOrder.toLastFixed_app_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D034-S `(toLastFixed τ top h).app ⟨j, by simp⟩ = top`; D034-G `(toLastFixed τ top h).app ⟨j, by simp⟩ = top`. Complete multiline searches (3): D034-S, D034-G, D034-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{j : J} {T X : J ⥤ C} (τ : restriction T j ⟶ restriction X j) (top : T.obj j ⟶ X.obj j) (h : ToLast.Compatible τ (fixedCocone X j) top) : (toLastFixed τ top h).app ⟨j, by simp⟩ = top` (SHA-256 `b3ae2fa7013208160cb4ea896d4d5baef3be836acb1432e89e84b3b19ba44521`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{T X : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `(τ : CategoryTheory.MorphismProperty.WellOrder.restriction T j ⟶ CategoryTheory.MorphismProperty.WellOrder.restriction X j)` — explicit argument retained; no counterexample supplied.
  - `(top : T.obj j ⟶ X.obj j)` — explicit argument retained; no counterexample supplied.
  - `(h : CategoryTheory.MorphismProperty.WellOrder.ToLast.Compatible τ (CategoryTheory.MorphismProperty.WellOrder.fixedCocone X j) top)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 355–360, span 6 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D035 `CategoryTheory.MorphismProperty.WellOrder.toLast_app_of_lt`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D035-S `(toLast τ c top h).app ⟨i, hi.le⟩ = τ.app ⟨i, hi⟩ ≫ (ofCoconeObjIso c i hi).inv`; D035-G `(toLast τ c top h).app ⟨i, hi.le⟩ = τ.app ⟨i, hi⟩ ≫ (ofCoconeObjIso c i hi).inv`. Complete multiline searches (3): D035-S, D035-G, D035-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{j : J} {X : J ⥤ C} {Z : Set.Iio j ⥤ C} (τ : restriction X j ⟶ Z) (c : Cocone Z) (top : X.obj j ⟶ c.pt) (h : ToLast.Compatible τ c top) (i : J) (hi : i < j) : (toLast τ c top h).app ⟨i, hi.le⟩ = τ.app ⟨i, hi⟩ ≫ (ofCoconeObjIso c i hi).inv` (SHA-256 `8259b7e271f3f9747f734479f08bdb0475b054351c35042f02d89fe1d5fe8ef6`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{X : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{Z : CategoryTheory.Functor (↑(Set.Iio j)) C}` — explicit argument retained; no counterexample supplied.
  - `(τ : CategoryTheory.MorphismProperty.WellOrder.restriction X j ⟶ Z)` — explicit argument retained; no counterexample supplied.
  - `(c : CategoryTheory.Limits.Cocone Z)` — explicit argument retained; no counterexample supplied.
  - `(top : X.obj j ⟶ c.pt)` — explicit argument retained; no counterexample supplied.
  - `(h : CategoryTheory.MorphismProperty.WellOrder.ToLast.Compatible τ c top)` — explicit proof hypothesis retained; no counterexample supplied.
  - `(i : J)` — explicit argument retained; no counterexample supplied.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 243–248, span 6 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D036 `CategoryTheory.MorphismProperty.WellOrder.toLast_app_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D036-S `(toLast τ c top h).app ⟨j, by simp⟩ = top ≫ (ofCoconeObjIsoPt c).inv`; D036-G `(toLast τ c top h).app ⟨j, by simp⟩ = top ≫ (ofCoconeObjIsoPt c).inv`. Complete multiline searches (3): D036-S, D036-G, D036-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{j : J} {X : J ⥤ C} {Z : Set.Iio j ⥤ C} (τ : restriction X j ⟶ Z) (c : Cocone Z) (top : X.obj j ⟶ c.pt) (h : ToLast.Compatible τ c top) : (toLast τ c top h).app ⟨j, by simp⟩ = top ≫ (ofCoconeObjIsoPt c).inv` (SHA-256 `4135465094a68fa81aa4ce2bfe25261211e27e0fe045eb84a35ac1cd2c727b57`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{X : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{Z : CategoryTheory.Functor (↑(Set.Iio j)) C}` — explicit argument retained; no counterexample supplied.
  - `(τ : CategoryTheory.MorphismProperty.WellOrder.restriction X j ⟶ Z)` — explicit argument retained; no counterexample supplied.
  - `(c : CategoryTheory.Limits.Cocone Z)` — explicit argument retained; no counterexample supplied.
  - `(top : X.obj j ⟶ c.pt)` — explicit argument retained; no counterexample supplied.
  - `(h : CategoryTheory.MorphismProperty.WellOrder.ToLast.Compatible τ c top)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 252–258, span 7 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D037 `CategoryTheory.MorphismProperty.WellOrder.ι_iicTopLatchingObjIso_hom`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D037-S `[HasColimit (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙`; D037-G `[HasColimit (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙`. Complete multiline searches (3): D037-S, D037-G, D037-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(X : J ⥤ C) (j : J) [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)] [HasColimit (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙ iicDiagram X j)] (u : (latchingIndex (⊤ : MorphismProperty (Set.Iic j)) (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory) : colimit.ι (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙ iicDiagram X j) u ≫ (iicTopLatchingObjIso X j).hom = colimit.ι (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X) ((iicTopLatchingEquivalence j).functor.obj u)` (SHA-256 `2362ff594113ccfd88e8f96add20d1f35be97fef950b3494a8b3864d2c75ad06`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : CategoryTheory.Functor J C)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram j).comp X)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram ⟨j, ⋯⟩).comp (CategoryTheory.MorphismProperty.WellOrder.iicDiagram X j))]` — instance hypothesis retained; no weaker instance checked.
  - `(u : (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 111–122, span 12 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D038 `CategoryTheory.MorphismProperty.WellOrder.FromLast.app`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D038-S `app (i : J) (hi : i ≤ j) : (ofCocone c).obj ⟨i, hi⟩ ⟶ Y.obj i :=`; D038-G `app (i : J) (hi : i ≤ j) : (ofCocone c).obj ⟨i, hi⟩ ⟶ Y.obj i :=`. Complete multiline searches (5): D038-S, D038-G, D038-P, D038-H1-statement, D038-H1-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(i : J) (hi : i ≤ j) : (ofCocone c).obj ⟨i, hi⟩ ⟶ Y.obj i` (SHA-256 `e3a066ac339439f5e8a7e30f0d7cf4ca6c5a12ef870e600d7c273ed6a5a95e16`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{Z : ↑(Set.Iio j) ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `(Z ⟶ restriction Y j)` — explicit argument retained; no counterexample supplied.
  - `(c : Cocone Z)` — explicit argument retained; no counterexample supplied.
  - `(c.pt ⟶ Y.obj j)` — explicit argument retained; no counterexample supplied.
  - `(i : J)` — explicit argument retained; no counterexample supplied.
  - `(hi : i ≤ j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 190–199, span 10 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D039 `CategoryTheory.MorphismProperty.WellOrder.FromLast.naturality`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D039-S `(ofCocone c).map (homOfLE f : (⟨i₁, f.trans hi₂⟩ : Set.Iic j) ⟶ ⟨i₂, hi₂⟩) ≫`; D039-G `(ofCocone c).map (homOfLE f : (⟨i₁, f.trans hi₂⟩ : Set.Iic j) ⟶ ⟨i₂, hi₂⟩) ≫`. Complete multiline searches (3): D039-S, D039-G, D039-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(h : Compatible τ c top) {i₁ i₂ : J} (f : i₁ ≤ i₂) (hi₂ : i₂ ≤ j) : (ofCocone c).map (homOfLE f : (⟨i₁, f.trans hi₂⟩ : Set.Iic j) ⟶ ⟨i₂, hi₂⟩) ≫ app τ c top i₂ hi₂ = app τ c top i₁ (f.trans hi₂) ≫ Y.map (homOfLE f)` (SHA-256 `11732c3d4fc9f128edadca0278f16c8b3fba629e3d598e3d65a79569239d8b1e`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{Z : ↑(Set.Iio j) ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `(τ : Z ⟶ restriction Y j)` — explicit argument retained; no counterexample supplied.
  - `(c : Cocone Z)` — explicit argument retained; no counterexample supplied.
  - `(top : c.pt ⟶ Y.obj j)` — explicit argument retained; no counterexample supplied.
  - `FromLast.Compatible τ c top` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 207–222, span 16 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D040 `CategoryTheory.MorphismProperty.WellOrder.ToLast.app`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D040-S `app (i : J) (hi : i ≤ j) : X.obj i ⟶ (ofCocone c).obj ⟨i, hi⟩ :=`; D040-G `app (i : J) (hi : i ≤ j) : X.obj i ⟶ (ofCocone c).obj ⟨i, hi⟩ :=`. Complete multiline searches (5): D040-S, D040-G, D040-P, D040-H1-statement, D040-H1-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(i : J) (hi : i ≤ j) : X.obj i ⟶ (ofCocone c).obj ⟨i, hi⟩` (SHA-256 `5d3d7b14910db14013ce618f95b223120d9941a016e1733f9647a46a7483b5ac`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{X : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{Z : ↑(Set.Iio j) ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `(restriction X j ⟶ Z)` — explicit argument retained; no counterexample supplied.
  - `(c : Cocone Z)` — explicit argument retained; no counterexample supplied.
  - `(X.obj j ⟶ c.pt)` — explicit argument retained; no counterexample supplied.
  - `(i : J)` — explicit argument retained; no counterexample supplied.
  - `(hi : i ≤ j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 137–149, span 13 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D041 `CategoryTheory.MorphismProperty.WellOrder.ToLast.naturality`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D041-S `(ofCocone c).map (homOfLE f : (⟨i₁, f.trans hi₂⟩ : Set.Iic j) ⟶ ⟨i₂, hi₂⟩)`; D041-G `(ofCocone c).map (homOfLE f : (⟨i₁, f.trans hi₂⟩ : Set.Iic j) ⟶ ⟨i₂, hi₂⟩)`. Complete multiline searches (3): D041-S, D041-G, D041-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(h : Compatible τ c top) {i₁ i₂ : J} (f : i₁ ≤ i₂) (hi₂ : i₂ ≤ j) : X.map (homOfLE f) ≫ app τ c top i₂ hi₂ = app τ c top i₁ (f.trans hi₂) ≫ (ofCocone c).map (homOfLE f : (⟨i₁, f.trans hi₂⟩ : Set.Iic j) ⟶ ⟨i₂, hi₂⟩)` (SHA-256 `e0f7ce273cffce2280c29b24aace39a7896a78016754871d844596e5ed7a1a7a`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{X : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{Z : ↑(Set.Iio j) ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `(τ : restriction X j ⟶ Z)` — explicit argument retained; no counterexample supplied.
  - `(c : Cocone Z)` — explicit argument retained; no counterexample supplied.
  - `(top : X.obj j ⟶ c.pt)` — explicit argument retained; no counterexample supplied.
  - `ToLast.Compatible τ c top` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 157–173, span 17 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D042 `CategoryTheory.MorphismProperty.WellOrder.lt_or_eq_and_lt_or_eq_of_le_of_le`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D042-S `i₂ < j ∨ (i₂ = j ∧ (i₁ < j ∨ i₁ = j))`; D042-G `i₂ < j ∨ (i₂ = j ∧ (i₁ < j ∨ i₁ = j))`. Complete multiline searches (3): D042-S, D042-G, D042-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{i₁ i₂ j : J} (f : i₁ ≤ i₂) (hi₂ : i₂ ≤ j) : i₂ < j ∨ (i₂ = j ∧ (i₁ < j ∨ i₁ = j))` (SHA-256 `e67e0b20f0597eb8373251f8ee0abfe78970b985c47b2ab6f98f7bb1a0b3ad97`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{i₁ i₂ j : J}` — explicit argument retained; no counterexample supplied.
  - `i₁ ≤ i₂` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `i₂ ≤ j` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 124–129, span 6 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D043 `CategoryTheory.MorphismProperty.WellOrder.ofCoconeFixedIso`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D043-S `ofCoconeFixedIso (X : J ⥤ C) (j : J) : ofCocone (fixedCocone X j) ≅ iicDiagram X j where`; D043-G `ofCoconeFixedIso (X : J ⥤ C) (j : J) : ofCocone (fixedCocone X j) ≅ iicDiagram X j where`. Complete multiline searches (2): D043-S, D043-G; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(X : J ⥤ C) (j : J) : ofCocone (fixedCocone X j) ≅ iicDiagram X j` (SHA-256 `b1a9dfa129a87ef032ac105da2cbb6660ab4dea8f0fd7a181302e66bee0ef11e`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : J ⥤ C)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 294–318, span 25 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D044 `CategoryTheory.MorphismProperty.WellOrder.ofCoconeFixedIso_hom_app_of_lt`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D044-S `(ofCoconeObjIso (fixedCocone X j) i hi).hom`; D044-G `(ofCoconeObjIso (fixedCocone X j) i hi).hom`. Complete multiline searches (3): D044-S, D044-G, D044-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(X : J ⥤ C) (j i : J) (hi : i < j) : (ofCoconeFixedIso X j).hom.app ⟨i, hi.le⟩ = (ofCoconeObjIso (fixedCocone X j) i hi).hom` (SHA-256 `fc9ad798690d5d8e01502e775ea9dfb5c11a05b34860c1e0b4eff2b5d17217e1`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : J ⥤ C)` — explicit argument retained; no counterexample supplied.
  - `(j i : J)` — explicit argument retained; no counterexample supplied.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 321–326, span 6 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D045 `CategoryTheory.MorphismProperty.WellOrder.ofCoconeFixedIso_hom_app_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Interval`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D045-S `(ofCoconeObjIsoPt (fixedCocone X j)).hom`; D045-G `(ofCoconeObjIsoPt (fixedCocone X j)).hom`. Complete multiline searches (3): D045-S, D045-G, D045-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(X : J ⥤ C) (j : J) : (ofCoconeFixedIso X j).hom.app ⟨j, by simp⟩ = (ofCoconeObjIsoPt (fixedCocone X j)).hom` (SHA-256 `8969e54ae5b0f0fc5613a46da01a8e3b0e0a46857192ae3a7d97564fa6e64047`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : J ⥤ C)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Interval-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 329–334, span 6 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D046 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.extend`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D046-S `extend (d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct)`; D046-G `extend (d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct)`. Complete multiline searches (2): D046-S, D046-G; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct) (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) : (restrictedSquare φ π a b sq (Set.Iic j)).LiftStruct` (SHA-256 `631cd4611346f4a1bb7fabb060c72e1bc5f18194c8978e4295ea33df7a9bbce0`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : CategoryTheory.CategoryStruct.comp a π = CategoryTheory.CategoryStruct.comp φ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_3 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram j).comp S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram j).comp T)]` — instance hypothesis retained; no weaker instance checked.
  - `[CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram j).comp X)]` — instance hypothesis retained; no weaker instance checked.
  - `⋯.LiftStruct` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `CategoryTheory.HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j)` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 178–202, span 25 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D047 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.extend_l_app_of_lt`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D047-S `extend_l_app_of_lt (d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct)`. Complete multiline searches (1): D047-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct) (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) (i : J) (hi : i < j) : (LiftOn.extend (sq := sq) d hlift).l.app ⟨i, hi.le⟩ = d.l.app ⟨i, hi⟩` (SHA-256 `2786a57d8ec68641594871f871d49e45c0c308d604e9521c2c0e4a73daa9d18a`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : CategoryTheory.CategoryStruct.comp a π = CategoryTheory.CategoryStruct.comp φ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_3 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram j).comp S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram j).comp T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : CategoryTheory.Limits.HasColimit ((⊤.latchingDiagram j).comp X)]` — instance hypothesis retained; no weaker instance checked.
  - `(d : ⋯.LiftStruct)` — explicit argument retained; no counterexample supplied.
  - `(hlift : CategoryTheory.HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))` — explicit proof hypothesis retained; no counterexample supplied.
  - `(i : J)` — explicit argument retained; no counterexample supplied.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 213–217, span 5 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D048 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.restrict`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D048-S `{A B X Y : C'} {f : A ⟶ X} {i : A ⟶ B} {p : X ⟶ Y} {g : B ⟶ Y}`; D048-G `{A B X Y : C'} {f : A ⟶ X} {i : A ⟶ B} {p : X ⟶ Y} {g : B ⟶ Y}`; D048-H1 `:= congrArg G.map d.fac_left`; D048-H2 `:= congrArg G.map d.fac_right`. Complete multiline searches (6): D048-S, D048-G, D048-H1-statement-inferred, D048-H1-proof-term, D048-H2-statement-inferred, D048-H2-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{C' D' : Type*} [Category* C'] [Category* D'] (G : C' ⥤ D') {A B X Y : C'} {f : A ⟶ X} {i : A ⟶ B} {p : X ⟶ Y} {g : B ⟶ Y} {sq : CommSq f i p g} (d : sq.LiftStruct) : (G.map_commSq sq).LiftStruct` (SHA-256 `8f0d34e2b68aba0d6993f2d47276fe9e9004f543207b3c990727fbffafe579a6`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{C' : Type u_2}` — explicit argument retained; no counterexample supplied.
  - `{D' : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst : CategoryTheory.Category.{u_1, u_2} C']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : CategoryTheory.Category.{u_3, u_4} D']` — instance hypothesis retained; no weaker instance checked.
  - `(G : CategoryTheory.Functor C' D')` — explicit argument retained; no counterexample supplied.
  - `{A B X Y : C'}` — explicit argument retained; no counterexample supplied.
  - `{f : A ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{i : A ⟶ B}` — explicit argument retained; no counterexample supplied.
  - `{p : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{g : B ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : CategoryTheory.CommSq f i p g}` — explicit proof hypothesis retained; no counterexample supplied.
  - `sq.LiftStruct` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 45–54, span 10 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D049 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.restrict_l`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D049-S `{A B X Y : C'} {f : A ⟶ X} {i : A ⟶ B} {p : X ⟶ Y} {g : B ⟶ Y}`. Complete multiline searches (1): D049-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{C' D' : Type*} [Category* C'] [Category* D'] (G : C' ⥤ D') {A B X Y : C'} {f : A ⟶ X} {i : A ⟶ B} {p : X ⟶ Y} {g : B ⟶ Y} {sq : CommSq f i p g} (d : sq.LiftStruct) : (restrict G d).l = G.map d.l` (SHA-256 `05d10ebcc83bfc0d2c8d3b94cde05d306a48e5613e0b3193b01437162d61c012`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{C' : Type u_2}` — explicit argument retained; no counterexample supplied.
  - `{D' : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst : CategoryTheory.Category.{u_1, u_2} C']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : CategoryTheory.Category.{u_3, u_4} D']` — instance hypothesis retained; no weaker instance checked.
  - `(G : CategoryTheory.Functor C' D')` — explicit argument retained; no counterexample supplied.
  - `{A B X Y : C'}` — explicit argument retained; no counterexample supplied.
  - `{f : A ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{i : A ⟶ B}` — explicit argument retained; no counterexample supplied.
  - `{p : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{g : B ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : CategoryTheory.CommSq f i p g}` — explicit proof hypothesis retained; no counterexample supplied.
  - `(d : sq.LiftStruct)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 58–60, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D050 `CategoryTheory.MorphismProperty.WellOrder.restrictedSquare`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D050-S `CommSq (subsetMap a s) (subsetMap φ s) (subsetMap π s) (subsetMap b s) :=`. Complete multiline searches (1): D050-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{S T X Y : J ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y) (a : S ⟶ X) (b : T ⟶ Y) (sq : a ≫ π = φ ≫ b) (s : Set J) : CommSq (subsetMap a s) (subsetMap φ s) (subsetMap π s) (subsetMap b s)` (SHA-256 `98a291b414f719e8ef6adbef4db0bdaa57b63197ce862c40a4b5b59959feeecc`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `(φ : S ⟶ T)` — explicit argument retained; no counterexample supplied.
  - `(π : X ⟶ Y)` — explicit argument retained; no counterexample supplied.
  - `(a : S ⟶ X)` — explicit argument retained; no counterexample supplied.
  - `(b : T ⟶ Y)` — explicit argument retained; no counterexample supplied.
  - `CategoryTheory.CategoryStruct.comp a π = CategoryTheory.CategoryStruct.comp φ b` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 34–38, span 5 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D051 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.compatible_newLift`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D051-S `ToLast.Compatible d.l (fixedCocone X j) (newLift (sq := sq) d hlift)`; D051-G `ToLast.Compatible d.l (fixedCocone X j) (newLift (sq := sq) d hlift)`. Complete multiline searches (3): D051-S, D051-G, D051-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct) (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) : ToLast.Compatible d.l (fixedCocone X j) (newLift (sq := sq) d hlift)` (SHA-256 `d6c0d35b710351d16573d74361827dd043cb0922dae68ea7cee5d60f240a5dc5`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `(d : ⋯.LiftStruct)` — explicit argument retained; no counterexample supplied.
  - `(hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 154–175, span 22 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D052 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.cornerSquare`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D052-S `CommSq (upper (sq := sq) d) (MorphismProperty.relativeLatchingMap ⊤ j φ)`; D052-G `CommSq (upper (sq := sq) d) (MorphismProperty.relativeLatchingMap ⊤ j φ)`; D052-H1 `:= congr_app d.fac_right ((latchingIndexIioEquivalence j).inverse.obj u)`. Complete multiline searches (5): D052-S, D052-G, D052-P, D052-H1-statement-inferred, D052-H1-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct) : CommSq (upper (sq := sq) d) (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j) (b.app j)` (SHA-256 `d348ed57025973a05688d5042c9f35be4fd82e175791cad30c529400f04af28a`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `(d : ⋯.LiftStruct)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 111–131, span 21 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D053 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.corner_newLift`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D053-S `corner_newLift (d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct)`; D053-G `corner_newLift (d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct)`. Complete multiline searches (3): D053-S, D053-G, D053-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct) (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) : MorphismProperty.relativeLatchingMap ⊤ j φ ≫ newLift (sq := sq) d hlift = upper (sq := sq) d` (SHA-256 `0ee40ebccc49c63c6afb149572b4e81956c0867a3f3fdb28437b7f77525a5837`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `(d : ⋯.LiftStruct)` — explicit argument retained; no counterexample supplied.
  - `(hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 140–145, span 6 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D054 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.extend_l_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D054-S `extend_l_app (d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct)`; D054-G `extend_l_app (d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct)`. Complete multiline searches (3): D054-S, D054-G, D054-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct) (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) (k : Set.Iic j) : (LiftOn.extend (sq := sq) d hlift).l.app k = (toLastFixed d.l (newLift (sq := sq) d hlift) (compatible_newLift (sq := sq) d hlift)).app k` (SHA-256 `b92a711b3fad746e4a2c69cc4adae7e2a2305265a2bc3f39ca3bbb736746baf8`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `(d : ⋯.LiftStruct)` — explicit argument retained; no counterexample supplied.
  - `(hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))` — explicit proof hypothesis retained; no counterexample supplied.
  - `(k : ↑(Set.Iic j))` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 204–209, span 6 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D055 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.inl_upper`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D055-S `inl_upper (d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct)`. Complete multiline searches (1): D055-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct) : pushout.inl (MorphismProperty.latchingMap ⊤ S j) (latchingObjMap ⊤ j φ) ≫ upper (sq := sq) d = a.app j` (SHA-256 `bdc9a82960c9c340c928c8af07d81029f1341d287e273facfb2734cad748c84e`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `(d : ⋯.LiftStruct)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 97–101, span 5 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D056 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.inr_upper`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D056-S `upper (sq := sq) d = colimMap (reindex d.l) ≫ MorphismProperty.latchingMap ⊤ X j`. Complete multiline searches (1): D056-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct) : pushout.inr (MorphismProperty.latchingMap ⊤ S j) (latchingObjMap ⊤ j φ) ≫ upper (sq := sq) d = colimMap (reindex d.l) ≫ MorphismProperty.latchingMap ⊤ X j` (SHA-256 `82b64678c608ce1ab3816fd730930ab378a4ec6fc86566e065ae780cfd29b2b3`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `(d : ⋯.LiftStruct)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 104–108, span 5 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D057 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.newLift`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D057-S `newLift (d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct)`. Complete multiline searches (1): D057-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct) (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) : T.obj j ⟶ X.obj j` (SHA-256 `1a4e4727618e54a1a780c4ef8f7758fa7486b0d7f76ef854e4778107a4cddfbd`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `⋯.LiftStruct` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j)` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 134–138, span 5 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D058 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.newLift_fac_right`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D058-S `newLift_fac_right (d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct)`. Complete multiline searches (1): D058-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct) (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) : newLift (sq := sq) d hlift ≫ π.app j = b.app j` (SHA-256 `66824b90de52f8cce2fdafea05224747ab7461eccc22e111e85be39e10e219ac`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `(d : ⋯.LiftStruct)` — explicit argument retained; no counterexample supplied.
  - `(hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 147–151, span 5 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D059 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.reindex`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D059-S `reindex {S T : J ⥤ C} (τ : subsetDiagram S (Set.Iio j) ⟶ subsetDiagram T (Set.Iio j)) :`. Complete multiline searches (1): D059-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{S T : J ⥤ C} (τ : subsetDiagram S (Set.Iio j) ⟶ subsetDiagram T (Set.Iio j)) : latchingDiagram (⊤ : MorphismProperty J) j ⋙ S ⟶ latchingDiagram (⊤ : MorphismProperty J) j ⋙ T` (SHA-256 `8a445fd83442c15a646a491af6fab668536d355758fa80a716b28c50e7fd82b6`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{S T : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `(subsetDiagram S (Set.Iio j) ⟶ subsetDiagram T (Set.Iio j))` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 66–70, span 5 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D060 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.upper`

Module: `AlgebraicTopology/Reedy/WellOrder/Lifting`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D060-S `:= congr_app d.fac_left ((latchingIndexIioEquivalence j).inverse.obj u)`; D060-G `:= congr_app d.fac_left ((latchingIndexIioEquivalence j).inverse.obj u)`. Complete multiline searches (5): D060-S, D060-G, D060-P, D060-H1-statement-inferred, D060-H1-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct) : relativeLatchingObj (⊤ : MorphismProperty J) j φ ⟶ X.obj j` (SHA-256 `bf80b9b39a14cd6c5281595b358ab24d2badb573cc5d2cb2de915819c84ee804`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `⋯.LiftStruct` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Lifting-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 79–94, span 16 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D061 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.compareObj`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D061-S `(stage F x k₂).mid.obj ⟨F.obj k₁, leOfHom (F.map (homOfLE h))⟩`; D061-G `(stage F x k₂).mid.obj ⟨F.obj k₁, leOfHom (F.map (homOfLE h))⟩`; D061-H1 `:= x.property (homOfLE h).op`. Complete multiline searches (5): D061-S, D061-G, D061-P, D061-H1-statement-inferred, D061-H1-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K : Type*} [Preorder K] (F : K ⥤ J) (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ : K} (h : k₁ ≤ k₂) : (stage F x k₁).mid.obj ⟨F.obj k₁, le_rfl⟩ = (stage F x k₂).mid.obj ⟨F.obj k₁, leOfHom (F.map (homOfLE h))⟩` (SHA-256 `4fa21b0d731e4b4c772ab031dd60a1b3beab6e6adabdfc933096f11701d0a4a2`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{K : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `(F : CategoryTheory.Functor K J)` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(F.op.comp (CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf φ)).sections)` — explicit argument retained; no counterexample supplied.
  - `{k₁ k₂ : K}` — explicit argument retained; no counterexample supplied.
  - `(h : k₁ ≤ k₂)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 288–293, span 6 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D062 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.congr_ι_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D062-S `congr_ι_app {s : Set J} {d d' : Factorisation (subsetMap φ s)}`. Complete multiline searches (1): D062-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{s : Set J} {d d' : Factorisation (subsetMap φ s)} (h : d = d') (a : s) : d.ι.app a = d'.ι.app a ≫ eqToHom (by rw [h])` (SHA-256 `d3dbf11a31b0190138a8e194e92a22f069354c0679841da95ab94db4fac47e99`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{s : Set J}` — explicit argument retained; no counterexample supplied.
  - `{d d' : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ s)}` — explicit argument retained; no counterexample supplied.
  - `(h : d = d')` — explicit proof hypothesis retained; no counterexample supplied.
  - `(a : ↑s)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 296–299, span 4 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D063 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.congr_π_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D063-S `congr_π_app {s : Set J} {d d' : Factorisation (subsetMap φ s)}`. Complete multiline searches (1): D063-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{s : Set J} {d d' : Factorisation (subsetMap φ s)} (h : d = d') (a : s) : d.π.app a = eqToHom (by rw [h]) ≫ d'.π.app a` (SHA-256 `8939801a8e9428b7bb37c7522a12d271caf9eac35165c01bbd72711ae2b08a35`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{s : Set J}` — explicit argument retained; no counterexample supplied.
  - `{d d' : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ s)}` — explicit argument retained; no counterexample supplied.
  - `(h : d = d')` — explicit proof hypothesis retained; no counterexample supplied.
  - `(a : ↑s)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 302–305, span 4 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D064 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.glue`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D064-S `glue {K : Type*} [Preorder K] (F : K ⥤ J)`; D064-G `glue {K : Type*} [Preorder K] (F : K ⥤ J)`; D064-H1 `: (F ⋙ X).map f = (subsetDiagram X (Set.Iic (F.obj k₂))).map`; D064-H2 `: (F ⋙ Y).map f = (subsetDiagram Y (Set.Iic (F.obj k₂))).map`. Complete multiline searches (6): D064-S, D064-G, D064-H1-statement, D064-H1-proof-term, D064-H2-statement, D064-H2-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K : Type*} [Preorder K] (F : K ⥤ J) (x : (F.op ⋙ factorizationPresheaf φ).sections) : Factorisation (Functor.whiskerLeft F φ)` (SHA-256 `7112901488070181be8510b5922607f1fc84fa73d77ad0348795d64d905b542e`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{K : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `(F : CategoryTheory.Functor K J)` — explicit argument retained; no counterexample supplied.
  - `↑(F.op.comp (CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf φ)).sections` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 376–408, span 33 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D065 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.glueMid`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D065-S `glueMid {K : Type*} [Preorder K] (F : K ⥤ J)`; D065-G `glueMid {K : Type*} [Preorder K] (F : K ⥤ J)`; D065-H1 `:= (stage F x k₃).mid.map_comp`. Complete multiline searches (4): D065-S, D065-G, D065-H1-statement-inferred, D065-H1-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K : Type*} [Preorder K] (F : K ⥤ J) (x : (F.op ⋙ factorizationPresheaf φ).sections) : K ⥤ C` (SHA-256 `8ba43d2dfffe2a8a0b8cf8794f4efd8592547e17a1cf120c4c4e653a02dd7b16`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{K : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `(F : CategoryTheory.Functor K J)` — explicit argument retained; no counterexample supplied.
  - `↑(F.op.comp (CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf φ)).sections` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 346–364, span 19 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D066 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.glue_mid_map`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D066-S `(⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩) :=`; D066-G `(⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩) :=`. Complete multiline searches (3): D066-S, D066-G, D066-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K : Type*} [Preorder K] (F : K ⥤ J) (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ : K} (f : k₁ ⟶ k₂) : (glue F x).mid.map f = eqToHom (compareObj F x (leOfHom f)) ≫ (stage F x k₂).mid.map (homOfLE (leOfHom (F.map f)) : (⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩)` (SHA-256 `e85a85c6b8e730460c9e149ef10413497e84ba8cb798f693638fec1c95cf1a50`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{K : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `(F : CategoryTheory.Functor K J)` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(F.op.comp (CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf φ)).sections)` — explicit argument retained; no counterexample supplied.
  - `{k₁ k₂ : K}` — explicit argument retained; no counterexample supplied.
  - `(f : k₁ ⟶ k₂)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 417–422, span 6 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D067 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.glue_mid_obj`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D067-S `glue_mid_obj {K : Type*} [Preorder K] (F : K ⥤ J)`. Complete multiline searches (1): D067-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K : Type*} [Preorder K] (F : K ⥤ J) (x : (F.op ⋙ factorizationPresheaf φ).sections) (k : K) : (glue F x).mid.obj k = (stage F x k).mid.obj ⟨F.obj k, le_rfl⟩` (SHA-256 `e5edc10ff299dfd82e42bd7b90bdcf14d7f8917633549dc740da2c58b5325940`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{K : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `(F : CategoryTheory.Functor K J)` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(F.op.comp (CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf φ)).sections)` — explicit argument retained; no counterexample supplied.
  - `(k : K)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 412–414, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D068 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.glue_ι_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D068-S `glue_ι_app {K : Type*} [Preorder K] (F : K ⥤ J)`. Complete multiline searches (1): D068-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K : Type*} [Preorder K] (F : K ⥤ J) (x : (F.op ⋙ factorizationPresheaf φ).sections) (k : K) : (glue F x).ι.app k = (stage F x k).ι.app ⟨F.obj k, le_rfl⟩` (SHA-256 `ebfc0180e3b631c25bb107fdeb4a97b07090f3209c8305a3a029deca0ad10031`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{K : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `(F : CategoryTheory.Functor K J)` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(F.op.comp (CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf φ)).sections)` — explicit argument retained; no counterexample supplied.
  - `(k : K)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 426–428, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D069 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.glue_π_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D069-S `glue_π_app {K : Type*} [Preorder K] (F : K ⥤ J)`. Complete multiline searches (1): D069-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K : Type*} [Preorder K] (F : K ⥤ J) (x : (F.op ⋙ factorizationPresheaf φ).sections) (k : K) : (glue F x).π.app k = (stage F x k).π.app ⟨F.obj k, le_rfl⟩` (SHA-256 `0c34064da04f5f1c4c9ddcfee5b31a3d17f3592164923eb8cb8ed7143da15c3d`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{K : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `(F : CategoryTheory.Functor K J)` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(F.op.comp (CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf φ)).sections)` — explicit argument retained; no counterexample supplied.
  - `(k : K)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 432–434, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D070 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrict_glue`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D070-S `restrict (iicToIio hi).monotone.functor (glue (Set.Iio j).subtypeVal_monotone.functor x) =`; D070-G `restrict (iicToIio hi).monotone.functor (glue (Set.Iio j).subtypeVal_monotone.functor x) =`; D070-H1 `:= restrict_glue_mid x hi`. Complete multiline searches (5): D070-S, D070-G, D070-P, D070-H1-statement-inferred, D070-H1-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{j : J} (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙ factorizationPresheaf φ).sections) {i : J} (hi : i < j) : restrict (iicToIio hi).monotone.functor (glue (Set.Iio j).subtypeVal_monotone.functor x) = x.val (Opposite.op ⟨i, hi⟩)` (SHA-256 `a843bbee0a945ddca168b11d2d0ac58a8d6b8280a064d5c62a372c553c12bc58`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(⋯.functor.op.comp (CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf φ)).sections)` — explicit argument retained; no counterexample supplied.
  - `{i : J}` — explicit argument retained; no counterexample supplied.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 467–495, span 29 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D071 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.stage`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D071-S `stage {K : Type*} [Preorder K] (F : K ⥤ J)`. Complete multiline searches (1): D071-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K : Type*} [Preorder K] (F : K ⥤ J) (x : (F.op ⋙ factorizationPresheaf φ).sections) (k : K)` (SHA-256 `97c59cd7f0b1274c66e5417df3e08a2486f9d73cdd7f76cc406a08387baa3ac6`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{K : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `(F : CategoryTheory.Functor K J)` — explicit argument retained; no counterexample supplied.
  - `↑(F.op.comp (CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf φ)).sections` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `(k : K)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 284–285, span 2 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D072 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.hasLiftingProperty_of_reedyLeft`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D072-S `hasLiftingProperty_of_reedyLeft [WellFoundedLT J] : HasLiftingProperty φ π`; D072-G `hasLiftingProperty_of_reedyLeft [WellFoundedLT J] : HasLiftingProperty φ π`. Complete multiline searches (3): D072-S, D072-G, D072-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[WellFoundedLT J] : HasLiftingProperty φ π` (SHA-256 `12ac465923c06aafd822234e1bd6b7c10168526c129cbe93cdf6b9b42ee55f7f`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I K : CategoryTheory.MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `⊤.reedyLeft I φ` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `(∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'), I i → K p → CategoryTheory.HasLiftingProperty i p)` — explicit argument retained; no counterexample supplied.
  - `K.functorCategory J π` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 222–242, span 21 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D073 `CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D073-S `factorizationPresheaf {X Y : J ⥤ C} (φ : X ⟶ Y) : Jᵒᵖ ⥤ Type (max (max u v) w) where`; D073-G `factorizationPresheaf {X Y : J ⥤ C} (φ : X ⟶ Y) : Jᵒᵖ ⥤ Type (max (max u v) w) where`. Complete multiline searches (2): D073-S, D073-G; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{X Y : J ⥤ C} (φ : X ⟶ Y) : Jᵒᵖ ⥤ Type (max (max u v) w)` (SHA-256 `38614719b6ee586d0bb729295a94376a4e49a63ff3a36d15c645049eeb60f0be`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `(X ⟶ Y)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 255–272, span 18 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D074 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.glueMid_map`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D074-S `(⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩) :=`; D074-G `(⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩) :=`. Complete multiline searches (3): D074-S, D074-G, D074-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K : Type*} [Preorder K] (F : K ⥤ J) (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ : K} (f : k₁ ⟶ k₂) : (glueMid F x).map f = eqToHom (compareObj F x (leOfHom f)) ≫ (stage F x k₂).mid.map (homOfLE (leOfHom (F.map f)) : (⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩)` (SHA-256 `7b089fb679217509f7810103be7252b9c866b99e802b7d0e7ec23aee1ae6a66c`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{K : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `(F : K ⥤ J)` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(F.op ⋙ factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
  - `{k₁ k₂ : K}` — explicit argument retained; no counterexample supplied.
  - `(f : k₁ ⟶ k₂)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 366–372, span 7 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D075 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrict_glue_mid`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D075-S `(glue (Set.Iio j).subtypeVal_monotone.functor x)).mid =`; D075-G `(glue (Set.Iio j).subtypeVal_monotone.functor x)).mid =`. Complete multiline searches (3): D075-S, D075-G, D075-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{j : J} (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙ factorizationPresheaf φ).sections) {i : J} (hi : i < j) : (restrict (iicToIio hi).monotone.functor (glue (Set.Iio j).subtypeVal_monotone.functor x)).mid = (stage (Set.Iio j).subtypeVal_monotone.functor x ⟨i, hi⟩).mid` (SHA-256 `f65411ac74711c754c9dc8d3def062b7b4df3a6db0bbd21cc59a490c06fb9974`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(⋯.functor.op ⋙ factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
  - `{i : J}` — explicit argument retained; no counterexample supplied.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 437–464, span 28 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D076 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.stage_mid_map_to_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D076-S `Set.Iic (F.obj k₃)) ⟶ ⟨F.obj k₂, leOfHom (F.map (homOfLE h₂₃))⟩) ≫`; D076-G `Set.Iic (F.obj k₃)) ⟶ ⟨F.obj k₂, leOfHom (F.map (homOfLE h₂₃))⟩) ≫`; D076-H1 `:= x.property (homOfLE h₂₃).op`. Complete multiline searches (5): D076-S, D076-G, D076-P, D076-H1-statement-inferred, D076-H1-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K : Type*} [Preorder K] (F : K ⥤ J) (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ k₃ : K} (h₁₂ : k₁ ≤ k₂) (h₂₃ : k₂ ≤ k₃) : (stage F x k₂).mid.map (homOfLE (leOfHom (F.map (homOfLE h₁₂))) : (⟨F.obj k₁, leOfHom (F.map (homOfLE h₁₂))⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩) = eqToHom (compareObj F x h₁₂).symm ≫ eqToHom (compareObj F x (h₁₂.trans h₂₃)) ≫ (stage F x k₃).mid.map (homOfLE (leOfHom (F.map (homOfLE h₁₂))) : (⟨F.obj k₁, leOfHom (F.map (homOfLE (h₁₂.trans h₂₃)))⟩ : Set.Iic (F.obj k₃)) ⟶ ⟨F.obj k₂, leOfHom (F.map (homOfLE h₂₃))⟩) ≫ eqToHom (compareObj F x h₂₃).symm` (SHA-256 `b7dccc97ecaae5294412afca2bbde870294f402ae97b2170125546f3a836b2ce`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{K : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `(F : K ⥤ J)` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(F.op ⋙ factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
  - `{k₁ k₂ k₃ : K}` — explicit argument retained; no counterexample supplied.
  - `(h₁₂ : k₁ ≤ k₂)` — explicit argument retained; no counterexample supplied.
  - `(h₂₃ : k₂ ≤ k₃)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 307–322, span 16 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D077 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.stage_ι_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D077-S `eqToHom (compareObj F x h).symm`; D077-G `eqToHom (compareObj F x h).symm`; D077-H1 `:= x.property (homOfLE h).op`; D077-H2 `:= congr_ι_app hx ⟨F.obj k₁, le_rfl⟩`. Complete multiline searches (7): D077-S, D077-G, D077-P, D077-H1-statement-inferred, D077-H1-proof-term, D077-H2-statement-inferred, D077-H2-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K : Type*} [Preorder K] (F : K ⥤ J) (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ : K} (h : k₁ ≤ k₂) : (stage F x k₁).ι.app ⟨F.obj k₁, le_rfl⟩ = (stage F x k₂).ι.app ⟨F.obj k₁, leOfHom (F.map (homOfLE h))⟩ ≫ eqToHom (compareObj F x h).symm` (SHA-256 `8bec49e696ff4e958d50d29d4a49ffc67804211dc174ba67fb8cbb7d993c3eb6`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{K : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `(F : K ⥤ J)` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(F.op ⋙ factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
  - `{k₁ k₂ : K}` — explicit argument retained; no counterexample supplied.
  - `(h : k₁ ≤ k₂)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 324–332, span 9 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D078 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.stage_π_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D078-S `(stage F x k₂).π.app ⟨F.obj k₁, leOfHom (F.map (homOfLE h))⟩`; D078-G `(stage F x k₂).π.app ⟨F.obj k₁, leOfHom (F.map (homOfLE h))⟩`; D078-H1 `:= x.property (homOfLE h).op`; D078-H2 `:= congr_π_app hx ⟨F.obj k₁, le_rfl⟩`. Complete multiline searches (7): D078-S, D078-G, D078-P, D078-H1-statement-inferred, D078-H1-proof-term, D078-H2-statement-inferred, D078-H2-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K : Type*} [Preorder K] (F : K ⥤ J) (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ : K} (h : k₁ ≤ k₂) : (stage F x k₁).π.app ⟨F.obj k₁, le_rfl⟩ = eqToHom (compareObj F x h) ≫ (stage F x k₂).π.app ⟨F.obj k₁, leOfHom (F.map (homOfLE h))⟩` (SHA-256 `927311992783e39bbf81b24963233e737ef91987ae073485edc3b4e4c7b8a6f5`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{K : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `(F : K ⥤ J)` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(F.op ⋙ factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
  - `{k₁ k₂ : K}` — explicit argument retained; no counterexample supplied.
  - `(h : k₁ ≤ k₂)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 334–342, span 9 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D079 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.empty`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D079-S `(restrictedSquare φ π a b sq (Set.Iio (⊥ : J))).LiftStruct where`; D079-G `(restrictedSquare φ π a b sq (Set.Iio (⊥ : J))).LiftStruct where`. Complete multiline searches (2): D079-S, D079-G; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[OrderBot J] : (restrictedSquare φ π a b sq (Set.Iio (⊥ : J))).LiftStruct` (SHA-256 `acb451c158ccb5c4b636db61643036e5310475891e9d827e2ceeb56ba29e3a67`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `[inst_2 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 41–51, span 11 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D080 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.glue`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D080-S `(((Functor.whiskeringLeft K J C).obj F).map_commSq (CommSq.mk sq)).LiftStruct where`; D080-G `(((Functor.whiskeringLeft K J C).obj F).map_commSq (CommSq.mk sq)).LiftStruct where`. Complete multiline searches (2): D080-S, D080-G; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K : Type*} [Preorder K] (F : K ⥤ J) (x : (F.op ⋙ liftPresheaf φ π a b sq).sections) : (((Functor.whiskeringLeft K J C).obj F).map_commSq (CommSq.mk sq)).LiftStruct` (SHA-256 `03a431456eeb3bc509515333a1e3da9f4510fbbe4c732e8ad8a60a67371201f5`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{K : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `(F : K ⥤ J)` — explicit argument retained; no counterexample supplied.
  - `↑(F.op ⋙ liftPresheaf φ π a b sq).sections` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 95–106, span 12 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D081 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.glueL`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D081-S `glueL {K : Type*} [Preorder K] (F : K ⥤ J)`; D081-G `glueL {K : Type*} [Preorder K] (F : K ⥤ J)`; D081-H1 `:= x.property (homOfLE (leOfHom f)).op`; D081-H2 `:= congr_app (congrArg CommSq.LiftStruct.l hx) ⟨F.obj k₁, le_rfl⟩`; D081-H3 `(⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩) :=`. Complete multiline searches (8): D081-S, D081-G, D081-H1-statement-inferred, D081-H1-proof-term, D081-H2-statement-inferred, D081-H2-proof-term, D081-H3-statement, D081-H3-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K : Type*} [Preorder K] (F : K ⥤ J) (x : (F.op ⋙ liftPresheaf φ π a b sq).sections) : F ⋙ T ⟶ F ⋙ X` (SHA-256 `1462f89aeeb0fe2c9ba9f77c04e7266398d4d55a5576c37302f5fde1cead1867`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{K : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `(F : K ⥤ J)` — explicit argument retained; no counterexample supplied.
  - `↑(F.op ⋙ liftPresheaf φ π a b sq).sections` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 79–92, span 14 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D082 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.glue_l_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D082-S `glue_l_app {K : Type*} [Preorder K] (F : K ⥤ J)`. Complete multiline searches (1): D082-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K : Type*} [Preorder K] (F : K ⥤ J) (x : (F.op ⋙ liftPresheaf φ π a b sq).sections) (k : K) : (glue F x).l.app k = (x.val (Opposite.op k)).l.app ⟨F.obj k, le_rfl⟩` (SHA-256 `edd774a8ec738d58f2266ac2e004de67346d4cbdedc9e238dd9995fbed641c30`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{K : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `(F : K ⥤ J)` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(F.op ⋙ liftPresheaf φ π a b sq).sections)` — explicit argument retained; no counterexample supplied.
  - `(k : K)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 109–111, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D083 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.hasLiftingProperty_of_reedyLeft_nonempty`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D083-S `hasLiftingProperty_of_reedyLeft_nonempty [OrderBot J] [SuccOrder J]`; D083-G `hasLiftingProperty_of_reedyLeft_nonempty [OrderBot J] [SuccOrder J]`. Complete multiline searches (3): D083-S, D083-G, D083-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[OrderBot J] [SuccOrder J] [WellFoundedLT J] : HasLiftingProperty φ π` (SHA-256 `13953c210b6e315ed23eba1d196a19330c6d34ddd4a3fe00e4650910fa2c6366`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I K : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `⊤.reedyLeft I φ` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `(∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'), I i → K p → HasLiftingProperty i p)` — explicit argument retained; no counterexample supplied.
  - `K.functorCategory J π` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 212–218, span 7 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D084 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.hasLiftingProperty_relativeLatchingMap`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D084-S `HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j) :=`. Complete multiline searches (1): D084-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(j : J) : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)` (SHA-256 `2e4fe2d295961b7c6732805c4e108fc15ed9284006987d9c24ddf1fc4e1cba3b`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I K : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `⊤.reedyLeft I φ` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `(∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'), I i → K p → HasLiftingProperty i p)` — explicit argument retained; no counterexample supplied.
  - `K.functorCategory J π` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 167–169, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D085 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.inductionData`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D085-S `(liftPresheaf φ π a b sq).WellOrderInductionData where`; D085-G `(liftPresheaf φ π a b sq).WellOrderInductionData where`. Complete multiline searches (2): D085-S, D085-G; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[SuccOrder J] : (liftPresheaf φ π a b sq).WellOrderInductionData` (SHA-256 `ca6b788e26ff723ba0fa5b09f59f8e447f6338713448295bacf84c50ebbc1555`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{I K : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `⊤.reedyLeft I φ` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `(∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'), I i → K p → HasLiftingProperty i p)` — explicit argument retained; no counterexample supplied.
  - `K.functorCategory J π` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `[inst_4 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 177–208, span 32 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D086 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.initial`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D086-S `extend (sq := sq) (empty (sq := sq)) (hasLiftingProperty_relativeLatchingMap hφ hlift hπ _)`. Complete multiline searches (1): D086-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[OrderBot J] : (restrictedSquare φ π a b sq (Set.Iic (⊥ : J))).LiftStruct` (SHA-256 `e7a9f14c53ec07d0aa4edf59ea66c5b465d31cccde20b102201bb17798763fbe`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{I K : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `⊤.reedyLeft I φ` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `(∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'), I i → K p → HasLiftingProperty i p)` — explicit argument retained; no counterexample supplied.
  - `K.functorCategory J π` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `[inst_4 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 172–174, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D087 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.restrict_extend`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D087-S `restrict ((Functor.whiskeringLeft (Set.Iic i) (Set.Iio j) C).obj`; D087-G `restrict ((Functor.whiskeringLeft (Set.Iic i) (Set.Iio j) C).obj`. Complete multiline searches (3): D087-S, D087-G, D087-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{j : J} (d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct) [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ S)] [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ T)] [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)] [HasPushouts C] (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) {i : J} (h : i < j) : restrict ((Functor.whiskeringLeft (Set.Iic i) (Set.Iic j) C).obj (Set.initialSegIicIicOfLE h.le).monotone.functor) (extend (sq := sq) d hlift) = restrict ((Functor.whiskeringLeft (Set.Iic i) (Set.Iio j) C).obj (iicToIio h).monotone.functor) d` (SHA-256 `16d502b6137b8b8f024195c4b695a963ff55010cae8eb8b9b2fd2f2f6aa639e5`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `(d : ⋯.LiftStruct)` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : HasColimit (⊤.latchingDiagram j ⋙ S)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasColimit (⊤.latchingDiagram j ⋙ T)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : HasColimit (⊤.latchingDiagram j ⋙ X)]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))` — explicit proof hypothesis retained; no counterexample supplied.
  - `{i : J}` — explicit argument retained; no counterexample supplied.
  - `(h : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 114–133, span 20 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D088 `CategoryTheory.MorphismProperty.WellOrder.LiftOn.restrict_glue`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D088-S `(iicToIio hi).monotone.functor) (glue (Set.Iio j).subtypeVal_monotone.functor x) =`; D088-G `(iicToIio hi).monotone.functor) (glue (Set.Iio j).subtypeVal_monotone.functor x) =`; D088-H1 `: k ≤ i := hk`; D088-H2 `:= x.property (homOfLE hki :`; D088-H3 `:= congr_app (congrArg CommSq.LiftStruct.l hx) ⟨k, le_rfl⟩`. Complete multiline searches (9): D088-S, D088-G, D088-P, D088-H1-statement, D088-H1-proof-term, D088-H2-statement-inferred, D088-H2-proof-term, D088-H3-statement-inferred, D088-H3-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{j : J} (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙ liftPresheaf φ π a b sq).sections) {i : J} (hi : i < j) : restrict ((Functor.whiskeringLeft (Set.Iic i) (Set.Iio j) C).obj (iicToIio hi).monotone.functor) (glue (Set.Iio j).subtypeVal_monotone.functor x) = x.val (Opposite.op ⟨i, hi⟩)` (SHA-256 `d3e157bb34255c9e5202509daeb4053f1fce51d4b12b09340440f81bb54a9ae8`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : S ⟶ T}` — explicit argument retained; no counterexample supplied.
  - `{π : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{a : S ⟶ X}` — explicit argument retained; no counterexample supplied.
  - `{b : T ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{sq : a ≫ π = φ ≫ b}` — explicit proof hypothesis retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(⋯.functor.op ⋙ liftPresheaf φ π a b sq).sections)` — explicit argument retained; no counterexample supplied.
  - `{i : J}` — explicit argument retained; no counterexample supplied.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 136–149, span 14 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D089 `CategoryTheory.MorphismProperty.WellOrder.liftPresheaf`

Module: `AlgebraicTopology/Reedy/WellOrder/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D089-S `liftPresheaf {S T X Y : J ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y) (a : S ⟶ X) (b : T ⟶ Y)`; D089-G `liftPresheaf {S T X Y : J ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y) (a : S ⟶ X) (b : T ⟶ Y)`. Complete multiline searches (2): D089-S, D089-G; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{S T X Y : J ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y) (a : S ⟶ X) (b : T ⟶ Y) (sq : a ≫ π = φ ≫ b) : Jᵒᵖ ⥤ Type (max v w)` (SHA-256 `fc292ddea610f94e741d3a93493467916a9da3ea9ad48ff60f9910f7a8d86968`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{S T X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `(φ : S ⟶ T)` — explicit argument retained; no counterexample supplied.
  - `(π : X ⟶ Y)` — explicit argument retained; no counterexample supplied.
  - `(a : S ⟶ X)` — explicit argument retained; no counterexample supplied.
  - `(b : T ⟶ Y)` — explicit argument retained; no counterexample supplied.
  - `a ≫ π = φ ≫ b` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 57–71, span 15 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D090 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.corner`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D090-S `relativeLatchingObj (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ (topI d) ⟶`. Complete multiline searches (1): D090-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) : relativeLatchingObj (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ (topI d) ⟶ (ofCocone (targetCocone d)).obj ⟨j, le_rfl⟩` (SHA-256 `16641b7bebb4bd281d0181e4bb78beee3c9e0f6675c96075d27dfc74b7589847`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(d : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 141–145, span 5 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D091 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.ext`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D091-S `ext {d d' : Factorisation (subsetMap φ s)} (hmid : d.mid = d'.mid)`; D091-G `ext {d d' : Factorisation (subsetMap φ s)} (hmid : d.mid = d'.mid)`. Complete multiline searches (3): D091-S, D091-G, D091-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{d d' : Factorisation (subsetMap φ s)} (hmid : d.mid = d'.mid) (hι : d.ι ≍ d'.ι) (hπ : d.π ≍ d'.π) : d = d'` (SHA-256 `32a9c74d4709d393aeda029506e960010da9e5e9521a99b0e96953af53a0440e`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{s : Set J}` — explicit argument retained; no counterexample supplied.
  - `{d d' : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ s)}` — explicit argument retained; no counterexample supplied.
  - `d.mid = d'.mid` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `d.ι ≍ d'.ι` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `d.π ≍ d'.π` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 54–66, span 13 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D092 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.extend`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D092-S `extend (d : Factorisation (subsetMap φ (Set.Iio j)))`; D092-G `extend (d : Factorisation (subsetMap φ (Set.Iio j)))`. Complete multiline searches (2): D092-S, D092-G; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) (hf : MapFactorizationData I J' (corner d)) : Factorisation (subsetMap φ (Set.Iic j))` (SHA-256 `574cadec02ae8fd805fc026e49be2eca7d9d4da7abbb1e882a6c1614522e3d52`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
  - `I.MapFactorizationData J' (CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.corner d)` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 336–377, span 42 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D093 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.extendI`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D093-S `extendI (d : Factorisation (subsetMap φ (Set.Iio j)))`; D093-G `extendI (d : Factorisation (subsetMap φ (Set.Iio j)))`. Complete multiline searches (3): D093-S, D093-G, D093-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) (hf : MapFactorizationData I J' (corner d))` (SHA-256 `1307bfc76fa178d51fcb9f7b1a722d162e43fc5da39c3d7b40a6293823b2179f`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
  - `(hf : I.MapFactorizationData J' (CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.corner d))` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 292–297, span 6 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D094 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.extendI_app_of_lt`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D094-S `extendI_app_of_lt (d : Factorisation (subsetMap φ (Set.Iio j)))`. Complete multiline searches (1): D094-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) (hf : MapFactorizationData I J' (corner d)) (s : J) (hs : s < j) : (extendI d hf).app ⟨s, hs.le⟩ = d.ι.app ⟨s, hs⟩ ≫ (ofCoconeObjIso (newCocone d hf) s hs).inv` (SHA-256 `5d5644a0bf792986d7d0128862ae938dc9c8514e659c98cf64c2c8a224bd8ce9`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
  - `(hf : I.MapFactorizationData J' (CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.corner d))` — explicit proof hypothesis retained; no counterexample supplied.
  - `(s : J)` — explicit argument retained; no counterexample supplied.
  - `(hs : s < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 306–310, span 5 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D095 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.extendI_app_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D095-S `extendI_app_top (d : Factorisation (subsetMap φ (Set.Iio j)))`; D095-G `extendI_app_top (d : Factorisation (subsetMap φ (Set.Iio j)))`. Complete multiline searches (3): D095-S, D095-G, D095-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) (hf : MapFactorizationData I J' (corner d)) : (extendI d hf).app ⟨j, by simp⟩ = (pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j)) (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i) ≫ (ofCoconeObjIsoPt (newCocone d hf)).inv` (SHA-256 `b3a2f9d7d6dde6f6dcc4b6ae714021196b67c80e2215350ca7447364bc8ade35`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
  - `(hf : I.MapFactorizationData J' (CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.corner d))` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 320–326, span 7 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D096 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.extendP`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D096-S `extendP (d : Factorisation (subsetMap φ (Set.Iio j)))`. Complete multiline searches (1): D096-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) (hf : MapFactorizationData I J' (corner d))` (SHA-256 `1307bfc76fa178d51fcb9f7b1a722d162e43fc5da39c3d7b40a6293823b2179f`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
  - `(hf : I.MapFactorizationData J' (CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.corner d))` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 300–303, span 4 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D097 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.extendP_app_of_lt`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D097-S `(extendP d hf).app ⟨s, hs.le⟩ = (ofCoconeObjIso (newCocone d hf) s hs).hom ≫`. Complete multiline searches (1): D097-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) (hf : MapFactorizationData I J' (corner d)) (s : J) (hs : s < j) : (extendP d hf).app ⟨s, hs.le⟩ = (ofCoconeObjIso (newCocone d hf) s hs).hom ≫ d.π.app ⟨s, hs⟩` (SHA-256 `dc74f0f7521da4b57ad6013c2bd37efafda409b8a09f974af66928529ffb937e`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
  - `(hf : I.MapFactorizationData J' (CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.corner d))` — explicit proof hypothesis retained; no counterexample supplied.
  - `(s : J)` — explicit argument retained; no counterexample supplied.
  - `(hs : s < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 313–317, span 5 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D098 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.extendP_app_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D098-S `(extendP d hf).app ⟨j, by simp⟩ = (ofCoconeObjIsoPt (newCocone d hf)).hom ≫`. Complete multiline searches (1): D098-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) (hf : MapFactorizationData I J' (corner d)) : (extendP d hf).app ⟨j, by simp⟩ = (ofCoconeObjIsoPt (newCocone d hf)).hom ≫ (hf.p ≫ (ofCoconeObjIsoPt (targetCocone d)).hom)` (SHA-256 `8d96a15dba5dd2021f12422f06b0c1d529f428ebf077434f3ca1daf447d9c8bd`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
  - `(hf : I.MapFactorizationData J' (CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.corner d))` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 329–333, span 5 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D099 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.fac_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D099-S `d.ι.app a ≫ d.π.app a = φ.app a.val`. Complete multiline searches (1): D099-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ s)) (a : s) : d.ι.app a ≫ d.π.app a = φ.app a.val` (SHA-256 `8abf263b913406cb9b51885f61738a4e2080b9079110d19b0f884c20e03620e4`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{s : Set J}` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ s))` — explicit argument retained; no counterexample supplied.
  - `(a : ↑s)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 100–102, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D100 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.newCocone`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D100-S `newCocone (d : Factorisation (subsetMap φ (Set.Iio j)))`; D100-G `newCocone (d : Factorisation (subsetMap φ (Set.Iio j)))`; D100-H1 `:= colimit.w_assoc (latchingDiagram (⊤ : MorphismProperty (Set.Iic j))`; D100-H2 `:= congrArg (fun q ↦ (ofCoconeObjIso (targetCocone d)`; D100-H3 `: (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙`. Complete multiline searches (8): D100-S, D100-G, D100-H1-statement-inferred, D100-H1-proof-term, D100-H2-statement-inferred, D100-H2-proof-term, D100-H3-statement, D100-H3-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) (hf : MapFactorizationData I J' (corner d)) : Cocone d.mid` (SHA-256 `a0dfac6080bdc0b3e181214582cd44bf39dc8dcb894bb15a81e7d42330ee6322`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
  - `I.MapFactorizationData J' (CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.corner d)` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 167–198, span 32 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D101 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.newCocone_ι_app_heq`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D101-S `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj s) ≫`; D101-G `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj s) ≫`; D101-H1 `: iicTopIioEquiv j ⟨s.val.val, s.property⟩ = s`; D101-H2 `:= colimit.eqToHom_comp_ι_assoc`. Complete multiline searches (7): D101-S, D101-G, D101-P, D101-H1-statement, D101-H1-proof-term, D101-H2-statement-inferred, D101-H2-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) (hf : MapFactorizationData I J' (corner d)) (s : Set.Iio (⟨j, le_rfl⟩ : Set.Iic j)) : ((colimit.ι (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙ ofCocone (targetCocone d)) ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj s) ≫ pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j)) (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d))) ≫ hf.i) ≍ (newCocone d hf).ι.app ⟨s.val.val, s.property⟩` (SHA-256 `a5f9a853ea89177cef1b789657335b1510f01fa79a70301befd9b9e25b70f20c`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
  - `(hf : I.MapFactorizationData J' (CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.corner d))` — explicit proof hypothesis retained; no counterexample supplied.
  - `(s : ↑(Set.Iio ⟨j, ⋯⟩))` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 201–224, span 24 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D102 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrict`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D102-S `{X Y : J' ⥤ C'} {f : X ⟶ Y} (F : K ⥤ J') (d : Factorisation f) :`; D102-G `{X Y : J' ⥤ C'} {f : X ⟶ Y} (F : K ⥤ J') (d : Factorisation f) :`; D102-H1 `:= congrArg (Functor.whiskerLeft F) d.ι_π`. Complete multiline searches (4): D102-S, D102-G, D102-H1-statement-inferred, D102-H1-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K J' C' : Type*} [Preorder K] [Preorder J'] [Category* C'] {X Y : J' ⥤ C'} {f : X ⟶ Y} (F : K ⥤ J') (d : Factorisation f) : Factorisation (Functor.whiskerLeft F f)` (SHA-256 `693491da9d84bec2133b2b70f51b5b427082b268348c628a9c9e592465e7389f`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{K : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `{J' : Type u_2}` — explicit argument retained; no counterexample supplied.
  - `{C' : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : Preorder J']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : CategoryTheory.Category.{u_3, u_4} C']` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J' C'}` — explicit argument retained; no counterexample supplied.
  - `{f : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `(F : CategoryTheory.Functor K J')` — explicit argument retained; no counterexample supplied.
  - `CategoryTheory.Factorisation f` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 71–79, span 9 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D103 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrict_mid_obj`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D103-S `{X Y : J' ⥤ C'} {f : X ⟶ Y} (F : K ⥤ J') (d : Factorisation f) (k : K) :`. Complete multiline searches (1): D103-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K J' C' : Type*} [Preorder K] [Preorder J'] [Category* C'] {X Y : J' ⥤ C'} {f : X ⟶ Y} (F : K ⥤ J') (d : Factorisation f) (k : K) : (restrict F d).mid.obj k = d.mid.obj (F.obj k)` (SHA-256 `4c7b28d09d91f37022fc69eca895fe1cfc2aac1afb82134728be64c8bd349fe0`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{K : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `{J' : Type u_2}` — explicit argument retained; no counterexample supplied.
  - `{C' : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : Preorder J']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : CategoryTheory.Category.{u_3, u_4} C']` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J' C'}` — explicit argument retained; no counterexample supplied.
  - `{f : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `(F : CategoryTheory.Functor K J')` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation f)` — explicit argument retained; no counterexample supplied.
  - `(k : K)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 83–85, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D104 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrict_ι_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D104-S `{X Y : J' ⥤ C'} {f : X ⟶ Y} (F : K ⥤ J') (d : Factorisation f) (k : K) :`. Complete multiline searches (1): D104-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K J' C' : Type*} [Preorder K] [Preorder J'] [Category* C'] {X Y : J' ⥤ C'} {f : X ⟶ Y} (F : K ⥤ J') (d : Factorisation f) (k : K) : (restrict F d).ι.app k = d.ι.app (F.obj k)` (SHA-256 `cf524b3c5cb85917e71b7551dcffc7833b3bd1295d0967b62f379cfaaab86ce9`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{K : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `{J' : Type u_2}` — explicit argument retained; no counterexample supplied.
  - `{C' : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : Preorder J']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : CategoryTheory.Category.{u_3, u_4} C']` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J' C'}` — explicit argument retained; no counterexample supplied.
  - `{f : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `(F : CategoryTheory.Functor K J')` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation f)` — explicit argument retained; no counterexample supplied.
  - `(k : K)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 89–91, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D105 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrict_π_app`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D105-S `{X Y : J' ⥤ C'} {f : X ⟶ Y} (F : K ⥤ J') (d : Factorisation f) (k : K) :`. Complete multiline searches (1): D105-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{K J' C' : Type*} [Preorder K] [Preorder J'] [Category* C'] {X Y : J' ⥤ C'} {f : X ⟶ Y} (F : K ⥤ J') (d : Factorisation f) (k : K) : (restrict F d).π.app k = d.π.app (F.obj k)` (SHA-256 `cbf0c99362cf89922d0db74cb8b345cdb7899529114d56b4d6862442cc042a91`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{K : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `{J' : Type u_2}` — explicit argument retained; no counterexample supplied.
  - `{C' : Type u_4}` — explicit argument retained; no counterexample supplied.
  - `[inst : Preorder K]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_1 : Preorder J']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : CategoryTheory.Category.{u_3, u_4} C']` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J' C'}` — explicit argument retained; no counterexample supplied.
  - `{f : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `(F : CategoryTheory.Functor K J')` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation f)` — explicit argument retained; no counterexample supplied.
  - `(k : K)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 95–97, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D106 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.targetCocone`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D106-S `targetCocone (d : Factorisation (subsetMap φ (Set.Iio j))) : Cocone d.mid :=`. Complete multiline searches (1): D106-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) : Cocone d.mid` (SHA-256 `ed520d4d587c44fd6904381a20632c063f00e7f9d18c259c31ec5bab72a1ec1a`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 107–108, span 2 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D107 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.topI`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D107-S `iicDiagram X j ⟶ ofCocone (targetCocone d) :=`; D107-G `iicDiagram X j ⟶ ofCocone (targetCocone d) :=`. Complete multiline searches (3): D107-S, D107-G, D107-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) : iicDiagram X j ⟶ ofCocone (targetCocone d)` (SHA-256 `44c587f18339abec3f6aeaca91fcef7dc3a855974a3ae1bdecc90626e8e76b7c`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 111–119, span 9 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D108 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.topI_app_of_lt`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D108-S `topI_app_of_lt (d : Factorisation (subsetMap φ (Set.Iio j))) (s : J) (hs : s < j) :`. Complete multiline searches (1): D108-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) (s : J) (hs : s < j) : (topI d).app ⟨s, hs.le⟩ = d.ι.app ⟨s, hs⟩ ≫ (ofCoconeObjIso (targetCocone d) s hs).inv` (SHA-256 `0e3d35f86e53254daed103ce943573859eba1dee3ff71014e40bd50d14e72438`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
  - `(s : J)` — explicit argument retained; no counterexample supplied.
  - `(hs : s < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 123–126, span 4 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D109 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.topI_app_top`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D109-S `topI_app_top (d : Factorisation (subsetMap φ (Set.Iio j))) :`. Complete multiline searches (1): D109-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) : (topI d).app ⟨j, le_rfl⟩ = φ.app j ≫ (ofCoconeObjIsoPt (targetCocone d)).inv` (SHA-256 `2ac5925b7856e566af1833ee8b96d1c656187f35e9c2e4ae1dd1129ce06c14bc`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `(d : CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 130–133, span 4 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D110 `CategoryTheory.MorphismProperty.WellOrder.subsetDiagram`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D110-S `subsetDiagram (X : J ⥤ C) (s : Set J) : s ⥤ C :=`. Complete multiline searches (1): D110-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(X : J ⥤ C) (s : Set J) : s ⥤ C` (SHA-256 `92d5dac116d94400fc5babe3d7daaea7e6d53bc6a09e4ab866e42fdb6d7ce011`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `CategoryTheory.Functor J C` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `(s : Set J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 35–36, span 2 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D111 `CategoryTheory.MorphismProperty.WellOrder.subsetMap`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D111-S `subsetDiagram X s ⟶ subsetDiagram Y s :=`. Complete multiline searches (1): D111-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `{X Y : J ⥤ C} (φ : X ⟶ Y) (s : Set J) : subsetDiagram X s ⟶ subsetDiagram Y s` (SHA-256 `45151d4b8eb1f4329d5066cb5bc33da45bb551c58885b9a941940b00acf0e113`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `(X ⟶ Y)` — explicit argument retained; no counterexample supplied.
  - `(s : Set J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 44–46, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D112 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.compatible_i`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D112-S `(iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i)`; D112-G `(iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i)`; D112-H1 `(ofCoconeObjIso (targetCocone d) s hs).inv :=`. Complete multiline searches (5): D112-S, D112-G, D112-P, D112-H1-statement, D112-H1-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) (hf : MapFactorizationData I J' (corner d)) : ToLast.Compatible d.ι (newCocone d hf) (pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j)) (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ hf.i)` (SHA-256 `2a4b36ed73c6d1ade209e4ba2f752d7bd21f4b108cb5c9372310368946b68c96`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(d : Factorisation (subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
  - `(hf : I.MapFactorizationData J' (FactorizationOn.corner d))` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 227–247, span 21 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D113 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.compatible_p`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D113-S `compatible_p (d : Factorisation (subsetMap φ (Set.Iio j)))`; D113-G `compatible_p (d : Factorisation (subsetMap φ (Set.Iio j)))`; D113-H1 `:= congrArg (fun q ↦ (ofCoconeObjIso (targetCocone d) s hs).inv ≫`. Complete multiline searches (5): D113-S, D113-G, D113-P, D113-H1-statement-inferred, D113-H1-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) (hf : MapFactorizationData I J' (corner d)) : FromLast.Compatible d.π (newCocone d hf) (hf.p ≫ (ofCoconeObjIsoPt (targetCocone d)).hom)` (SHA-256 `16db406b31735a1be87134e2d575bc61220ba6334a42815bb33413024a95178a`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(d : Factorisation (subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
  - `(hf : I.MapFactorizationData J' (FactorizationOn.corner d))` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 271–289, span 19 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D114 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.inr_corner_comp`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D114-S `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj`; D114-G `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj`. Complete multiline searches (3): D114-S, D114-G, D114-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) (s : J) (hs : s < j) : (ofCoconeObjIso (targetCocone d) s hs).inv ≫ colimit.ι (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙ ofCocone (targetCocone d)) ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj (iicTopIioEquiv j ⟨s, hs⟩)) ≫ pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j)) (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ corner d ≫ (ofCoconeObjIsoPt (targetCocone d)).hom = (targetCocone d).ι.app ⟨s, hs⟩` (SHA-256 `8ec9947ee823c443e86810139f639ddada49b0f150a5124163d72f012c6ecfd3`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(d : Factorisation (subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
  - `(s : J)` — explicit argument retained; no counterexample supplied.
  - `(hs : s < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 250–268, span 19 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D115 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.pushout_inl_corner`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D115-S `pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))`; D115-G `pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))`. Complete multiline searches (3): D115-S, D115-G, D115-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) : pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j)) (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ corner d = (topI d).app ⟨j, le_rfl⟩` (SHA-256 `090f6c286184ba65c7754f5df7e4c6c3f9ffae9f635a90871e22c728c0e0755c`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(d : Factorisation (subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 148–153, span 6 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D116 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.pushout_inr_corner`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D116-S `corner d = MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))`; D116-G `corner d = MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j))`. Complete multiline searches (3): D116-S, D116-G, D116-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) : pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j)) (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap ⊤ ⟨j, le_rfl⟩ (topI d)) ≫ corner d = MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j)) (ofCocone (targetCocone d)) ⟨j, le_rfl⟩` (SHA-256 `e06b9aa22e6307c251c3e46a15fc6b34cbf01f4c349a82ae9857f26e92d343d2`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(d : Factorisation (subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 156–162, span 7 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D117 `CategoryTheory.MorphismProperty.WellOrder.subsetDiagram_map`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Basic`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D117-S `subsetDiagram_map (X : J ⥤ C) (s : Set J) {a b : s} (f : a ⟶ b) :`. Complete multiline searches (1): D117-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(X : J ⥤ C) (s : Set J) {a b : s} (f : a ⟶ b) : (subsetDiagram X s).map f = X.map (homOfLE (leOfHom f))` (SHA-256 `c05d305199091a979cbf03ababdb905a65ab25aa6da3afaaa8ab93d2421704a4`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : J ⥤ C)` — explicit argument retained; no counterexample supplied.
  - `(s : Set J)` — explicit argument retained; no counterexample supplied.
  - `{a b : ↑s}` — explicit argument retained; no counterexample supplied.
  - `(f : a ⟶ b)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Basic-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 38–41, span 4 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D118 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.closedSection`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D118-S `((Set.Iio (Order.succ j)).subtypeVal_monotone.functor.op ⋙`; D118-G `((Set.Iio (Order.succ j)).subtypeVal_monotone.functor.op ⋙`. Complete multiline searches (2): D118-S, D118-G; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[SuccOrder J] {j : J} (hj : ¬IsMax j) (d : Factorisation (subsetMap φ (Set.Iic j))) : ((Set.Iio (Order.succ j)).subtypeVal_monotone.functor.op ⋙ factorizationPresheaf φ).sections` (SHA-256 `6ddacb1a15d21c56152e4198d70f08ba791de9573b02a3b552d9051d8466a961`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `¬IsMax j` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `CategoryTheory.Factorisation (CategoryTheory.MorphismProperty.WellOrder.subsetMap φ (Set.Iic j))` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 93–101, span 9 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D119 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.empty`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D119-S `empty [OrderBot J] : Factorisation (subsetMap φ (Set.Iio (⊥ : J))) where`; D119-G `empty [OrderBot J] : Factorisation (subsetMap φ (Set.Iio (⊥ : J))) where`. Complete multiline searches (2): D119-S, D119-G; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[OrderBot J] : Factorisation (subsetMap φ (Set.Iio (⊥ : J)))` (SHA-256 `60e85814034f473ef026c5224020521e2255f5007cef608eed639b0fa0c7e0e5`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 79–90, span 12 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D120 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.inductionData`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D120-S `[HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J'] :`; D120-G `[HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J'] :`. Complete multiline searches (2): D120-S, D120-G; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[SuccOrder J] [HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J'] : (factorizationPresheaf φ).WellOrderInductionData` (SHA-256 `490f6be22ed94953b3a719277765a35b6195a270ac23130f05ebc38c58573c36`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `[I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 113–137, span 25 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D121 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.initial`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D121-S `[HasFactorization I J'] : Factorisation (subsetMap φ (Set.Iic (⊥ : J))) :=`. Complete multiline searches (1): D121-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[OrderBot J] [HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J'] : Factorisation (subsetMap φ (Set.Iic (⊥ : J)))` (SHA-256 `df799e1f85dd6cfa8ad401b653695d69568bc97216c6f00d124cfb05748dd196`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `[I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 106–108, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D122 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.transfiniteSection`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Recursion`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D122-S `[HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J'] :`. Complete multiline searches (1): D122-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[OrderBot J] [SuccOrder J] [WellFoundedLT J] [HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J'] : (factorizationPresheaf φ).sections` (SHA-256 `7c575cad2eadc7513da245d446d4be93ef6d9e50c6966dfec2bfae56ca73c09e`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : CategoryTheory.Functor J C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `[OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `[CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `[I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 142–146, span 5 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D123 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrict_extend`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D123-S `(FactorizationOn.extend d hf) = restrict (iicToIio hi).monotone.functor d`; D123-G `(FactorizationOn.extend d hf) = restrict (iicToIio hi).monotone.functor d`; D123-H1 `:= restrict_extend_mid d hf hi`. Complete multiline searches (5): D123-S, D123-G, D123-P, D123-H1-statement-inferred, D123-H1-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) [HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty (Set.Iic j)) (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory C] [HasPushouts C] (hf : MapFactorizationData I J' (corner d)) {i : J} (hi : i < j) : restrict (Set.initialSegIicIicOfLE hi.le).monotone.functor (FactorizationOn.extend d hf) = restrict (iicToIio hi).monotone.functor d` (SHA-256 `95dbea98c8a4ed563c1118e78f2bfa120ed6b2fd8997481dacc34acffcbe7539`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{I J' : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(d : Factorisation (subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(hf : I.MapFactorizationData J' (FactorizationOn.corner d))` — explicit proof hypothesis retained; no counterexample supplied.
  - `{i : J}` — explicit argument retained; no counterexample supplied.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 51–76, span 26 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D124 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrict_extend_mid`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Recursion`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Recursion-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D124-S `(FactorizationOn.extend d hf)).mid = (restrict (iicToIio hi).monotone.functor d).mid`; D124-G `(FactorizationOn.extend d hf)).mid = (restrict (iicToIio hi).monotone.functor d).mid`. Complete multiline searches (3): D124-S, D124-G, D124-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(d : Factorisation (subsetMap φ (Set.Iio j))) [HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty (Set.Iic j)) (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory C] [HasPushouts C] (hf : MapFactorizationData I J' (corner d)) {i : J} (hi : i < j) : (restrict (Set.initialSegIicIicOfLE hi.le).monotone.functor (FactorizationOn.extend d hf)).mid = (restrict (iicToIio hi).monotone.functor d).mid` (SHA-256 `71d127ba51a6c658404dfec1e310a077fb23a9006ce28df1c0099a7a10bdfcaa`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{j : J}` — explicit argument retained; no counterexample supplied.
  - `{I J' : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(d : Factorisation (subsetMap φ (Set.Iio j)))` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(hf : I.MapFactorizationData J' (FactorizationOn.corner d))` — explicit proof hypothesis retained; no counterexample supplied.
  - `{i : J}` — explicit argument retained; no counterexample supplied.
  - `(hi : i < j)` — explicit proof hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Recursion-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 35–49, span 15 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D125 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.hasFactorization_reedyLeft_nonempty`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D125-S `HasFactorization (reedyLeft (⊤ : MorphismProperty J) I) (J'.functorCategory J) where`. Complete multiline searches (1): D125-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[I.RespectsIso] [J'.RespectsIso] : HasFactorization (reedyLeft (⊤ : MorphismProperty J) I) (J'.functorCategory J)` (SHA-256 `20e1ace8001a9ed2428457080838cc02c00612a7169deb8892b37f4e68b69115`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{I J' : CategoryTheory.MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `[I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
  - `[OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `[I.RespectsIso]` — instance hypothesis retained; no weaker instance checked.
  - `[J'.RespectsIso]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 465–467, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D126 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.ExtendsPrefix`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D126-S `x.val (Opposite.op j) = FactorizationOn.extend (prefixFactorization x j) hf`. Complete multiline searches (1): D126-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) (j : J) : Prop` (SHA-256 `cd35e768463f8cc6f9c0ec432de5c41a5d66c2adddf548651fc2882fa31ae164`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I J' : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `↑(factorizationPresheaf φ).sections` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `J` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 44–47, span 4 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D127 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.iicTopLatchingObjIso_hom_latchingMap`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D127-S `(iicTopLatchingObjIso X j).hom ≫ MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j =`; D127-G `(iicTopLatchingObjIso X j).hom ≫ MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j =`. Complete multiline searches (3): D127-S, D127-G, D127-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(X : J ⥤ C) (j : J) : (iicTopLatchingObjIso X j).hom ≫ MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j = MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j)) (iicDiagram X j) ⟨j, le_rfl⟩` (SHA-256 `9451a2f42d435aae9d2606322811f051d72c977732f7ae923202ebeb42477c3e`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `(X : J ⥤ C)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 214–227, span 14 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D128 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.iicTopLatchingObjIso_hom_latchingObjMap_totalI`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D128-S `(iicTopLatchingObjIso X j).hom ≫ latchingObjMap (⊤ : MorphismProperty J) j (totalI x) =`; D128-G `(iicTopLatchingObjIso X j).hom ≫ latchingObjMap (⊤ : MorphismProperty J) j (totalI x) =`; D128-H1 `:= totalI_app_iicTop x j u`. Complete multiline searches (5): D128-S, D128-G, D128-P, D128-H1-statement-inferred, D128-H1-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) (j : J) : (iicTopLatchingObjIso X j).hom ≫ latchingObjMap (⊤ : MorphismProperty J) j (totalI x) = latchingObjMap (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ (topI (prefixFactorization x j)) ≫ (totalTargetLatchingObjIso x j).hom` (SHA-256 `39eeb652c24cdfa050c95dec1efa29de17ceb686b34dd88c14bb35bcf33e8e8a`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 265–298, span 34 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D129 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.inl_totalCorner`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D129-S `pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)`; D129-G `pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j)`. Complete multiline searches (3): D129-S, D129-G, D129-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) (j : J) (hf : MapFactorizationData I J' (corner (prefixFactorization x j))) (hx : x.val (Opposite.op j) = FactorizationOn.extend (prefixFactorization x j) hf) : pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j) (latchingObjMap (⊤ : MorphismProperty J) j (totalI x)) ≫ totalCorner x j hf hx = (totalI x).app j` (SHA-256 `0f53325003310c9e487903c42afa0d65f54fa39bf435ed2fdbd2926c00193c33`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I J' : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
  - `(hf : I.MapFactorizationData J' (FactorizationOn.corner (FactorizationOn.prefixFactorization x j)))` — explicit proof hypothesis retained; no counterexample supplied.
  - `(hx : ↑x (Opposite.op j) = FactorizationOn.extend (FactorizationOn.prefixFactorization x j) hf)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 337–350, span 14 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D130 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.inr_totalCorner`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D130-S `MorphismProperty.latchingMap (⊤ : MorphismProperty J) (totalZ x) j`; D130-G `MorphismProperty.latchingMap (⊤ : MorphismProperty J) (totalZ x) j`; D130-H1 `:= latchingIndexIioEquivalence_functor_obj_inverse_obj`. Complete multiline searches (5): D130-S, D130-G, D130-P, D130-H1-statement-inferred, D130-H1-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) (j : J) (hf : MapFactorizationData I J' (corner (prefixFactorization x j))) (hx : x.val (Opposite.op j) = FactorizationOn.extend (prefixFactorization x j) hf) : pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j) (latchingObjMap (⊤ : MorphismProperty J) j (totalI x)) ≫ totalCorner x j hf hx = MorphismProperty.latchingMap (⊤ : MorphismProperty J) (totalZ x) j` (SHA-256 `a54c0cc0699bba1218e3910652a5921652a932a7651db4a9f82b8c0f83ea7e52`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I J' : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
  - `(hf : I.MapFactorizationData J' (FactorizationOn.corner (FactorizationOn.prefixFactorization x j)))` — explicit proof hypothesis retained; no counterexample supplied.
  - `(hx : ↑x (Opposite.op j) = FactorizationOn.extend (FactorizationOn.prefixFactorization x j) hf)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 373–415, span 43 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D131 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.inv_ι_totalTargetLatchingObjIso_hom_latchingMap`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D131-S `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj s))) ≫`; D131-G `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj s))) ≫`. Complete multiline searches (3): D131-S, D131-G, D131-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) (j : J) (s : Set.Iio (⟨j, le_rfl⟩ : Set.Iic j)) : (ofCoconeObjIso (targetCocone (prefixFactorization x j)) s.val.val s.property).inv ≫ (((ofCoconeObjIso (targetCocone (prefixFactorization x j)) s.val.val s.property).hom ≫ colimit.ι (latchingDiagram (⊤ : MorphismProperty J) j ⋙ totalZ x) ((iicTopLatchingEquivalence j).functor.obj ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).functor.obj s))) ≫ MorphismProperty.latchingMap (⊤ : MorphismProperty J) (totalZ x) j) = (totalZ x).map (homOfLE s.property.le)` (SHA-256 `da7d09452f431872644a867a348071e709a66deaa3c4f5ee41dd49609e30ff0e`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
  - `(s : ↑(Set.Iio ⟨j, ⋯⟩))` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 354–369, span 16 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D132 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.prefixFactorization`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D132-S `glue (Set.Iio j).subtypeVal_monotone.functor`. Complete multiline searches (1): D132-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) (j : J) : Factorisation (subsetMap φ (Set.Iio j))` (SHA-256 `99c941eb12f00414f65a7b5e46743f7f7795a3412c44908d31c5ab48ec4d8ce5`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `↑(factorizationPresheaf φ).sections` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 39–42, span 4 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D133 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.prefixFactorization_bot`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D133-S `prefixFactorization x (⊥ : J) = empty`; D133-G `prefixFactorization x (⊥ : J) = empty`; D133-H1 `: (prefixFactorization x (⊥ : J)).mid = (empty (φ := φ)).mid`. Complete multiline searches (5): D133-S, D133-G, D133-P, D133-H1-statement, D133-H1-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) : prefixFactorization x (⊥ : J) = empty` (SHA-256 `a57eb5fa59031e7e08396a1294a61df86679f06903baa4da5c94da6af8733b89`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `(x : ↑(factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 54–69, span 16 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D134 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.recursiveFactorization`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D134-S `MapFactorizationData (reedyLeft (⊤ : MorphismProperty J) I) (J'.functorCategory J) φ where`; D134-G `MapFactorizationData (reedyLeft (⊤ : MorphismProperty J) I) (J'.functorCategory J) φ where`. Complete multiline searches (2): D134-S, D134-G; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[I.RespectsIso] [J'.RespectsIso] : MapFactorizationData (reedyLeft (⊤ : MorphismProperty J) I) (J'.functorCategory J) φ` (SHA-256 `14c9833faa8032f36a3163468944f24ddc95d60261ba1475c8d360a4560a3f1d`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I J' : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `[I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
  - `[OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `[I.RespectsIso]` — instance hypothesis retained; no weaker instance checked.
  - `[J'.RespectsIso]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 455–462, span 8 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D135 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalCorner`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D135-S `relativeLatchingObj (⊤ : MorphismProperty J) j (totalI x) ⟶ (totalZ x).obj j :=`; D135-G `relativeLatchingObj (⊤ : MorphismProperty J) j (totalI x) ⟶ (totalZ x).obj j :=`. Complete multiline searches (3): D135-S, D135-G, D135-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) (j : J) (hf : MapFactorizationData I J' (corner (prefixFactorization x j))) (hx : x.val (Opposite.op j) = FactorizationOn.extend (prefixFactorization x j) hf) : relativeLatchingObj (⊤ : MorphismProperty J) j (totalI x) ⟶ (totalZ x).obj j` (SHA-256 `da9bdd1f81f82df28e9e69e7032c938092bbc6e3015eb2b22b7c50cc4e50c15c`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I J' : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
  - `(hf : I.MapFactorizationData J' (FactorizationOn.corner (FactorizationOn.prefixFactorization x j)))` — explicit proof hypothesis retained; no counterexample supplied.
  - `↑x (Opposite.op j) = FactorizationOn.extend (FactorizationOn.prefixFactorization x j) hf` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 327–333, span 7 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D136 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalFactorization`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D136-S `totalFactorization (x : (factorizationPresheaf φ).sections) :`. Complete multiline searches (1): D136-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) : Factorisation φ` (SHA-256 `6e97b9dcea46d3a5c60f5032a719543909c20b01d52d3f90dba7632286bf6c51`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `↑(factorizationPresheaf φ).sections` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 152–154, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D137 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalI`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D137-S `totalI (x : (factorizationPresheaf φ).sections) : X ⟶ totalZ x :=`. Complete multiline searches (1): D137-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) : X ⟶ totalZ x` (SHA-256 `6ac7b1fa0818ea4dae9fa8a76be6677f16d9fa965c9283d2b8b9c0b50f217431`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 161–162, span 2 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D138 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalI_app_iicTop`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D138-S `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u).val.val`; D138-G `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u).val.val`; D138-H1 `: (topI d).app u.obj.left = d.ι.app ⟨(e.inverse.obj u).val.val,`; D138-H2 `d.ι.app ⟨(e.inverse.obj u).val.val, (e.inverse.obj u).property⟩ :=`; D138-H3 `: (totalI x).app ((iicTopLatchingEquivalence j).functor.obj u).obj.left =`. Complete multiline searches (9): D138-S, D138-G, D138-P, D138-H1-statement, D138-H1-proof-term, D138-H2-statement, D138-H2-proof-term, D138-H3-statement, D138-H3-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) (j : J) (u : (latchingIndex (⊤ : MorphismProperty (Set.Iic j)) (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory) : (totalI x).app ((iicTopLatchingEquivalence j).functor.obj u).obj.left = (topI (prefixFactorization x j)).app u.obj.left ≫ (ofCoconeObjIso (targetCocone (prefixFactorization x j)) ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u).val.val ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u).property).hom` (SHA-256 `ec26a82b16bdb5943ac6343dc7fa455ef6ea706a8deb3ae5b53d300c59065635`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
  - `(u : (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 232–261, span 30 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D139 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalI_comp_totalP`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D139-S `totalI_comp_totalP (x : (factorizationPresheaf φ).sections) :`. Complete multiline searches (1): D139-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) : totalI x ≫ totalP x = φ` (SHA-256 `b3426f8a51e6419fb740ce3c8fd300577df02e9324105363ac2e69527fbb663f`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 171–173, span 3 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D140 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalI_reedyLeft`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D140-S `totalI_reedyLeft [I.RespectsIso] : reedyLeft (⊤ : MorphismProperty J) I`; D140-G `totalI_reedyLeft [I.RespectsIso] : reedyLeft (⊤ : MorphismProperty J) I`. Complete multiline searches (3): D140-S, D140-G, D140-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[I.RespectsIso] : reedyLeft (⊤ : MorphismProperty J) I (totalI (transfiniteSection (φ := φ) (I := I) (J' := J')))` (SHA-256 `3f8cfa43bec7e999b3e5af777e41ceeee42522d4b96e0549b3d38417d0790256`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I J' : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `[inst_4 : I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_6 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_7 : WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `[I.RespectsIso]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 422–433, span 12 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D141 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalP`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D141-S `totalP (x : (factorizationPresheaf φ).sections) : totalZ x ⟶ Y :=`. Complete multiline searches (1): D141-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) : totalZ x ⟶ Y` (SHA-256 `187b8afd068ce0d1ed42ce75f88bfe401a9661cab36918c641ee2855e41d4452`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 165–166, span 2 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D142 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalP_mem`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D142-S `((totalP (transfiniteSection (φ := φ) (I := I) (J' := J'))).app j)`; D142-G `((totalP (transfiniteSection (φ := φ) (I := I) (J' := J'))).app j)`. Complete multiline searches (3): D142-S, D142-G, D142-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[J'.RespectsIso] (j : J) : J' ((totalP (transfiniteSection (φ := φ) (I := I) (J' := J'))).app j)` (SHA-256 `3181219ad48e19c2c90563ae74fc43b5a3e04b7bbc8243110100d3b46449bfcf`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I J' : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `[inst_4 : I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_6 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_7 : WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `[J'.RespectsIso]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 436–452, span 17 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D143 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalStageIsPushout`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D143-S `(iicTopLatchingObjIso_hom_latchingObjMap_totalI x j) (by simp) (by simp)`; D143-G `(iicTopLatchingObjIso_hom_latchingObjMap_totalI x j) (by simp) (by simp)`. Complete multiline searches (3): D143-S, D143-G, D143-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) (j : J) : IsPushout (MorphismProperty.latchingMap (⊤ : MorphismProperty (Set.Iic j)) (iicDiagram X j) ⟨j, le_rfl⟩) (latchingObjMap (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ (topI (prefixFactorization x j))) (pushout.inl (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j) (latchingObjMap (⊤ : MorphismProperty J) j (totalI x))) ((totalTargetLatchingObjIso x j).hom ≫ pushout.inr (MorphismProperty.latchingMap (⊤ : MorphismProperty J) X j) (latchingObjMap (⊤ : MorphismProperty J) j (totalI x)))` (SHA-256 `01298e317af1c3f1e2bd384d37b93e653cfca811539adc071e64c75fb01df9e3`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 301–315, span 15 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D144 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalStageIso`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D144-S `(ofCocone (newCocone (prefixFactorization x j) hf)).obj ⟨j, le_rfl⟩ ≅`; D144-G `(ofCocone (newCocone (prefixFactorization x j) hf)).obj ⟨j, le_rfl⟩ ≅`. Complete multiline searches (3): D144-S, D144-G, D144-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) (j : J) (hf : MapFactorizationData I J' (corner (prefixFactorization x j))) (hx : x.val (Opposite.op j) = FactorizationOn.extend (prefixFactorization x j) hf) : (ofCocone (newCocone (prefixFactorization x j) hf)).obj ⟨j, le_rfl⟩ ≅ (totalZ x).obj j` (SHA-256 `3fa9cf621bedbded2c41866db3cb54aea2b19cd330927e74c1eb36128e551bc4`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I J' : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
  - `(hf : I.MapFactorizationData J' (FactorizationOn.corner (FactorizationOn.prefixFactorization x j)))` — explicit proof hypothesis retained; no counterexample supplied.
  - `↑x (Opposite.op j) = FactorizationOn.extend (FactorizationOn.prefixFactorization x j) hf` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 318–324, span 7 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D145 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalTargetLatchingDiagramIso`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D145-S `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse ⋙`; D145-G `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse ⋙`. Complete multiline searches (3): D145-S, D145-G, D145-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) (j : J) : (iicTopLatchingEquivalence j).functor ⋙ latchingDiagram (⊤ : MorphismProperty J) j ⋙ totalZ x ≅ latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙ ofCocone (targetCocone (prefixFactorization x j))` (SHA-256 `8bc8906da7d39a0d1eeaa7ee94de787a186fca29aab6ab00d3e78b0f24e007e1`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 176–184, span 9 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D146 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalTargetLatchingObjIso`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D146-S `(ofCocone (targetCocone (prefixFactorization x j))) ⟨j, le_rfl⟩ ≅`; D146-G `(ofCocone (targetCocone (prefixFactorization x j))) ⟨j, le_rfl⟩ ≅`. Complete multiline searches (3): D146-S, D146-G, D146-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) (j : J) : MorphismProperty.latchingObj (⊤ : MorphismProperty (Set.Iic j)) (ofCocone (targetCocone (prefixFactorization x j))) ⟨j, le_rfl⟩ ≅ MorphismProperty.latchingObj (⊤ : MorphismProperty J) (totalZ x) j` (SHA-256 `6c61f8cc9a97740c392e1ddcaac0b0c319495a97636a92f5a5eb3b77668c3f31`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 187–193, span 7 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D147 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.totalZ`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D147-S `totalZ (x : (factorizationPresheaf φ).sections) : J ⥤ C :=`. Complete multiline searches (1): D147-S; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) : J ⥤ C` (SHA-256 `84d78a1aae15409e2a8e673acab57b00561465d3df860d0b022988f7c24b1016`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `↑(factorizationPresheaf φ).sections` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 157–158, span 2 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D148 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.transfiniteSection_eq_prefixFactorization_extend`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D148-S `ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j`; D148-G `ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j`. Complete multiline searches (3): D148-S, D148-G, D148-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(j : J) : ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j` (SHA-256 `a3e4f2c0735b53f6ecefc211fd18b5a13943bad503e59d66198efd0cf14098a3`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I J' : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `[inst_4 : I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_6 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_7 : WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 142–147, span 6 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D149 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.transfiniteSection_eq_prefixFactorization_extend_isMin`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D149-S `ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j`; D149-G `ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j`; D149-H1 `:= (inductionData (φ := φ) (I := I) (J' := J')).sectionsMk_val_op_bot`. Complete multiline searches (5): D149-S, D149-G, D149-P, D149-H1-statement-inferred, D149-H1-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(j : J) (hj : IsMin j) : ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j` (SHA-256 `ebbdf84f8aaad55bbc18384c972c492bee28b6a2e6a6ceb0516b2ef4f7d53631`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I J' : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `[inst_4 : I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_6 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_7 : WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
  - `IsMin j` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 71–82, span 12 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D150 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.transfiniteSection_eq_prefixFactorization_extend_isSuccLimit`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D150-S `ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j`; D150-G `ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j`; D150-H1 `: x' = (Set.Iio j).subtypeVal_monotone.functor.op.sectionsPrecomp x`; D150-H2 `:= e.map_limit j hj (le_refl j)`; D150-H3 `: prefixFactorization x j = glue (Set.Iio j).subtypeVal_monotone.functor x' :=`. Complete multiline searches (9): D150-S, D150-G, D150-P, D150-H1-statement, D150-H1-proof-term, D150-H2-statement-inferred, D150-H2-proof-term, D150-H3-statement, D150-H3-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(j : J) (hj : Order.IsSuccLimit j) : ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) j` (SHA-256 `0fbfd2288d3d9cc5e8a251716ac50c6b7029252424c3a07512c38b8db64af352`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I J' : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `[inst_4 : I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_6 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_7 : WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
  - `Order.IsSuccLimit j` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 111–138, span 28 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D151 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.transfiniteSection_eq_prefixFactorization_extend_succ`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D151-S `transfiniteSection_eq_prefixFactorization_extend_succ`; D151-G `transfiniteSection_eq_prefixFactorization_extend_succ`; D151-H1 `: x' = (Set.Iio (Order.succ j)).subtypeVal_monotone.functor.op.sectionsPrecomp x`; D151-H2 `:= e.map_succ j (Order.lt_succ_of_not_isMax hj)`; D151-H3 `glue (Set.Iio (Order.succ j)).subtypeVal_monotone.functor x' :=`. Complete multiline searches (9): D151-S, D151-G, D151-P, D151-H1-statement, D151-H1-proof-term, D151-H2-statement-inferred, D151-H2-proof-term, D151-H3-statement, D151-H3-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(j : J) (hj : ¬IsMax j) : ExtendsPrefix (I := I) (J' := J') (transfiniteSection (φ := φ) (I := I) (J' := J')) (Order.succ j)` (SHA-256 `318eb69e59ca5d3fe2bdaab391e00e218c237ce107d703c3db08c5e909ddd156`). Exact base: no base hit. Covered open PRs (50/2904): no hit in the covered diff corpus. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `{I J' : MorphismProperty C}` — explicit argument retained; no counterexample supplied.
  - `[inst_4 : I.HasFactorization J']` — instance hypothesis retained; no weaker instance checked.
  - `[inst_5 : OrderBot J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_6 : SuccOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_7 : WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
  - `¬IsMax j` — non-dependent explicit argument or hypothesis retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 84–109, span 26 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D152 `CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.ι_totalTargetLatchingObjIso_hom`

Module: `AlgebraicTopology/Reedy/WellOrder/Factorization/Assembly`; visibility: **private**.
- Q1: checked — exact statement replayed in `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D152-S `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u).property).hom ≫`; D152-G `((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u).property).hom ≫`. Complete multiline searches (3): D152-S, D152-G, D152-P; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `(x : (factorizationPresheaf φ).sections) (j : J) (u : (latchingIndex (⊤ : MorphismProperty (Set.Iic j)) (⟨j, le_rfl⟩ : Set.Iic j)).FullSubcategory) : colimit.ι (latchingDiagram (⊤ : MorphismProperty (Set.Iic j)) ⟨j, le_rfl⟩ ⋙ ofCocone (targetCocone (prefixFactorization x j))) u ≫ (totalTargetLatchingObjIso x j).hom = (ofCoconeObjIso (targetCocone (prefixFactorization x j)) ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u).val.val ((latchingIndexIioEquivalence (J := Set.Iic j) ⟨j, le_rfl⟩).inverse.obj u).property).hom ≫ colimit.ι (latchingDiagram (⊤ : MorphismProperty J) j ⋙ totalZ x) ((iicTopLatchingEquivalence j).functor.obj u)` (SHA-256 `90023571c3c116aa6feb1884e7ff5426fdfdf022ac0c4a138ee54f77ae215550`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_1 : Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `{X Y : J ⥤ C}` — explicit argument retained; no counterexample supplied.
  - `{φ : X ⟶ Y}` — explicit argument retained; no counterexample supplied.
  - `(x : ↑(factorizationPresheaf φ).sections)` — explicit argument retained; no counterexample supplied.
  - `(j : J)` — explicit argument retained; no counterexample supplied.
  - `(u : (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory)` — explicit argument retained; no counterexample supplied.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures/AlgebraicTopology-Reedy-WellOrder-Factorization-Assembly-Private.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 197–210, span 14 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D153 `CategoryTheory.MorphismProperty.hasFactorization_reedyLeft`

Module: `AlgebraicTopology/Reedy/WellOrder/WeakFactorizationSystem`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D153-S `HasFactorization (reedyLeft (⊤ : MorphismProperty J) L) (R.functorCategory J)`; D153-G `HasFactorization (reedyLeft (⊤ : MorphismProperty J) L) (R.functorCategory J)`; D153-H1 `: IsEmpty J := hJ`; D153-H2 `: Nonempty J := hJ`. Complete multiline searches (7): D153-S, D153-G, D153-P, D153-H1-statement, D153-H1-proof-term, D153-H2-statement, D153-H2-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[HasFactorization L R] [L.RespectsIso] [R.RespectsIso] : HasFactorization (reedyLeft (⊤ : MorphismProperty J) L) (R.functorCategory J)` (SHA-256 `ce79b6afc9fd468c773dc343101a4c2e1ff1a1beea2b9adbacfd39773a8fa7bd`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(L R : CategoryTheory.MorphismProperty C)` — explicit argument retained; no counterexample supplied.
  - `[L.HasFactorization R]` — instance hypothesis retained; no weaker instance checked.
  - `[L.RespectsIso]` — instance hypothesis retained; no weaker instance checked.
  - `[R.RespectsIso]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 54–71, span 18 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.

## D154 `CategoryTheory.MorphismProperty.isWeakFactorizationSystem_reedyLeft`

Module: `AlgebraicTopology/Reedy/WellOrder/WeakFactorizationSystem`; visibility: **public**.
- Q1: checked — exact statement replayed in `signatures-public-final.log`. Searched the displayed statement/goal/have fragments in full current Mathlib: D154-S `IsWeakFactorizationSystem (reedyLeft (⊤ : MorphismProperty J) L) (R.functorCategory J)`; D154-G `IsWeakFactorizationSystem (reedyLeft (⊤ : MorphismProperty J) L) (R.functorCategory J)`; D154-H1 `: L.IsStableUnderRetracts`; D154-H2 `: R.IsStableUnderRetracts`. Complete multiline searches (7): D154-S, D154-G, D154-P, D154-H1-statement, D154-H1-proof-term, D154-H2-statement, D154-H2-proof-term; full text and hits are in `reuse-complete.log`. No direct replacement was located; generic local proof-term, `(rfl)`, or `: Prop` hits are not replacements.
- Q2: declined — full current Tau Ceti was covered by the literal and complete searches. The exact-base and covered-open-PR query is the complete `S` statement `[IsWeakFactorizationSystem L R] : IsWeakFactorizationSystem (reedyLeft (⊤ : MorphismProperty J) L) (R.functorCategory J)` (SHA-256 `74f3329eaaaa69d729a64f0bf91d57764c66ad9eae1d72ac0e0873f3c255b7ac`). Exact base: no base hit. Covered open PRs (50/2904): public #74748 self-hit only; no other covered-PR hit. The remaining 2854 enumerated PRs were not diff-searched after HTTP 429, so exhaustive open-PR duplication checking is declined.
- Q3: declined — no new counterexample is supplied for the retained hypotheses in this exact signature:
  - `{J : Type u_1}` — explicit argument retained; no counterexample supplied.
  - `[inst : LinearOrder J]` — instance hypothesis retained; no weaker instance checked.
  - `[WellFoundedLT J]` — instance hypothesis retained; no weaker instance checked.
  - `{C : Type u_3}` — explicit argument retained; no counterexample supplied.
  - `[inst_2 : CategoryTheory.Category.{u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_3 : CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]` — instance hypothesis retained; no weaker instance checked.
  - `[inst_4 : CategoryTheory.Limits.HasPushouts C]` — instance hypothesis retained; no weaker instance checked.
  - `(L R : CategoryTheory.MorphismProperty C)` — explicit argument retained; no counterexample supplied.
  - `[L.IsWeakFactorizationSystem R]` — instance hypothesis retained; no weaker instance checked.
- Q4: checked — the complete elaborated top-level argument list above, read from `signatures-public-final.log`, accounts for the declaration and section variables; no omitted variable is inferred from an old audit.
- Q5: checked — declaration lines 76–87, span 12 ≤ 50; the file-inclusive declaration-span audit has maximum 49. All lines in this source and every remaining external Lean file have Python character length ≤ 100.
