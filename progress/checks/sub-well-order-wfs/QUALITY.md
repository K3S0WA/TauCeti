# Statement and Q1–Q5 audit

Scope: every declaration in the eight added library modules (163), including all six private assembly helpers and both named instances, plus the three consumer declarations. Q2 uses the same search set S1 for every declaration. Every Q3/Q4 entry is generated from the declaration’s exact elaborated signature in `.scratch/signatures-public.log` or the in-module private replay `.scratch/signatures-private.log`.

CE-WFS: take `C = Type 0`, `J = Fin 2`, and `L = R = ∅`. The order, colimit, and pushout hypotheses hold. The target WFS is false: the identity on `PUnit` has no factorization through `∅`. Removing the base factorization hypothesis therefore invalidates the final theorem while leaving the other structural hypotheses intact. Other hypotheses receive declaration-specific `declined` reasons rather than unsupported counterexamples.

## `Factorization.FactorizationOn`

- Q1: checked — A two-stage factorization of a natural transformation on a subset. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:48`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `X ⟶ Y` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; (X ⟶ Y). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `restrictIic`; `restrictIic_Z_obj`; `restrictIic_i_app`.
- Q5: checked — declaration lines 48–61, span 14 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.compatible_i`

- Q1: checked — Compatibility of the first map with the appended cocone. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:161`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; {I J' : MorphismProperty C}; (d : FactorizationOn φ (Set.Iio j)); [inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]; [inst_3 : Limits.HasPushouts C]; (hf : I.MapFactorizationData J' d.corner). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `extendI`.
- Q5: checked — declaration lines 161–184, span 24 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.compatible_p`

- Q1: checked — Compatibility of the second map with the appended cocone. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:206`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; {I J' : MorphismProperty C}; (d : FactorizationOn φ (Set.Iio j)); [inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]; [inst_3 : Limits.HasPushouts C]; (hf : I.MapFactorizationData J' d.corner). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `extendP`.
- Q5: checked — declaration lines 206–229, span 24 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.corner`

- Q1: checked — The upstream relative-latching corner at the top of `Set.Iic j`. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:99`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (d : FactorizationOn φ (Set.Iio j)); [inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]; [inst_3 : Limits.HasPushouts C]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `pushout_inl_corner`; `pushout_inr_corner`; `newCocone`.
- Q5: checked — declaration lines 99–106, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.extend`

- Q1: checked — Add the stage `j` using a chosen factorization of its upstream corner. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:282`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; {I J' : MorphismProperty C}; (d : FactorizationOn φ (Set.Iio j)); [inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]; [inst_3 : Limits.HasPushouts C]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `transfiniteSection_eq_prefixFactorization_extend_isMin`; `transfiniteSection_eq_prefixFactorization_extend_succ`; `transfiniteSection_eq_prefixFactorization_extend_isSuccLimit`.
- Q5: checked — declaration lines 282–328, span 47 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.extendI`

- Q1: checked — The first natural transformation in an extension. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:230`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; {I J' : MorphismProperty C}; (d : FactorizationOn φ (Set.Iio j)); [inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]; [inst_3 : Limits.HasPushouts C]; (hf : I.MapFactorizationData J' d.corner). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `extendI_app_of_lt`; `extendI_app_top`; `extend`.
- Q5: checked — declaration lines 230–239, span 10 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.extendI_app_of_lt`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:247`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - `(hs : s < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; {I J' : MorphismProperty C}; (d : FactorizationOn φ (Set.Iio j)); [inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]; [inst_3 : Limits.HasPushouts C]; (hf : I.MapFactorizationData J' d.corner); (s : J); (hs : s < j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `extend`; `restrictIic_extend`.
- Q5: checked — declaration lines 247–254, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.extendI_app_top`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:263`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; {I J' : MorphismProperty C}; (d : FactorizationOn φ (Set.Iio j)); [inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]; [inst_3 : Limits.HasPushouts C]; (hf : I.MapFactorizationData J' d.corner). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `extend`; `inl_totalCorner`.
- Q5: checked — declaration lines 263–272, span 10 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.extendP`

- Q1: checked — The second natural transformation in an extension. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:240`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; {I J' : MorphismProperty C}; (d : FactorizationOn φ (Set.Iio j)); [inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]; [inst_3 : Limits.HasPushouts C]; (hf : I.MapFactorizationData J' d.corner). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `extendP_app_of_lt`; `extendP_app_top`; `extend`.
- Q5: checked — declaration lines 240–246, span 7 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.extendP_app_of_lt`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:255`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - `(hs : s < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; {I J' : MorphismProperty C}; (d : FactorizationOn φ (Set.Iio j)); [inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]; [inst_3 : Limits.HasPushouts C]; (hf : I.MapFactorizationData J' d.corner); (s : J); (hs : s < j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `extend`; `restrictIic_extend`.
- Q5: checked — declaration lines 255–262, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.extendP_app_top`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:273`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; {I J' : MorphismProperty C}; (d : FactorizationOn φ (Set.Iio j)); [inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]; [inst_3 : Limits.HasPushouts C]; (hf : I.MapFactorizationData J' d.corner). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `extend`; `totalP_mem`.
- Q5: checked — declaration lines 273–281, span 9 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.fac_app`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:62`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `s`, `d`, `a` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {s : Set J}; (d : FactorizationOn φ s); (a : ↑s). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `restrictIic`; `glue`; `restrictIicOfLT`.
- Q5: checked — declaration lines 62–66, span 5 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.inr_corner_comp`

- Q1: checked — The second corner leg computes the old second factor at every earlier stage. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:185`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hs : s < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (d : FactorizationOn φ (Set.Iio j)); [inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]; [inst_3 : Limits.HasPushouts C]; (s : J); (hs : s < j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `compatible_p`.
- Q5: checked — declaration lines 185–205, span 21 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.newCocone`

- Q1: checked — The cocone appended after factoring the upstream corner. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:129`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; {I J' : MorphismProperty C}; (d : FactorizationOn φ (Set.Iio j)); [inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]; [inst_3 : Limits.HasPushouts C]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `compatible_i`; `compatible_p`; `extendI`.
- Q5: checked — declaration lines 129–160, span 32 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.pushout_inl_corner`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:107`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (d : FactorizationOn φ (Set.Iio j)); [inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]; [inst_3 : Limits.HasPushouts C]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `extend`.
- Q5: checked — declaration lines 107–116, span 10 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.pushout_inr_corner`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:117`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (d : FactorizationOn φ (Set.Iio j)); [inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]; [inst_3 : Limits.HasPushouts C]. No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 117–128, span 12 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.targetCocone`

- Q1: checked — The cocone over the previous intermediate diagram with point `Y.obj j`. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:67`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (d : FactorizationOn φ (Set.Iio j)). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `topI`; `topI_app_top`; `corner`.
- Q5: checked — declaration lines 67–78, span 12 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.topI`

- Q1: checked — The first factor of a strict-prefix factorization, extended to the top of `Set.Iic j`. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:83`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (d : FactorizationOn φ (Set.Iio j)). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `topI_app_top`; `corner`; `pushout_inl_corner`.
- Q5: checked — declaration lines 83–92, span 10 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.topI_app_top`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:93`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (d : FactorizationOn φ (Set.Iio j)). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `extend`.
- Q5: checked — declaration lines 93–98, span 6 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.topIio`

- Q1: checked — A strict lower element regarded as an element below the top of `Set.Iic j`. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:79`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `j`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {j : J}; (s : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `newCocone`; `compatible_i`; `inr_corner_comp`.
- Q5: checked — declaration lines 79–82, span 4 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.subsetDiagram`

- Q1: checked — Restrict a diagram to a subset of its index type. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:33`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `glueI`; `glueP`; `subsetDiagram_map`.
- Q5: checked — declaration lines 33–35, span 3 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.subsetDiagram_map`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:36`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X`, `s`, `a b`, `f` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; (X : Functor J C); (s : Set J); {a b : ↑s}; (f : a ⟶ b). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `targetCocone`.
- Q5: checked — declaration lines 36–41, span 6 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Factorization.subsetMap`

- Q1: checked — Restrict a natural transformation to a subset of its index type. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Factorization.lean:42`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `X ⟶ Y`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; (X ⟶ Y); (s : Set J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `FactorizationOn`; `LiftOn`.
- Q5: checked — declaration lines 42–47, span 6 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.hasFactorization_reedyLeft_nonempty`

- Q1: checked — Recursive factorization supplies the Reedy/levelwise weak factorization classes. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:639`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[OrderBot J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[SuccOrder J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[WellFoundedLT J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[inst_4 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_5 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_6 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[I.HasFactorization J' : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[I.RespectsIso : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[J'.RespectsIso : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - data/parameters `J`, `C`, `I J'` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; [OrderBot J]; [SuccOrder J]; [WellFoundedLT J]; {C : Type u_3}; [inst_4 : Category.{u_2, u_3} C]; [inst_5 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_6 : Limits.HasPushouts C]; {I J' : MorphismProperty C}; [I.HasFactorization J']; [I.RespectsIso]; [J'.RespectsIso]. No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 639–645, span 7 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.iicTopLatchingObjIso_hom_latchingMap`

- Q1: checked — The source comparison commutes with the two upstream latching maps. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:318`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - data/parameters `J`, `C`, `X`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; (X : Functor J C); (j : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `totalStageIsPushout`.
- Q5: checked — declaration lines 318–335, span 18 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.iicTopLatchingObjIso_hom_latchingObjMap_totalI`

- Q1: checked — The comparisons commute with the latching maps induced by the first factor. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:368`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - there are no binders in the elaborated signature
- Q4: checked — section variables and explicit/instance binders are exactly: none. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `totalStageIsPushout`.
- Q5: checked — declaration lines 368–405, span 38 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.inl_totalCorner`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:474`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' (FactorizationOn.prefixFactorization x j).corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - `(hx : ↑x (Opposite.op j) = (FactorizationOn.prefixFactorization x j).extend hf)`: the stage/extension identification used to transport the appended object and its maps
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_3 : Limits.HasPushouts C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {I J' : MorphismProperty C}; (x : ↑(factorizationPresheaf φ).sections); (j : J); (hf : I.MapFactorizationData J' (FactorizationOn.prefixFactorization x j).corner); (hx : ↑x (Opposite.op j) = (FactorizationOn.prefixFactorization x j).extend hf). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `totalCorner_eq_relativeLatchingMap`.
- Q5: checked — declaration lines 474–488, span 15 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.inl_totalRelativeObjIso_hom`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:431`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_3 : Limits.HasPushouts C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections); (j : J). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 431–442, span 12 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.inr_totalCorner`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:534`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' (FactorizationOn.prefixFactorization x j).corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - `(hx : ↑x (Opposite.op j) = (FactorizationOn.prefixFactorization x j).extend hf)`: the stage/extension identification used to transport the appended object and its maps
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_3 : Limits.HasPushouts C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {I J' : MorphismProperty C}; (x : ↑(factorizationPresheaf φ).sections); (j : J); (hf : I.MapFactorizationData J' (FactorizationOn.prefixFactorization x j).corner); (hx : ↑x (Opposite.op j) = (FactorizationOn.prefixFactorization x j).extend hf). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `totalCorner_eq_relativeLatchingMap`.
- Q5: checked — declaration lines 534–579, span 46 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.inr_totalRelativeObjIso_hom`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:443`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_3 : Limits.HasPushouts C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections); (j : J). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 443–455, span 13 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.prefixFactorization`

- Q1: checked — The strict-prefix factorization determined by a global section. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:43`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `prefixFactorization_restrictIicOfLT`; `transfiniteSection_eq_prefixFactorization_extend_isMin`; `transfiniteSection_eq_prefixFactorization_extend_succ`.
- Q5: checked — declaration lines 43–49, span 7 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.prefixFactorization_restrictIicOfLT`

- Q1: checked — The canonical strict prefix restricts to the corresponding global stage. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:50`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(hi : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `i j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections); {i j : J}; (hi : i < j). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 50–53, span 4 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.prefixSection`

- Q1: checked — Restrict a global recursive section to the stages below `j`. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:35`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `prefixFactorization`; `prefixFactorization_restrictIicOfLT`; `transfiniteSection_eq_prefixFactorization_extend_succ`.
- Q5: checked — declaration lines 35–42, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.recursiveFactorization`

- Q1: checked — The named factorization obtained by transfinite recursion. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:629`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[OrderBot J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[SuccOrder J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[WellFoundedLT J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[inst_4 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_5 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_6 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[I.HasFactorization J' : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[I.RespectsIso : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[J'.RespectsIso : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; [OrderBot J]; [SuccOrder J]; [WellFoundedLT J]; {C : Type u_3}; [inst_4 : Category.{u_2, u_3} C]; [inst_5 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_6 : Limits.HasPushouts C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {I J' : MorphismProperty C}; [I.HasFactorization J']; [I.RespectsIso]; [J'.RespectsIso]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `hasFactorization_reedyLeft_nonempty`.
- Q5: checked — declaration lines 629–638, span 10 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.restrictionMap_totalI`

- Q1: checked — Restricting the first global map agrees with the first map of its glued prefix. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:273`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections); (j : J). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 273–277, span 5 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.restriction_totalZ`

- Q1: checked — Restricting the global intermediate diagram to a strict prefix agrees with its glued prefix. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:266`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections); (j : J). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 266–272, span 7 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.totalCompareObj`

- Q1: checked — Equality of intermediate objects coming from compatibility of a global section. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:154`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `i j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections); {i j : J}; (h : i ≤ j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `total_stage_Z_map_to_top`; `total_stage_i_app`; `total_stage_p_app`.
- Q5: checked — declaration lines 154–161, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.totalCorner`

- Q1: checked — The upstream relative-latching corner of the first global map at one stage. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:464`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' (FactorizationOn.prefixFactorization x j).corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_3 : Limits.HasPushouts C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {I J' : MorphismProperty C}; (x : ↑(factorizationPresheaf φ).sections); (j : J); (hf : I.MapFactorizationData J' (FactorizationOn.prefixFactorization x j).corner). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `inl_totalCorner`; `inr_totalCorner`; `totalCorner_eq_relativeLatchingMap`.
- Q5: checked — declaration lines 464–473, span 10 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.totalCorner_eq_relativeLatchingMap`

- Q1: checked — The stage corner is the upstream relative-latching map. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:580`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' (FactorizationOn.prefixFactorization x j).corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - `(hx : ↑x (Opposite.op j) = (FactorizationOn.prefixFactorization x j).extend hf)`: the stage/extension identification used to transport the appended object and its maps
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_3 : Limits.HasPushouts C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {I J' : MorphismProperty C}; (x : ↑(factorizationPresheaf φ).sections); (j : J); (hf : I.MapFactorizationData J' (FactorizationOn.prefixFactorization x j).corner); (hx : ↑x (Opposite.op j) = (FactorizationOn.prefixFactorization x j).extend hf). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `totalI_reedyLeft`.
- Q5: checked — declaration lines 580–589, span 10 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.totalI`

- Q1: checked — The first natural transformation determined by a global section. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:221`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `x` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `totalI_comp_totalP`; `restrictionMap_totalI`; `totalI_app_iicTop`.
- Q5: checked — declaration lines 221–238, span 18 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.totalI_comp_totalP`

- Q1: checked — The two global maps form a factorization. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:257`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `x` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `recursiveFactorization`.
- Q5: checked — declaration lines 257–265, span 9 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.totalI_reedyLeft`

- Q1: checked — The first map of the recursive global factorization is in the Reedy left class. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:590`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : OrderBot J]`: used for the bottom stage and the empty strict prefix in this declaration
  - `[inst_2 : SuccOrder J]`: used for successor-stage reindexing and the successor case of the recursion
  - `[inst_3 : WellFoundedLT J]`: used for the transfinite recursion/section existence theorem
  - `[inst_4 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_5 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_6 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[inst_7 : I.HasFactorization J']`: used to choose `factorizationData` for the stage corner in the proof
  - `[I.RespectsIso : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; [inst_1 : OrderBot J]; [inst_2 : SuccOrder J]; [inst_3 : WellFoundedLT J]; {C : Type u_3}; [inst_4 : Category.{u_2, u_3} C]; [inst_5 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_6 : Limits.HasPushouts C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {I J' : MorphismProperty C}; [inst_7 : I.HasFactorization J']; [I.RespectsIso]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `recursiveFactorization`.
- Q5: checked — declaration lines 590–611, span 22 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.totalP`

- Q1: checked — The second natural transformation determined by a global section. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:239`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `x` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `totalI_comp_totalP`; `totalP_mem`; `recursiveFactorization`.
- Q5: checked — declaration lines 239–256, span 18 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.totalP_mem`

- Q1: checked — The second map of the recursive global factorization is levelwise in `J'`. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:612`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : OrderBot J]`: used for the bottom stage and the empty strict prefix in this declaration
  - `[inst_2 : SuccOrder J]`: used for successor-stage reindexing and the successor case of the recursion
  - `[inst_3 : WellFoundedLT J]`: used for the transfinite recursion/section existence theorem
  - `[inst_4 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_5 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_6 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[inst_7 : I.HasFactorization J']`: used to choose `factorizationData` for the stage corner in the proof
  - `[J'.RespectsIso : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; [inst_1 : OrderBot J]; [inst_2 : SuccOrder J]; [inst_3 : WellFoundedLT J]; {C : Type u_3}; [inst_4 : Category.{u_2, u_3} C]; [inst_5 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_6 : Limits.HasPushouts C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {I J' : MorphismProperty C}; [inst_7 : I.HasFactorization J']; [J'.RespectsIso]; (j : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `recursiveFactorization`.
- Q5: checked — declaration lines 612–628, span 17 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.totalRelativeObjIso`

- Q1: checked — The global and interval-stage relative-latching objects are isomorphic. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:423`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_3 : Limits.HasPushouts C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections); (j : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `inl_totalRelativeObjIso_hom`; `inr_totalRelativeObjIso_hom`; `totalCorner`.
- Q5: checked — declaration lines 423–430, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.totalStageIsPushout`

- Q1: checked — The global pushout also presents the interval stage's relative-latching span. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:406`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_3 : Limits.HasPushouts C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections); (j : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `totalRelativeObjIso`; `inl_totalRelativeObjIso_hom`; `inr_totalRelativeObjIso_hom`.
- Q5: checked — declaration lines 406–422, span 17 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.totalStageIso`

- Q1: checked — Comparison between the appended intermediate object and the corresponding global stage. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:456`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' (FactorizationOn.prefixFactorization x j).corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_3 : Limits.HasPushouts C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {I J' : MorphismProperty C}; (x : ↑(factorizationPresheaf φ).sections); (j : J); (hf : I.MapFactorizationData J' (FactorizationOn.prefixFactorization x j).corner). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `totalCorner`; `inl_totalCorner`; `inr_totalCorner`.
- Q5: checked — declaration lines 456–463, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.totalTargetLatchingDiagramIso`

- Q1: checked — The target latching diagrams agree under the closed-interval index comparison. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:278`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections); (j : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `totalTargetLatchingObjIso`.
- Q5: checked — declaration lines 278–292, span 15 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.totalTargetLatchingObjIso`

- Q1: checked — The intermediate latching objects agree under the closed-interval index comparison. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:293`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections); (j : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `ι_totalTargetLatchingObjIso_hom`; `iicTopLatchingObjIso_hom_latchingObjMap_totalI`; `totalStageIsPushout`.
- Q5: checked — declaration lines 293–301, span 9 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.totalZ`

- Q1: checked — The intermediate diagram determined by a global section of interval factorizations. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:202`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `totalI`; `totalP`; `restriction_totalZ`.
- Q5: checked — declaration lines 202–220, span 19 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.total_stage_Z_map_to_top`

- Q1: checked — Compatibility of a map to the current top at two global stages. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:162`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(hij : i ≤ j)`: this exact compatibility, equality, order, or stage-case hypothesis is used in the displayed statement or proof
  - `(hjk : j ≤ k)`: this exact compatibility, equality, order, or stage-case hypothesis is used in the displayed statement or proof
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `i j k` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections); {i j k : J}; (hij : i ≤ j); (hjk : j ≤ k). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `totalZ`.
- Q5: checked — declaration lines 162–175, span 14 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.total_stage_i_app`

- Q1: checked — Compatibility of the first map at two global stages. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:176`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `i j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections); {i j : J}; (h : i ≤ j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `totalI`.
- Q5: checked — declaration lines 176–188, span 13 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.total_stage_p_app`

- Q1: checked — Compatibility of the second map at two global stages. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:189`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `i j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections); {i j : J}; (h : i ≤ j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `totalP`.
- Q5: checked — declaration lines 189–201, span 13 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.transfiniteSection_eq_prefixFactorization_extend`

- Q1: checked — Every stage of the recursive factorization is obtained by extending its canonical strict prefix. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:141`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - there are no binders in the elaborated signature
- Q4: checked — section variables and explicit/instance binders are exactly: none. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `totalI_reedyLeft`; `totalP_mem`.
- Q5: checked — declaration lines 141–153, span 13 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.ι_totalTargetLatchingObjIso_hom`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:302`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j`, `u` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections); (j : J); (u : (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `iicTopLatchingObjIso_hom_latchingObjMap_totalI`.
- Q5: checked — declaration lines 302–317, span 16 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.inv_ι_totalTargetLatchingObjIso_hom_latchingMap`

- Q1: checked — The target comparison reduces a global latching leg to the global transition map. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:489`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; {X Y : J ⥤ C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections); (j : J); (s : ↑(Set.Iio ⟨j, ⋯⟩)). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `inr_totalCorner`.
- Q5: checked — declaration lines 489–507, span 19 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.newCocone_ι_app_heq`

- Q1: checked — A strict-prefix `newCocone` leg is the corresponding upstream corner leg. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:508`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'`, `j`, `d`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_3 : HasPushouts C]; {X Y : J ⥤ C}; {φ : X ⟶ Y}; {I J' : MorphismProperty C}; {j : J}; (d : FactorizationOn φ (Set.Iio j)); (hf : I.MapFactorizationData J' d.corner); (s : ↑(Set.Iio ⟨j, ⋯⟩)). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `inr_totalCorner`.
- Q5: checked — declaration lines 508–533, span 26 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.totalI_app_iicTop`

- Q1: checked — The global first factor agrees with `topI` followed by the target comparison. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:336`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j`, `u` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : J ⥤ C}; {φ : X ⟶ Y}; (x : ↑(factorizationPresheaf φ).sections); (j : J); (u : (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `iicTopLatchingObjIso_hom_latchingObjMap_totalI`.
- Q5: checked — declaration lines 336–367, span 32 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.transfiniteSection_eq_prefixFactorization_extend_isMin`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:54`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : OrderBot J]`: used for the bottom stage and the empty strict prefix in this declaration
  - `[inst_2 : SuccOrder J]`: used for successor-stage reindexing and the successor case of the recursion
  - `[inst_3 : WellFoundedLT J]`: used for the transfinite recursion/section existence theorem
  - `[inst_4 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_5 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_6 : HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[inst_7 : I.HasFactorization J']`: used to choose `factorizationData` for the stage corner in the proof
  - `(result premise : IsMin j)`: the exact successor, minimum, or limit stage-case premise used by this branch of the recursion
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; [inst_1 : OrderBot J]; [inst_2 : SuccOrder J]; [inst_3 : WellFoundedLT J]; {C : Type u_3}; [inst_4 : Category.{u_2, u_3} C]; [inst_5 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_6 : HasPushouts C]; {X Y : J ⥤ C}; {φ : X ⟶ Y}; {I J' : MorphismProperty C}; [inst_7 : I.HasFactorization J']; (j : J); result-level premises: IsMin j. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `transfiniteSection_eq_prefixFactorization_extend`.
- Q5: checked — declaration lines 54–82, span 29 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.transfiniteSection_eq_prefixFactorization_extend_isSuccLimit`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:110`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : OrderBot J]`: used for the bottom stage and the empty strict prefix in this declaration
  - `[inst_2 : SuccOrder J]`: used for successor-stage reindexing and the successor case of the recursion
  - `[inst_3 : WellFoundedLT J]`: used for the transfinite recursion/section existence theorem
  - `[inst_4 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_5 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_6 : HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[inst_7 : I.HasFactorization J']`: used to choose `factorizationData` for the stage corner in the proof
  - `(result premise : Order.IsSuccLimit j)`: the exact successor, minimum, or limit stage-case premise used by this branch of the recursion
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; [inst_1 : OrderBot J]; [inst_2 : SuccOrder J]; [inst_3 : WellFoundedLT J]; {C : Type u_3}; [inst_4 : Category.{u_2, u_3} C]; [inst_5 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_6 : HasPushouts C]; {X Y : J ⥤ C}; {φ : X ⟶ Y}; {I J' : MorphismProperty C}; [inst_7 : I.HasFactorization J']; (j : J); result-level premises: Order.IsSuccLimit j. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `transfiniteSection_eq_prefixFactorization_extend`.
- Q5: checked — declaration lines 110–140, span 31 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationAssembly.transfiniteSection_eq_prefixFactorization_extend_succ`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationAssembly.lean:83`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : OrderBot J]`: used for the bottom stage and the empty strict prefix in this declaration
  - `[inst_2 : SuccOrder J]`: used for successor-stage reindexing and the successor case of the recursion
  - `[inst_3 : WellFoundedLT J]`: used for the transfinite recursion/section existence theorem
  - `[inst_4 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_5 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_6 : HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[inst_7 : I.HasFactorization J']`: used to choose `factorizationData` for the stage corner in the proof
  - `(result premise : ¬IsMax j)`: the exact successor, minimum, or limit stage-case premise used by this branch of the recursion
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; [inst_1 : OrderBot J]; [inst_2 : SuccOrder J]; [inst_3 : WellFoundedLT J]; {C : Type u_3}; [inst_4 : Category.{u_2, u_3} C]; [inst_5 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_6 : HasPushouts C]; {X Y : J ⥤ C}; {φ : X ⟶ Y}; {I J' : MorphismProperty C}; [inst_7 : I.HasFactorization J']; (j : J); result-level premises: ¬IsMax j. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `transfiniteSection_eq_prefixFactorization_extend`.
- Q5: checked — declaration lines 83–109, span 27 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationRecursion.closedSection`

- Q1: checked — The previous section determined by a factorization at a successor's predecessor. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationRecursion.lean:116`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : SuccOrder J]`: used for successor-stage reindexing and the successor case of the recursion
  - data/parameters `J`, `C`, `X Y`, `φ`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; [inst_2 : SuccOrder J]; {j : J}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `transfiniteSection_eq_prefixFactorization_extend_succ`; `inductionData`.
- Q5: checked — declaration lines 116–124, span 9 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationRecursion.empty`

- Q1: checked — The empty factorization below the least stage. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationRecursion.lean:81`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : OrderBot J]`: used for the bottom stage and the empty strict prefix in this declaration
  - data/parameters `J`, `C`, `X Y`, `φ` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; [inst_2 : OrderBot J]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `transfiniteSection_eq_prefixFactorization_extend_isMin`; `initial`.
- Q5: checked — declaration lines 81–102, span 22 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationRecursion.inductionData`

- Q1: checked — Successor and limit data for constructing a factorization by transfinite recursion. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationRecursion.lean:130`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : SuccOrder J]`: used for successor-stage reindexing and the successor case of the recursion
  - `[CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[CategoryTheory.Limits.HasPushouts C : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[I.HasFactorization J' : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {I J' : MorphismProperty C}; [inst_2 : SuccOrder J]; [Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [Limits.HasPushouts C]; [I.HasFactorization J']. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `transfiniteSection_eq_prefixFactorization_extend_isMin`; `transfiniteSection_eq_prefixFactorization_extend_succ`; `transfiniteSection_eq_prefixFactorization_extend_isSuccLimit`.
- Q5: checked — declaration lines 130–151, span 22 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationRecursion.initial`

- Q1: checked — The base factorization at the least stage. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationRecursion.lean:125`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : OrderBot J]`: used for the bottom stage and the empty strict prefix in this declaration
  - `[CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[CategoryTheory.Limits.HasPushouts C : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[I.HasFactorization J' : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {I J' : MorphismProperty C}; [inst_2 : OrderBot J]; [Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [Limits.HasPushouts C]; [I.HasFactorization J']. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `transfiniteSection_eq_prefixFactorization_extend_isMin`; `transfiniteSection_eq_prefixFactorization_extend_succ`; `transfiniteSection_eq_prefixFactorization_extend_isSuccLimit`.
- Q5: checked — declaration lines 125–129, span 5 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationRecursion.reindexSucc`

- Q1: checked — Reindex a factorization on a closed interval to its successor's strict interval. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationRecursion.lean:103`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : SuccOrder J]`: used for successor-stage reindexing and the successor case of the recursion
  - data/parameters `J`, `C`, `X Y`, `φ`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; [inst_2 : SuccOrder J]; {j : J}. No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 103–115, span 13 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationRecursion.restrictIic_extend`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationRecursion.lean:32`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - `(hi : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; {I J' : MorphismProperty C}; (d : FactorizationOn φ (Set.Iio j)); [inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]; [inst_3 : Limits.HasPushouts C]; (hf : I.MapFactorizationData J' d.corner); {i : J}; (hi : i < j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `inductionData`.
- Q5: checked — declaration lines 32–80, span 49 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `FactorizationRecursion.transfiniteSection`

- Q1: checked — The compatible family of interval factorizations chosen by transfinite recursion. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/FactorizationRecursion.lean:152`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[OrderBot J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[SuccOrder J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[WellFoundedLT J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[CategoryTheory.Limits.HasPushouts C : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[I.HasFactorization J' : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {I J' : MorphismProperty C}; [OrderBot J]; [SuccOrder J]; [WellFoundedLT J]; [Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [Limits.HasPushouts C]; [I.HasFactorization J']. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `transfiniteSection_eq_prefixFactorization_extend_isMin`; `transfiniteSection_eq_prefixFactorization_extend_succ`; `transfiniteSection_eq_prefixFactorization_extend_isSuccLimit`.
- Q5: checked — declaration lines 152–158, span 7 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.Compatible`

- Q1: checked — Compatibility needed at the appended vertex. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:141`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `j`, `Y`, `Z`, `Z ⟶ HomotopicalAlgebra.Projective.WellOrder.restriction Y j`, `c`, `c.pt ⟶ Y.obj j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {j : J}; {Y : Functor J C}; {Z : Functor (↑(Set.Iio j)) C}; (Z ⟶ restriction Y j); (c : Limits.Cocone Z); (c.pt ⟶ Y.obj j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `compatible_p`; `naturality`; `fromLast`.
- Q5: checked — declaration lines 141–143, span 3 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.app`

- Q1: checked — The components of a natural transformation out of an appended cocone. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:132`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(hi : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `j`, `Y`, `Z`, `Z ⟶ HomotopicalAlgebra.Projective.WellOrder.restriction Y j`, `c`, `c.pt ⟶ Y.obj j`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {j : J}; {Y : Functor J C}; {Z : Functor (↑(Set.Iio j)) C}; (Z ⟶ restriction Y j); (c : Limits.Cocone Z); (c.pt ⟶ Y.obj j); (i : J); (hi : i ≤ j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `naturality`; `fromLast`; `fromLast_app_of_lt`.
- Q5: checked — declaration lines 132–140, span 9 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.naturality`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:144`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(result premise : FromLast.Compatible τ c top)`: the exact cocone compatibility premise required to define the displayed appended natural transformation
  - data/parameters `J`, `C`, `j`, `Y`, `Z`, `τ`, `c`, `top` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {j : J}; {Y : Functor J C}; {Z : Functor (↑(Set.Iio j)) C}; (τ : Z ⟶ restriction Y j); (c : Limits.Cocone Z); (top : c.pt ⟶ Y.obj j); result-level premises: FromLast.Compatible τ c top. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `fromLast`.
- Q5: checked — declaration lines 144–168, span 25 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.Compatible`

- Q1: checked — Compatibility needed at the appended vertex. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:91`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `j`, `X`, `Z`, `HomotopicalAlgebra.Projective.WellOrder.restriction X j ⟶ Z`, `c`, `X.obj j ⟶ c.pt` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {j : J}; {X : Functor J C}; {Z : Functor (↑(Set.Iio j)) C}; (restriction X j ⟶ Z); (c : Limits.Cocone Z); (X.obj j ⟶ c.pt). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `compatible_i`; `naturality`; `toLast`.
- Q5: checked — declaration lines 91–93, span 3 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.app`

- Q1: checked — The components of a natural transformation into an appended cocone. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:82`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(hi : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `j`, `X`, `Z`, `HomotopicalAlgebra.Projective.WellOrder.restriction X j ⟶ Z`, `c`, `X.obj j ⟶ c.pt`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {j : J}; {X : Functor J C}; {Z : Functor (↑(Set.Iio j)) C}; (restriction X j ⟶ Z); (c : Limits.Cocone Z); (X.obj j ⟶ c.pt); (i : J); (hi : i ≤ j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `naturality`; `toLast`; `toLast_app_of_lt`.
- Q5: checked — declaration lines 82–90, span 9 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.naturality`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:94`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(result premise : ToLast.Compatible τ c top)`: the exact cocone compatibility premise required to define the displayed appended natural transformation
  - data/parameters `J`, `C`, `j`, `X`, `Z`, `τ`, `c`, `top` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {j : J}; {X : Functor J C}; {Z : Functor (↑(Set.Iio j)) C}; (τ : restriction X j ⟶ Z); (c : Limits.Cocone Z); (top : X.obj j ⟶ c.pt); result-level premises: ToLast.Compatible τ c top. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `toLast`.
- Q5: checked — declaration lines 94–119, span 26 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.fixedCocone`

- Q1: checked — The canonical cocone with last vertex `X.obj j`. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:227`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; (X : Functor J C); (j : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `ofCoconeFixedIso`; `ofCoconeFixedIso_hom_app_of_lt`; `ofCoconeFixedIso_hom_app_top`.
- Q5: checked — declaration lines 227–230, span 4 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.fromLast`

- Q1: checked — Extend a natural transformation out of an appended cocone. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:169`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `j`, `Y`, `Z`, `τ`, `c`, `top` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {j : J}; {Y : Functor J C}; {Z : Functor (↑(Set.Iio j)) C}; (τ : Z ⟶ restriction Y j); (c : Limits.Cocone Z); (top : c.pt ⟶ Y.obj j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `extendP`; `fromLast_app_of_lt`; `fromLast_app_top`.
- Q5: checked — declaration lines 169–183, span 15 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.fromLast_app_of_lt`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:201`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : FromLast.Compatible τ c top)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - `(hi : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `j`, `Y`, `Z`, `τ`, `c`, `top`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {j : J}; {Y : Functor J C}; {Z : Functor (↑(Set.Iio j)) C}; (τ : Z ⟶ restriction Y j); (c : Limits.Cocone Z); (top : c.pt ⟶ Y.obj j); (h : FromLast.Compatible τ c top); (i : J); (hi : i < j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `extendP_app_of_lt`; `ofCoconeFixedIso`; `ofCoconeFixedIso_hom_app_of_lt`.
- Q5: checked — declaration lines 201–208, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.fromLast_app_top`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:209`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : FromLast.Compatible τ c top)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `j`, `Y`, `Z`, `τ`, `c`, `top` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {j : J}; {Y : Functor J C}; {Z : Functor (↑(Set.Iio j)) C}; (τ : Z ⟶ restriction Y j); (c : Limits.Cocone Z); (top : c.pt ⟶ Y.obj j); (h : FromLast.Compatible τ c top). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `extendP_app_top`; `ofCoconeFixedIso_hom_app_top`.
- Q5: checked — declaration lines 209–226, span 18 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.iicDiagram`

- Q1: checked — Restrict an ambient diagram to `Set.Iic j`. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:34`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `topI`; `pushout_inl_corner`; `pushout_inr_corner`.
- Q5: checked — declaration lines 34–37, span 4 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.iicMap`

- Q1: checked — Restrict a natural transformation to `Set.Iic j`. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:38`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `X ⟶ Y`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; (X ⟶ Y); (j : J). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 38–41, span 4 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.iicTopLatchingDiagramIso`

- Q1: checked — The source latching diagrams agree under the closed-interval index comparison. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:42`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; (X : Functor J C); (j : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `iicTopLatchingObjIso`.
- Q5: checked — declaration lines 42–51, span 10 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.iicTopLatchingObjIso`

- Q1: checked — The source latching objects agree under the closed-interval index comparison. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:52`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasColimit ((⊤.latchingDiagram ⟨j, ⋯⟩).comp (iicDiagram X j))]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - data/parameters `J`, `C`, `X`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; (X : Functor J C); (j : J); [inst_2 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]; [inst_3 : Limits.HasColimit ((⊤.latchingDiagram ⟨j, ⋯⟩).comp (iicDiagram X j))]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `iicTopLatchingObjIso_hom_latchingMap`; `iicTopLatchingObjIso_hom_latchingObjMap_totalI`; `totalStageIsPushout`.
- Q5: checked — declaration lines 52–60, span 9 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.ofCoconeFixedIso`

- Q1: checked — Comparison from an appended fixed diagram to the diagram on the closed interval. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:231`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; (X : Functor J C); (j : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `ofCoconeFixedIso_hom_app_of_lt`; `ofCoconeFixedIso_hom_app_top`; `toLastFixed`.
- Q5: checked — declaration lines 231–257, span 27 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.ofCoconeFixedIso_hom_app_of_lt`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:258`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(hi : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X`, `j i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; (X : Functor J C); (j i : J); (hi : i < j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `toLastFixed_app_of_lt`.
- Q5: checked — declaration lines 258–265, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.ofCoconeFixedIso_hom_app_top`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:266`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; (X : Functor J C); (j : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `toLastFixed_app_top`.
- Q5: checked — declaration lines 266–273, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.toLast`

- Q1: checked — Extend a natural transformation into an appended cocone. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:120`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `j`, `X`, `Z`, `τ`, `c`, `top` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {j : J}; {X : Functor J C}; {Z : Functor (↑(Set.Iio j)) C}; (τ : restriction X j ⟶ Z); (c : Limits.Cocone Z); (top : X.obj j ⟶ c.pt). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `topI`; `extendI`; `toLast_app_of_lt`.
- Q5: checked — declaration lines 120–131, span 12 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.toLastFixed`

- Q1: checked — Append a natural transformation between fixed diagrams, without changing its old components. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:274`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `j`, `T X`, `τ`, `top` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {j : J}; {T X : Functor J C}; (τ : restriction T j ⟶ restriction X j); (top : T.obj j ⟶ X.obj j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `toLastFixed_app_of_lt`; `toLastFixed_app_top`; `extend`.
- Q5: checked — declaration lines 274–279, span 6 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.toLastFixed_app_of_lt`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:280`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : ToLast.Compatible τ (fixedCocone X j) top)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - `(hi : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `j`, `T X`, `τ`, `top`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {j : J}; {T X : Functor J C}; (τ : restriction T j ⟶ restriction X j); (top : T.obj j ⟶ X.obj j); (h : ToLast.Compatible τ (fixedCocone X j) top); (i : J); (hi : i < j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `restrictIicOfLT_extend`; `extend`.
- Q5: checked — declaration lines 280–289, span 10 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.toLastFixed_app_top`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:290`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : ToLast.Compatible τ (fixedCocone X j) top)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `j`, `T X`, `τ`, `top` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {j : J}; {T X : Functor J C}; (τ : restriction T j ⟶ restriction X j); (top : T.obj j ⟶ X.obj j); (h : ToLast.Compatible τ (fixedCocone X j) top). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `extend`.
- Q5: checked — declaration lines 290–297, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.toLast_app_of_lt`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:184`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : ToLast.Compatible τ c top)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - `(hi : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `j`, `X`, `Z`, `τ`, `c`, `top`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {j : J}; {X : Functor J C}; {Z : Functor (↑(Set.Iio j)) C}; (τ : restriction X j ⟶ Z); (c : Limits.Cocone Z); (top : X.obj j ⟶ c.pt); (h : ToLast.Compatible τ c top); (i : J); (hi : i < j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `compatible_i`; `extendI_app_of_lt`; `totalI_app_iicTop`.
- Q5: checked — declaration lines 184–191, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.toLast_app_top`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:192`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : ToLast.Compatible τ c top)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `j`, `X`, `Z`, `τ`, `c`, `top` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {j : J}; {X : Functor J C}; {Z : Functor (↑(Set.Iio j)) C}; (τ : restriction X j ⟶ Z); (c : Limits.Cocone Z); (top : X.obj j ⟶ c.pt); (h : ToLast.Compatible τ c top). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `topI_app_top`; `extendI_app_top`; `toLastFixed_app_top`.
- Q5: checked — declaration lines 192–200, span 9 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Interval.ι_iicTopLatchingObjIso_hom`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Interval.lean:61`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasColimit ((⊤.latchingDiagram ⟨j, ⋯⟩).comp (iicDiagram X j))]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - data/parameters `J`, `C`, `X`, `j`, `u` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; (X : Functor J C); (j : J); [inst_2 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]; [inst_3 : Limits.HasColimit ((⊤.latchingDiagram ⟨j, ⋯⟩).comp (iicDiagram X j))]; (u : (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `iicTopLatchingObjIso_hom_latchingMap`; `iicTopLatchingObjIso_hom_latchingObjMap_totalI`.
- Q5: checked — declaration lines 61–81, span 21 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Latching.iicTopIioEquiv`

- Q1: checked — The strict interval below the top of `Set.Iic j` is the strict interval below `j`. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Latching.lean:92`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; (j : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `inr_totalCorner`; `iicTopLatchingEquivalence`.
- Q5: checked — declaration lines 92–99, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Latching.iicTopLatchingEquivalence`

- Q1: checked — Compare upstream latching indices at the top of a closed interval and at its ambient stage. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Latching.lean:100`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; (j : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `totalTargetLatchingDiagramIso`; `totalTargetLatchingObjIso`; `ι_totalTargetLatchingObjIso_hom`.
- Q5: checked — declaration lines 100–108, span 9 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Latching.latchingDiagramIioIso`

- Q1: checked — The two strict-prefix diagrams agree componentwise. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Latching.lean:117`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; (X : Functor J C); (j : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `latchingDiagramIioIso_hom_app`; `latchingDiagramIioIso_inv_app`.
- Q5: checked — declaration lines 117–127, span 11 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Latching.latchingDiagramIioIso_hom_app`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Latching.lean:128`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X`, `j`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; (X : Functor J C); (j : J); (s : ↑(Set.Iio j)). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 128–131, span 4 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Latching.latchingDiagramIioIso_inv_app`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Latching.lean:132`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X`, `j`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; (X : Functor J C); (j : J); (s : ↑(Set.Iio j)). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 132–135, span 4 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Latching.latchingIndexIioEquivalence`

- Q1: checked — The single equivalence identifying strict intervals and upstream latching indices. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Latching.lean:66`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; (j : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `newCocone`; `compatible_i`; `inr_corner_comp`.
- Q5: checked — declaration lines 66–84, span 19 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Latching.latchingIndexIioEquivalence_functor_obj_inverse_obj`

- Q1: checked — Every upstream latching index is the image of its recovered strict-prefix element. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Latching.lean:109`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `j`, `u` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; (j : J); (u : (⊤.latchingIndex j).FullSubcategory). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `inr_totalCorner`.
- Q5: checked — declaration lines 109–116, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Latching.latchingIndexIioEquivalence_inverse_obj_functor_obj`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Latching.lean:85`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `j`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; (j : J); (s : ↑(Set.Iio j)). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 85–91, span 7 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Latching.latchingIndexIioFunctor`

- Q1: checked — The strict initial segment as the upstream latching indexing category. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Latching.lean:42`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; (j : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `compatible_i`; `inr_corner_comp`; `compatible_p`.
- Q5: checked — declaration lines 42–54, span 13 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Latching.latchingIndexIioInverse`

- Q1: checked — Recover a strict lower element from an upstream latching index. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Latching.lean:55`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; (j : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `inr_totalCorner`; `latchingIndexIioEquivalence`.
- Q5: checked — declaration lines 55–65, span 11 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Latching.restriction`

- Q1: checked — The strict initial segment of a diagram below `t`. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Latching.lean:33`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `glueL`; `glueI`; `glueP`.
- Q5: checked — declaration lines 33–36, span 4 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Latching.restrictionMap`

- Q1: checked — The natural transformation induced on strict initial segments. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Latching.lean:37`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `S T`, `S ⟶ T`, `t` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T : Functor J C}; (S ⟶ T); (t : J). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `restrictionMap_totalI`.
- Q5: checked — declaration lines 37–41, span 5 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Lifting.LiftOn`

- Q1: checked — A diagonal lift on a subset, with fixed global square boundaries. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Lifting.lean:34`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; (φ : S ⟶ T); (π : X ⟶ Y); (a : S ⟶ X); (b : T ⟶ Y). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `restrictIic`; `restrictIic_l_app`; `empty`.
- Q5: checked — declaration lines 34–46, span 13 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Lifting.compatible_newLift`

- Q1: checked — Compatibility of the upstream lift with all earlier components. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Lifting.lean:142`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - `(hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))`: the supplied lifting property used to choose the new diagonal lift
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasPushouts C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}; (d : LiftOn φ π a b sq (Set.Iio j)); [inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]; [inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]; [inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]; (hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j)). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `extend`; `extend_l_app`.
- Q5: checked — declaration lines 142–170, span 29 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Lifting.cornerSquare`

- Q1: checked — The upstream corner lifting square at the new stage. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Lifting.lean:90`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasPushouts C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}; (d : LiftOn φ π a b sq (Set.Iio j)); [inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]; [inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]; [inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `newLift`; `corner_newLift`; `newLift_fac_right`.
- Q5: checked — declaration lines 90–112, span 23 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Lifting.corner_newLift`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Lifting.lean:122`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - `(hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))`: the supplied lifting property used to choose the new diagonal lift
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasPushouts C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}; (d : LiftOn φ π a b sq (Set.Iio j)); [inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]; [inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]; [inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]; (hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j)). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `compatible_newLift`; `extend`.
- Q5: checked — declaration lines 122–131, span 10 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Lifting.extend`

- Q1: checked — Extend a diagonal lift through one upstream relative-latching lifting problem. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Lifting.lean:171`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasPushouts C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `restrictIicOfLT_extend`; `initial`; `inductionData`.
- Q5: checked — declaration lines 171–199, span 29 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Lifting.extend_l_app`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Lifting.lean:200`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - `(hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))`: the supplied lifting property used to choose the new diagonal lift
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `d`, `k` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasPushouts C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}; (d : LiftOn φ π a b sq (Set.Iio j)); [inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]; [inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]; [inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]; (hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j)); (k : ↑(Set.Iic j)). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `restrictIicOfLT_extend`.
- Q5: checked — declaration lines 200–211, span 12 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Lifting.inl_upper`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Lifting.lean:72`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasPushouts C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}; (d : LiftOn φ π a b sq (Set.Iio j)); [inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]; [inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]; [inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `cornerSquare`; `extend`.
- Q5: checked — declaration lines 72–80, span 9 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Lifting.inr_upper`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Lifting.lean:81`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasPushouts C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}; (d : LiftOn φ π a b sq (Set.Iio j)); [inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]; [inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]; [inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `cornerSquare`; `compatible_newLift`.
- Q5: checked — declaration lines 81–89, span 9 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Lifting.newLift`

- Q1: checked — The chosen lift of the upstream corner square. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Lifting.lean:113`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasPushouts C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `corner_newLift`; `newLift_fac_right`; `compatible_newLift`.
- Q5: checked — declaration lines 113–121, span 9 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Lifting.newLift_fac_right`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Lifting.lean:132`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - `(hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))`: the supplied lifting property used to choose the new diagonal lift
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasPushouts C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}; (d : LiftOn φ π a b sq (Set.Iio j)); [inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]; [inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]; [inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]; (hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j)). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `extend`.
- Q5: checked — declaration lines 132–141, span 10 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Lifting.reindex`

- Q1: checked — Reindex a natural transformation on a strict interval to upstream latching indices. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Lifting.lean:47`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `j`, `S T`, `HomotopicalAlgebra.Projective.WellOrder.subsetDiagram S (Set.Iio j) ⟶
                HomotopicalAlgebra.Projective.WellOrder.subsetDiagram T (Set.Iio j)` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {j : J}; {S T : Functor J C}; (subsetDiagram S (Set.Iio j) ⟶ subsetDiagram T (Set.Iio j)). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `upper`; `inr_upper`; `cornerSquare`.
- Q5: checked — declaration lines 47–53, span 7 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Lifting.upper`

- Q1: checked — The upper map of the upstream corner lifting square at the new stage. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Lifting.lean:54`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; [inst_2 : Limits.HasPushouts C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `inl_upper`; `inr_upper`; `cornerSquare`.
- Q5: checked — declaration lines 54–71, span 18 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.compareObj`

- Q1: checked — Equality of intermediate objects coming from compatibility of a section. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:449`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i₁ ≤ i₂)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x`, `i₁ i₂` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (x : ↑(⋯.functor.op.comp (factorizationPresheaf φ)).sections); {i₁ i₂ : ↑(Set.Iio j)}; (h : i₁ ≤ i₂). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `stage_Z_map_to_top`; `stage_i_app`; `stage_p_app`.
- Q5: checked — declaration lines 449–456, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.congr_Z_map`

- Q1: checked — Congruence of the intermediate diagram at a component map. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:430`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : d = d')`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `s`, `d d'`, `a b`, `f` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {s : Set J}; {d d' : FactorizationOn φ s}; (h : d = d'); {a b : ↑s}; (f : a ⟶ b). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `stage_Z_map_to_top`; `total_stage_Z_map_to_top`; `inr_totalCorner`.
- Q5: checked — declaration lines 430–436, span 7 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.congr_i_app`

- Q1: checked — Congruence of the first factorization map at a component. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:437`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : d = d')`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `s`, `d d'`, `a` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {s : Set J}; {d d' : FactorizationOn φ s}; (h : d = d'); (a : ↑s). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `stage_i_app`; `total_stage_i_app`; `inl_totalCorner`.
- Q5: checked — declaration lines 437–442, span 6 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.congr_p_app`

- Q1: checked — Congruence of the second factorization map at a component. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:443`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : d = d')`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `s`, `d d'`, `a` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {s : Set J}; {d d' : FactorizationOn φ s}; (h : d = d'); (a : ↑s). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `stage_p_app`; `total_stage_p_app`.
- Q5: checked — declaration lines 443–448, span 6 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.glue`

- Q1: checked — Glue a compatible family of factorizations on a strict interval. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:552`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `glue_i_app`; `glue_p_app`; `restrictIicOfLT_glue`.
- Q5: checked — declaration lines 552–564, span 13 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.glueI`

- Q1: checked — Glue the first factorization map. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:515`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (x : ↑(⋯.functor.op.comp (factorizationPresheaf φ)).sections). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `glue`.
- Q5: checked — declaration lines 515–532, span 18 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.glueP`

- Q1: checked — Glue the second factorization map. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:533`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (x : ↑(⋯.functor.op.comp (factorizationPresheaf φ)).sections). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `glue`.
- Q5: checked — declaration lines 533–551, span 19 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.glueZ`

- Q1: checked — Glue intermediate diagrams on a strict interval. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:495`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `glueI`; `glueP`; `glue`.
- Q5: checked — declaration lines 495–514, span 20 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.glue_i_app`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:565`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (x : ↑(⋯.functor.op.comp (factorizationPresheaf φ)).sections); (i : ↑(Set.Iio j)). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 565–569, span 5 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.glue_p_app`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:570`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (x : ↑(⋯.functor.op.comp (factorizationPresheaf φ)).sections); (i : ↑(Set.Iio j)). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 570–574, span 5 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.natTrans_heq_of_heq_app`

- Q1: checked — Heterogeneous equality of natural transformations from componentwise equality. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:587`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_1 : Category.{u_4, u_1} D]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(result premise : F = G)`: the exact equality or compatibility premise on the right of the signature arrow; removing it changes the theorem
  - `(result premise : H = K)`: the exact equality or compatibility premise on the right of the signature arrow; removing it changes the theorem
  - `(result premise : ∀ (α : F ⟶ H) (β : G ⟶ K), (∀ (a : D), α.app a ≍ β.app a))`: the exact equality or compatibility premise on the right of the signature arrow; removing it changes the theorem
  - data/parameters `C`, `D`, `F G H K` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {C : Type u_3}; [inst : Category.{u_2, u_3} C]; {D : Type u_1}; [inst_1 : Category.{u_4, u_1} D]; {F G H K : Functor D C}; result-level premises: F = G, H = K, ∀ (α : F ⟶ H) (β : G ⟶ K), (∀ (a : D), α.app a ≍ β.app a). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `restrictIicOfLT_glue`; `transfiniteSection_eq_prefixFactorization_extend_isMin`; `restrictIic_extend`.
- Q5: checked — declaration lines 587–597, span 11 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.restrictIic`

- Q1: checked — Restrict a factorization to a smaller closed initial interval. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:360`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `restrictIic_Z_obj`; `restrictIic_i_app`; `restrictIic_p_app`.
- Q5: checked — declaration lines 360–372, span 13 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.restrictIicOfLT`

- Q1: checked — Restrict a factorization on a strict interval to a smaller closed interval. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:575`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `restrictIicOfLT_glue`; `prefixFactorization_restrictIicOfLT`; `restrictIic_extend`.
- Q5: checked — declaration lines 575–586, span 12 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.restrictIicOfLT_glue`

- Q1: checked — Restricting glued factorizations recovers the corresponding section. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:598`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(hi : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (x : ↑(⋯.functor.op.comp (factorizationPresheaf φ)).sections); {i : J}; (hi : i < j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `prefixFactorization_restrictIicOfLT`; `inductionData`.
- Q5: checked — declaration lines 598–634, span 37 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.restrictIic_Z_obj`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:373`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d`, `i`, `k` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (d : FactorizationOn φ (Set.Iic j)); {i : J}; (h : i ≤ j); (k : ↑(Set.Iic i)). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 373–376, span 4 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.restrictIic_i_app`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:377`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d`, `i`, `k` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (d : FactorizationOn φ (Set.Iic j)); {i : J}; (h : i ≤ j); (k : ↑(Set.Iic i)). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 377–381, span 5 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.restrictIic_p_app`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:382`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d`, `i`, `k` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (d : FactorizationOn φ (Set.Iic j)); {i : J}; (h : i ≤ j); (k : ↑(Set.Iic i)). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 382–389, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.stage`

- Q1: checked — A section component, with its intended factorization type. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:425`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `compareObj`; `stage_Z_map_to_top`; `stage_i_app`.
- Q5: checked — declaration lines 425–429, span 5 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.stage_Z_map_to_top`

- Q1: checked — Compatibility of a map to the current top at two stages. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:457`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h₁₂ : i₁ ≤ i₂)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - `(h₂₃ : i₂ ≤ i₃)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x`, `i₁ i₂ i₃` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (x : ↑(⋯.functor.op.comp (factorizationPresheaf φ)).sections); {i₁ i₂ i₃ : ↑(Set.Iio j)}; (h₁₂ : i₁ ≤ i₂); (h₂₃ : i₂ ≤ i₃). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `glueZ`; `restrictIicOfLT_glue`.
- Q5: checked — declaration lines 457–470, span 14 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.stage_i_app`

- Q1: checked — Compatibility of the first map at two stages. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:471`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i₁ ≤ i₂)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x`, `i₁ i₂` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (x : ↑(⋯.functor.op.comp (factorizationPresheaf φ)).sections); {i₁ i₂ : ↑(Set.Iio j)}; (h : i₁ ≤ i₂). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `glueI`; `restrictIicOfLT_glue`.
- Q5: checked — declaration lines 471–482, span 12 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.stage_p_app`

- Q1: checked — Compatibility of the second map at two stages. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:483`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i₁ ≤ i₂)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x`, `i₁ i₂` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; {φ : X ⟶ Y}; {j : J}; (x : ↑(⋯.functor.op.comp (factorizationPresheaf φ)).sections); {i₁ i₂ : ↑(Set.Iio j)}; (h : i₁ ≤ i₂). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `glueP`; `restrictIicOfLT_glue`.
- Q5: checked — declaration lines 483–494, span 12 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.empty`

- Q1: checked — The empty partial lift. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:59`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : OrderBot J]`: used for the bottom stage and the empty strict prefix in this declaration
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; [inst_2 : OrderBot J]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `initial`.
- Q5: checked — declaration lines 59–78, span 20 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.glue`

- Q1: checked — Glue a compatible family on a strict interval. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:189`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `glue_l_app`; `restrictIicOfLT_glue`; `inductionData`.
- Q5: checked — declaration lines 189–201, span 13 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.glueL`

- Q1: checked — The natural transformation obtained by gluing a compatible family. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:175`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `glue`.
- Q5: checked — declaration lines 175–188, span 14 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.glue_l_app`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:202`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `x`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}; (x : ↑(⋯.functor.op.comp (liftPresheaf φ π a b sq)).sections); (i : ↑(Set.Iio j)). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 202–206, span 5 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.hasLiftingProperty_of_reedyLeft`

- Q1: checked — A relative-latching map has the left lifting property against every levelwise map. The well order may be empty. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:317`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[WellFoundedLT J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[inst_3 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_4 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(result premise : ⊤.reedyLeft I φ)`: the Reedy-left premise used to obtain relative-latching membership at each stage
  - `(result premise : (∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'), I i → K p → HasLiftingProperty i p))`: the base lifting input used to solve each relative-latching corner lifting problem
  - `(result premise : K.functorCategory J π)`: the levelwise right-class premise used for base lifting or levelwise membership
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `I K` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {I K : MorphismProperty C}; [WellFoundedLT J]; [inst_3 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_4 : Limits.HasPushouts C]; result-level premises: ⊤.reedyLeft I φ, (∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'), I i → K p → HasLiftingProperty i p), K.functorCategory J π. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `isWeakFactorizationSystem_reedyLeft`.
- Q5: checked — declaration lines 317–359, span 43 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.hasLiftingProperty_of_reedyLeft_nonempty`

- Q1: checked — A relative-latching map on a nonempty well order has the left lifting property against every levelwise map. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:300`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[OrderBot J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[SuccOrder J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[WellFoundedLT J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[inst_5 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_6 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(result premise : ⊤.reedyLeft I φ)`: the Reedy-left premise used to obtain relative-latching membership at each stage
  - `(result premise : (∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'), I i → K p → HasLiftingProperty i p))`: the base lifting input used to solve each relative-latching corner lifting problem
  - `(result premise : K.functorCategory J π)`: the levelwise right-class premise used for base lifting or levelwise membership
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `I K` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {I K : MorphismProperty C}; [OrderBot J]; [SuccOrder J]; [WellFoundedLT J]; [inst_5 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_6 : Limits.HasPushouts C]; result-level premises: ⊤.reedyLeft I φ, (∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'), I i → K p → HasLiftingProperty i p), K.functorCategory J π. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `hasLiftingProperty_of_reedyLeft`.
- Q5: checked — declaration lines 300–316, span 17 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.hasLiftingProperty_relativeLatchingMap`

- Q1: checked — Base lifting supplies the upstream relative-latching lifting problem at every stage. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:253`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(result premise : ⊤.reedyLeft I φ)`: the Reedy-left premise used to obtain relative-latching membership at each stage
  - `(result premise : (∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'), I i → K p → HasLiftingProperty i p))`: the base lifting input used to solve each relative-latching corner lifting problem
  - `(result premise : K.functorCategory J π)`: the levelwise right-class premise used for base lifting or levelwise membership
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `I K` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {I K : MorphismProperty C}; [inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_3 : Limits.HasPushouts C]; result-level premises: ⊤.reedyLeft I φ, (∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'), I i → K p → HasLiftingProperty i p), K.functorCategory J π. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `initial`; `inductionData`.
- Q5: checked — declaration lines 253–262, span 10 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.iicIioSuccEquiv`

- Q1: checked — The order isomorphism between a closed interval and its successor's strict interval. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:227`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : SuccOrder J]`: used for successor-stage reindexing and the successor case of the recursion
  - data/parameters `J`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; [inst_1 : SuccOrder J]; {j : J}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `reindexSucc`; `reindexSucc`.
- Q5: checked — declaration lines 227–237, span 11 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.iicToIio`

- Q1: checked — Inclusion of a closed interval into the strict interval of a later stage. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:136`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `i j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {i j : J}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `restrictIicOfLT`; `restrictIicOfLT_l_app`; `inductionData`.
- Q5: checked — declaration lines 136–140, span 5 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.inductionData`

- Q1: checked — Successor and limit data for constructing a lift by transfinite recursion. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:271`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : SuccOrder J]`: used for successor-stage reindexing and the successor case of the recursion
  - `[inst_3 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_4 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `I K` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {I K : MorphismProperty C}; [inst_2 : SuccOrder J]; [inst_3 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_4 : Limits.HasPushouts C]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `hasLiftingProperty_of_reedyLeft_nonempty`.
- Q5: checked — declaration lines 271–299, span 29 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.initial`

- Q1: checked — The base partial lift at the least stage. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:263`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : OrderBot J]`: used for the bottom stage and the empty strict prefix in this declaration
  - `[inst_3 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_4 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `I K` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {I K : MorphismProperty C}; [inst_2 : OrderBot J]; [inst_3 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_4 : Limits.HasPushouts C]. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `hasLiftingProperty_of_reedyLeft_nonempty`.
- Q5: checked — declaration lines 263–270, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.reindexSucc`

- Q1: checked — Reindex a partial lift to the strict interval of the successor. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:238`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : SuccOrder J]`: used for successor-stage reindexing and the successor case of the recursion
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; [inst_2 : SuccOrder J]; {j : J}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `inductionData`.
- Q5: checked — declaration lines 238–252, span 15 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.restrictIic`

- Q1: checked — Restrict a partial lift to a smaller closed initial interval. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:39`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `restrictIic_l_app`; `liftPresheaf`; `restrictIicOfLT_extend`.
- Q5: checked — declaration lines 39–53, span 15 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.restrictIicOfLT`

- Q1: checked — Restrict a partial lift on a strict interval to a smaller closed interval. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:141`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `restrictIicOfLT_l_app`; `restrictIicOfLT_extend`; `restrictIicOfLT_glue`.
- Q5: checked — declaration lines 141–155, span 15 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.restrictIicOfLT_extend`

- Q1: checked — Restricting an extension to a strict earlier interval recovers the old lift. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:161`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_5 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - `(hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j))`: the supplied lifting property used to choose the new diagonal lift
  - `(h : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `d`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}; (d : LiftOn φ π a b sq (Set.Iio j)); [inst_2 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]; [inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]; [inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]; [inst_5 : Limits.HasPushouts C]; (hlift : HasLiftingProperty (⊤.relativeLatchingMap j φ) (π.app j)); {i : J}; (h : i < j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `inductionData`.
- Q5: checked — declaration lines 161–174, span 14 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.restrictIicOfLT_glue`

- Q1: checked — Restricting glued data to an earlier closed interval recovers its section. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:207`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - `(hi : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `x`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}; (x : ↑(⋯.functor.op.comp (liftPresheaf φ π a b sq)).sections); {i : J}; (hi : i < j). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `inductionData`.
- Q5: checked — declaration lines 207–226, span 20 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.restrictIicOfLT_l_app`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:156`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - `(h : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `d`, `i`, `k` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}; (d : LiftOn φ π a b sq (Set.Iio j)); {i : J}; (h : i < j); (k : ↑(Set.Iic i)). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 156–160, span 5 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.restrictIic_l_app`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:54`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - `(h : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `d`, `i`, `k` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; {j : J}; (d : LiftOn φ π a b sq (Set.Iic j)); {i : J}; (h : i ≤ j); (k : ↑(Set.Iic i)). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `restrictIicOfLT_extend`.
- Q5: checked — declaration lines 54–58, span 5 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.sectionLift`

- Q1: checked — The componentwise natural transformation determined by a section of partial lifts. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:102`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_1 : LinearOrder K]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `C`, `K`, `S T X Y`, `φ`, `π`, `a`, `b` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {C : Type u_3}; [inst : Category.{u_2, u_3} C]; {K : Type u_1}; [inst_1 : LinearOrder K]; {S T X Y : Functor K C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}. No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `sectionLift_app`; `sectionLift_fac_left`; `sectionLift_fac_right`.
- Q5: checked — declaration lines 102–115, span 14 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.sectionLift_app`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:116`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_1 : LinearOrder K]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `C`, `K`, `S T X Y`, `φ`, `π`, `a`, `b`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {C : Type u_3}; [inst : Category.{u_2, u_3} C]; {K : Type u_1}; [inst_1 : LinearOrder K]; {S T X Y : Functor K C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; (x : ↑(liftPresheaf φ π a b sq).sections); (j : K). No omitted section variable is hidden in the elaborated signature; public/internal endpoint covered by the named recursive construction or its ordinary-import consumers.
- Q5: checked — declaration lines 116–120, span 5 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.sectionLift_fac_left`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:121`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_1 : LinearOrder K]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `C`, `K`, `S T X Y`, `φ`, `π`, `a`, `b`, `x` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {C : Type u_3}; [inst : Category.{u_2, u_3} C]; {K : Type u_1}; [inst_1 : LinearOrder K]; {S T X Y : Functor K C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; (x : ↑(liftPresheaf φ π a b sq).sections). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `hasLiftingProperty_of_reedyLeft_nonempty`.
- Q5: checked — declaration lines 121–127, span 7 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.sectionLift_fac_right`

- Q1: checked — Elaborated declaration and public/internal role checked against the exact signature replay. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:128`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_1 : LinearOrder K]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `C`, `K`, `S T X Y`, `φ`, `π`, `a`, `b`, `x` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {C : Type u_3}; [inst : Category.{u_2, u_3} C]; {K : Type u_1}; [inst_1 : LinearOrder K]; {S T X Y : Functor K C}; {φ : S ⟶ T}; {π : X ⟶ Y}; {a : S ⟶ X}; {b : T ⟶ Y}; {sq : CategoryStruct.comp a π = CategoryStruct.comp φ b}; (x : ↑(liftPresheaf φ π a b sq).sections). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `hasLiftingProperty_of_reedyLeft_nonempty`.
- Q5: checked — declaration lines 128–135, span 8 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.factorizationPresheaf`

- Q1: checked — The presheaf of factorizations on closed initial intervals. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:390`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `X ⟶ Y` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {X Y : Functor J C}; (X ⟶ Y). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `stage`; `compareObj`; `stage_Z_map_to_top`.
- Q5: checked — declaration lines 390–424, span 35 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Recursion.liftPresheaf`

- Q1: checked — The presheaf of partial lifts on closed initial intervals. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/Recursion.lean:79`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; {C : Type u_3}; [inst_1 : Category.{u_2, u_3} C]; {S T X Y : Functor J C}; (φ : S ⟶ T); (π : X ⟶ Y); (a : S ⟶ X); (b : T ⟶ Y). No omitted section variable is hidden in the elaborated signature; concrete downstream reference(s): `sectionLift`; `sectionLift_app`; `sectionLift_fac_left`.
- Q5: checked — declaration lines 79–101, span 23 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `WFS.hasFactorization_reedyLeft`

- Q1: checked — Recursive factorization for the upstream Reedy left class, including the empty order. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/WFS.lean:32`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: checked — the base factorization hypothesis is necessary by CE-WFS above; every remaining binder is declined below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[WellFoundedLT J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[inst_2 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_3 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_4 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[L.HasFactorization R : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[L.RespectsIso : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[R.RespectsIso : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[L.ContainsIdentities : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - data/parameters `J`, `C`, `L R` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; [WellFoundedLT J]; {C : Type u_3}; [inst_2 : Category.{u_2, u_3} C]; [inst_3 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_4 : Limits.HasPushouts C]; (L R : MorphismProperty C); [L.HasFactorization R]; [L.RespectsIso]; [R.RespectsIso]; [L.ContainsIdentities]. No omitted section variable is hidden in the elaborated signature; the ordinary-import consumer infers this instance at both `Fin 2` and `Fin 0` on `Type 0`.
- Q5: checked — declaration lines 32–51, span 20 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `WFS.isWeakFactorizationSystem_reedyLeft`

- Q1: checked — The Reedy left class and levelwise right class form a weak factorization system. Source `TauCeti/AlgebraicTopology/ModelCategory/Projective/WellOrder/WFS.lean:52`; exact signature checked in the replay log.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: checked — the base factorization hypothesis is necessary by CE-WFS above; every remaining binder is declined below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[WellFoundedLT J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[inst_2 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_3 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_4 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[L.IsWeakFactorizationSystem R : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - data/parameters `J`, `C`, `L R` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement
- Q4: checked — section variables and explicit/instance binders are exactly: {J : Type u_1}; [inst : LinearOrder J]; [WellFoundedLT J]; {C : Type u_3}; [inst_2 : Category.{u_2, u_3} C]; [inst_3 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]; [inst_4 : Limits.HasPushouts C]; (L R : MorphismProperty C); [L.IsWeakFactorizationSystem R]. No omitted section variable is hidden in the elaborated signature; the ordinary-import consumer infers this instance at both `Fin 2` and `Fin 0` on `Type 0`.
- Q5: checked — declaration lines 52–68, span 17 ≤ 50; Python character counts give every line in this file length ≤ 100.

## `Consumer.isWeakFactorizationSystem_isomorphisms_top`

- Q1: checked — exact ordinary-import statement in `Consumers/WellOrderWFS.lean:8`.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: declined — no external hypotheses; the base factorization and top-retract instances are constructed explicitly, and no stronger mathematical hypothesis is hidden.
- Q4: checked — there are no section variables or external binders; used by typeclass inference in both following consumer theorems.
- Q5: checked — declaration lines 8–26, span 19 ≤ 50; all consumer lines have Python character length ≤ 100.

## `Consumer.reedyWFS_fin_two`

- Q1: checked — exact ordinary-import statement in `Consumers/WellOrderWFS.lean:27`.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: checked — there are no hypotheses to remove.
- Q4: checked — there are no section variables or external binders; ordinary-import instantiation at the finite two-element order on `Type 0`.
- Q5: checked — declaration lines 27–33, span 7 ≤ 50; all consumer lines have Python character length ≤ 100.

## `Consumer.reedyWFS_fin_zero`

- Q1: checked — exact ordinary-import statement in `Consumers/WellOrderWFS.lean:34`.
- Q2: checked — searched local Mathlib and TauCeti by declaration name and statement for `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`, `relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`, and `WellOrderInductionData`; read upstream `Reedy/LatchingMatching.lean` and `Reedy/Pair.lean`; compared only authorized commits `093ba25b` and `19f8f976`; searched all local branch paths for overlapping well-order files; and ran Ceramic and Linkup public PR searches (no overlapping TauCeti implementation found). The refactored declarations were additionally inventoried against fresh `.ilean` output.
- Q3: checked — there are no hypotheses to remove.
- Q4: checked — there are no section variables or external binders; ordinary-import instantiation at the empty order on `Type 0`.
- Q5: checked — declaration lines 34–40, span 7 ≤ 50; all consumer lines have Python character length ≤ 100.
