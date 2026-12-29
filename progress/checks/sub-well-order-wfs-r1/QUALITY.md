checked

# PR quality pass: Q3 for the well-order Reedy WFS cleanup

This file covers all 158 library declarations (79 private and 79 shared/public) and the three
external consumer declarations at commit `d75b6d82e77`. Current elaborated signatures were
replayed from the eight source modules; the logs are in `signature-replays/`.

Q1: checked. The two public statements were compared hypothesis-by-hypothesis with the accepted
source. Their mathematical content is unchanged except that `hasFactorization_reedyLeft` no longer
assumes `L.ContainsIdentities`. The empty well order is still covered explicitly.

Q2: checked. The previous searches were repeated locally for the moved declarations and their
statements: `reedyLeft`, `latchingObj`, `latchingMap`, `relativeLatchingMap`,
`relativeLatchingFunctor`, `FactorizationOn`, `transfiniteSection`, `SmallObject.Iteration`,
`WellOrderInductionData`, `latchingIndexIioEquivalence`, and the three renamed factorization module
paths. No new mathematical declaration was introduced; five unused declarations were deleted. No
second model-category construction or parallel latching theory was added.

Q4: checked. The external ordinary-import consumer instantiates both public WFS instances at
`Fin 2` and `Fin 0` on `Type 0`. The shared auxiliary declarations are under
`CategoryTheory.MorphismProperty.WellOrder`; the two WFS instances and the strict-prefix/latching
index equivalence with its two object lemmas are under `CategoryTheory.MorphismProperty`.

Q5: checked. Python character counts give every source line at most 100 characters, and the
conservative declaration-span check gives every declaration at most 50 lines. Each of the eight
files is below 1,000 lines; their total is 2,546 lines.

CE-WFS: take `C = Type 0`, `J = Fin 2`, and `L = R = ∅`. The order, colimit, and pushout
hypotheses hold. The target WFS is false: the identity on `PUnit` has no factorization through
`∅`. Removing the base factorization hypothesis therefore invalidates the final theorem while
leaving the other structural hypotheses intact. Other hypotheses receive declaration-specific
`declined` reasons below.

## `Factorization.FactorizationOn`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `X ⟶ Y` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.compatible_i`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.compatible_p`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.corner`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.extend`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.extendI`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.extendI_app_of_lt`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - `(hs : s < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.extendI_app_top`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.extendP`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.extendP_app_of_lt`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - `(hs : s < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.extendP_app_top`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.fac_app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `s`, `d`, `a` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.inr_corner_comp`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hs : s < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.newCocone`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.pushout_inl_corner`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.pushout_inr_corner`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.targetCocone`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.topI`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.topI_app_top`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.topIio`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `j`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.subsetDiagram`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.subsetDiagram_map`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X`, `s`, `a b`, `f` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Factorization.subsetMap`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `X ⟶ Y`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.hasFactorization_reedyLeft_nonempty`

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

## `FactorizationAssembly.iicTopLatchingObjIso_hom_latchingMap`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - data/parameters `J`, `C`, `X`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.iicTopLatchingObjIso_hom_latchingObjMap_totalI`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - there are no binders in the elaborated signature

## `FactorizationAssembly.inl_totalCorner`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' (FactorizationOn.prefixFactorization x j).corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - `(hx : ↑x (Opposite.op j) = (FactorizationOn.prefixFactorization x j).extend hf)`: the stage/extension identification used to transport the appended object and its maps
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.inl_totalRelativeObjIso_hom`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.inr_totalCorner`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' (FactorizationOn.prefixFactorization x j).corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - `(hx : ↑x (Opposite.op j) = (FactorizationOn.prefixFactorization x j).extend hf)`: the stage/extension identification used to transport the appended object and its maps
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.inr_totalRelativeObjIso_hom`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.prefixFactorization`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.prefixFactorization_restrictIicOfLT`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(hi : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `i j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.prefixSection`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.recursiveFactorization`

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

## `FactorizationAssembly.restrictionMap_totalI`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.restriction_totalZ`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.totalCompareObj`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `i j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.totalCorner`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' (FactorizationOn.prefixFactorization x j).corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.totalCorner_eq_relativeLatchingMap`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' (FactorizationOn.prefixFactorization x j).corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - `(hx : ↑x (Opposite.op j) = (FactorizationOn.prefixFactorization x j).extend hf)`: the stage/extension identification used to transport the appended object and its maps
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.totalI`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `x` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.totalI_comp_totalP`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `x` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.totalI_reedyLeft`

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

## `FactorizationAssembly.totalP`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `x` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.totalP_mem`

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

## `FactorizationAssembly.totalRelativeObjIso`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.totalStageIsPushout`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.totalStageIso`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' (FactorizationOn.prefixFactorization x j).corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.totalTargetLatchingDiagramIso`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.totalTargetLatchingObjIso`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.totalZ`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.total_stage_Z_map_to_top`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(hij : i ≤ j)`: this exact compatibility, equality, order, or stage-case hypothesis is used in the displayed statement or proof
  - `(hjk : j ≤ k)`: this exact compatibility, equality, order, or stage-case hypothesis is used in the displayed statement or proof
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `i j k` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.total_stage_i_app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `i j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.total_stage_p_app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `i j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.transfiniteSection_eq_prefixFactorization_extend`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - there are no binders in the elaborated signature

## `FactorizationAssembly.ι_totalTargetLatchingObjIso_hom`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j`, `u` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.inv_ι_totalTargetLatchingObjIso_hom_latchingMap`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.newCocone_ι_app_heq`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'`, `j`, `d`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.totalI_app_iicTop`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `x`, `j`, `u` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationAssembly.transfiniteSection_eq_prefixFactorization_extend_isMin`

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

## `FactorizationAssembly.transfiniteSection_eq_prefixFactorization_extend_isSuccLimit`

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

## `FactorizationAssembly.transfiniteSection_eq_prefixFactorization_extend_succ`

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

## `FactorizationRecursion.closedSection`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : SuccOrder J]`: used for successor-stage reindexing and the successor case of the recursion
  - data/parameters `J`, `C`, `X Y`, `φ`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationRecursion.empty`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : OrderBot J]`: used for the bottom stage and the empty strict prefix in this declaration
  - data/parameters `J`, `C`, `X Y`, `φ` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationRecursion.inductionData`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : SuccOrder J]`: used for successor-stage reindexing and the successor case of the recursion
  - `[CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[CategoryTheory.Limits.HasPushouts C : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[I.HasFactorization J' : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationRecursion.initial`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : OrderBot J]`: used for the bottom stage and the empty strict prefix in this declaration
  - `[CategoryTheory.Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[CategoryTheory.Limits.HasPushouts C : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[I.HasFactorization J' : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - data/parameters `J`, `C`, `X Y`, `φ`, `I J'` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationRecursion.restrictIic_extend`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfShape (⊤.latchingIndex ⟨j, ⋯⟩).FullSubcategory C]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(hf : I.MapFactorizationData J' d.corner)`: the explicit factorization witness for this exact corner, consumed by the appended cocone and extension; it is not an additional global existence premise
  - `(hi : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `I J'`, `d`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `FactorizationRecursion.transfiniteSection`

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

## `Interval.Compatible`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `j`, `Y`, `Z`, `Z ⟶ HomotopicalAlgebra.Projective.WellOrder.restriction Y j`, `c`, `c.pt ⟶ Y.obj j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(hi : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `j`, `Y`, `Z`, `Z ⟶ HomotopicalAlgebra.Projective.WellOrder.restriction Y j`, `c`, `c.pt ⟶ Y.obj j`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.naturality`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(result premise : FromLast.Compatible τ c top)`: the exact cocone compatibility premise required to define the displayed appended natural transformation
  - data/parameters `J`, `C`, `j`, `Y`, `Z`, `τ`, `c`, `top` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.Compatible`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `j`, `X`, `Z`, `HomotopicalAlgebra.Projective.WellOrder.restriction X j ⟶ Z`, `c`, `X.obj j ⟶ c.pt` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(hi : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `j`, `X`, `Z`, `HomotopicalAlgebra.Projective.WellOrder.restriction X j ⟶ Z`, `c`, `X.obj j ⟶ c.pt`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.naturality`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(result premise : ToLast.Compatible τ c top)`: the exact cocone compatibility premise required to define the displayed appended natural transformation
  - data/parameters `J`, `C`, `j`, `X`, `Z`, `τ`, `c`, `top` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.fixedCocone`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.fromLast`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `j`, `Y`, `Z`, `τ`, `c`, `top` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.fromLast_app_of_lt`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : FromLast.Compatible τ c top)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - `(hi : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `j`, `Y`, `Z`, `τ`, `c`, `top`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.fromLast_app_top`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : FromLast.Compatible τ c top)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `j`, `Y`, `Z`, `τ`, `c`, `top` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.iicDiagram`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.iicTopLatchingDiagramIso`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.iicTopLatchingObjIso`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasColimit ((⊤.latchingDiagram ⟨j, ⋯⟩).comp (iicDiagram X j))]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - data/parameters `J`, `C`, `X`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.ofCoconeFixedIso`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.ofCoconeFixedIso_hom_app_of_lt`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(hi : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X`, `j i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.ofCoconeFixedIso_hom_app_top`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.toLast`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `j`, `X`, `Z`, `τ`, `c`, `top` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.toLastFixed`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `j`, `T X`, `τ`, `top` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.toLastFixed_app_of_lt`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : ToLast.Compatible τ (fixedCocone X j) top)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - `(hi : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `j`, `T X`, `τ`, `top`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.toLastFixed_app_top`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : ToLast.Compatible τ (fixedCocone X j) top)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `j`, `T X`, `τ`, `top` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.toLast_app_of_lt`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : ToLast.Compatible τ c top)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - `(hi : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `j`, `X`, `Z`, `τ`, `c`, `top`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.toLast_app_top`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : ToLast.Compatible τ c top)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `j`, `X`, `Z`, `τ`, `c`, `top` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Interval.ι_iicTopLatchingObjIso_hom`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_3 : Limits.HasColimit ((⊤.latchingDiagram ⟨j, ⋯⟩).comp (iicDiagram X j))]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - data/parameters `J`, `C`, `X`, `j`, `u` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Latching.iicTopIioEquiv`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Latching.iicTopLatchingEquivalence`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Latching.latchingIndexIioEquivalence`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Latching.latchingIndexIioEquivalence_functor_obj_inverse_obj`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `j`, `u` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Latching.latchingIndexIioEquivalence_inverse_obj_functor_obj`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `j`, `s` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Latching.latchingIndexIioFunctor`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Latching.latchingIndexIioInverse`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Latching.restriction`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Latching.restrictionMap`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `S T`, `S ⟶ T`, `t` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Lifting.LiftOn`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Lifting.compatible_newLift`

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

## `Lifting.cornerSquare`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Lifting.corner_newLift`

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

## `Lifting.extend`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Lifting.extend_l_app`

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

## `Lifting.inl_upper`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Lifting.inr_upper`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[inst_3 : Limits.HasColimit ((⊤.latchingDiagram j).comp S)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_4 : Limits.HasColimit ((⊤.latchingDiagram j).comp T)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `[inst_5 : Limits.HasColimit ((⊤.latchingDiagram j).comp X)]`: needed for the chosen colimit of the exact latching diagram in this signature; without it the displayed object or map is unspecified
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `d` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Lifting.newLift`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Lifting.newLift_fac_right`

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

## `Lifting.reindex`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `j`, `S T`, `HomotopicalAlgebra.Projective.WellOrder.subsetDiagram S (Set.Iio j) ⟶
                HomotopicalAlgebra.Projective.WellOrder.subsetDiagram T (Set.Iio j)` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Lifting.upper`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.compareObj`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i₁ ≤ i₂)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x`, `i₁ i₂` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.congr_Z_map`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : d = d')`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `s`, `d d'`, `a b`, `f` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.congr_i_app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : d = d')`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `s`, `d d'`, `a` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.congr_p_app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : d = d')`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `s`, `d d'`, `a` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.glue`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.glueI`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.glueP`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.glueZ`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.glue_i_app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.glue_p_app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.natTrans_heq_of_heq_app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_1 : Category.{u_4, u_1} D]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(result premise : F = G)`: the exact equality or compatibility premise on the right of the signature arrow; removing it changes the theorem
  - `(result premise : H = K)`: the exact equality or compatibility premise on the right of the signature arrow; removing it changes the theorem
  - `(result premise : ∀ (α : F ⟶ H) (β : G ⟶ K), (∀ (a : D), α.app a ≍ β.app a))`: the exact equality or compatibility premise on the right of the signature arrow; removing it changes the theorem
  - data/parameters `C`, `D`, `F G H K` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.restrictIic`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.restrictIicOfLT`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.restrictIicOfLT_glue`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(hi : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.restrictIic_Z_obj`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d`, `i`, `k` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.restrictIic_i_app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d`, `i`, `k` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.restrictIic_p_app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `d`, `i`, `k` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.stage`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `φ`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.stage_Z_map_to_top`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h₁₂ : i₁ ≤ i₂)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - `(h₂₃ : i₂ ≤ i₃)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x`, `i₁ i₂ i₃` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.stage_i_app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i₁ ≤ i₂)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x`, `i₁ i₂` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.stage_p_app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(h : i₁ ≤ i₂)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `X Y`, `φ`, `j`, `x`, `i₁ i₂` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.empty`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : OrderBot J]`: used for the bottom stage and the empty strict prefix in this declaration
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.glue`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.glueL`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.glue_l_app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `x`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.hasLiftingProperty_of_reedyLeft`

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

## `Recursion.hasLiftingProperty_of_reedyLeft_nonempty`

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

## `Recursion.hasLiftingProperty_relativeLatchingMap`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_3 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(result premise : ⊤.reedyLeft I φ)`: the Reedy-left premise used to obtain relative-latching membership at each stage
  - `(result premise : (∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'), I i → K p → HasLiftingProperty i p))`: the base lifting input used to solve each relative-latching corner lifting problem
  - `(result premise : K.functorCategory J π)`: the levelwise right-class premise used for base lifting or levelwise membership
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `I K` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.iicIioSuccEquiv`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : SuccOrder J]`: used for successor-stage reindexing and the successor case of the recursion
  - data/parameters `J`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.iicToIio`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - data/parameters `J`, `i j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.inductionData`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : SuccOrder J]`: used for successor-stage reindexing and the successor case of the recursion
  - `[inst_3 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_4 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `I K` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.initial`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : OrderBot J]`: used for the bottom stage and the empty strict prefix in this declaration
  - `[inst_3 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_4 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `I K` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.reindexSucc`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_2 : SuccOrder J]`: used for successor-stage reindexing and the successor case of the recursion
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.restrictIic`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.restrictIicOfLT`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.restrictIicOfLT_extend`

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

## `Recursion.restrictIicOfLT_glue`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - `(hi : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `x`, `i` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.restrictIicOfLT_l_app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - `(h : i < j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `d`, `i`, `k` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.restrictIic_l_app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - `(h : i ≤ j)`: the precise order, stage-case, or compatibility evidence required by this typed component; removing it changes the statement
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b`, `j`, `d`, `i`, `k` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.sectionLift`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_1 : LinearOrder K]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `C`, `K`, `S T X Y`, `φ`, `π`, `a`, `b` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.sectionLift_app`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_1 : LinearOrder K]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `C`, `K`, `S T X Y`, `φ`, `π`, `a`, `b`, `x`, `j` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.sectionLift_fac_left`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_1 : LinearOrder K]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `C`, `K`, `S T X Y`, `φ`, `π`, `a`, `b`, `x` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.sectionLift_fac_right`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_1 : LinearOrder K]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `(sq : CategoryStruct.comp a π = CategoryStruct.comp φ b)`: the global commuting-square equation used to construct the corner lifting square
  - data/parameters `C`, `K`, `S T X Y`, `φ`, `π`, `a`, `b`, `x` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.factorizationPresheaf`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `X Y`, `X ⟶ Y` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Recursion.liftPresheaf`

- Q3: declined — every actual instance/proof hypothesis in this signature is accounted for below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[inst_1 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - data/parameters `J`, `C`, `S T X Y`, `φ`, `π`, `a`, `b` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `WFS.hasFactorization_reedyLeft`

- Q3: checked — the base factorization hypothesis is necessary by CE-WFS above; every remaining binder is declined below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[WellFoundedLT J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[inst_2 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_3 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_4 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[L.HasFactorization R : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[L.RespectsIso : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[R.RespectsIso : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - the former `[L.ContainsIdentities]` argument is absent: the empty-index branch uses `reedyLeft_iff` and eliminates every `j : J` from `IsEmpty J`, so Reedy-left membership of the identity is vacuous
  - data/parameters `J`, `C`, `L R` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `WFS.isWeakFactorizationSystem_reedyLeft`

- Q3: checked — the base factorization hypothesis is necessary by CE-WFS above; every remaining binder is declined below
  - `[inst : LinearOrder J]`: retained for the order comparisons and strict/closed interval objects in this exact declaration; no preorder-only strengthening is claimed
  - `[WellFoundedLT J : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - `[inst_2 : Category.{u_2, u_3} C]`: needed to form the displayed morphisms, functors, natural transformations, and compositions
  - `[inst_3 : Limits.HasColimitsOfSize.{u_1, u_1, u_2, u_3} C]`: used to synthesize the stage latching colimits in the proof; this is a construction input, not a claim of mathematical minimality
  - `[inst_4 : Limits.HasPushouts C]`: used to form the relative-latching pushout in this declaration or its construction
  - `[L.IsWeakFactorizationSystem R : ]`: retained because this exact typeclass is used to elaborate the displayed statement or proof; no unused-instance claim is made
  - data/parameters `J`, `C`, `L R` are the index, category, diagram, cocone, section, or explicit witness being described, not additional hypotheses that can be deleted while preserving the statement

## `Consumer.isWeakFactorizationSystem_isomorphisms_top`

- Q3: declined — no external hypotheses; the base factorization and top-retract instances are constructed explicitly, and no stronger mathematical hypothesis is hidden.

## `Consumer.reedyWFS_fin_two`

- Q3: checked — there are no hypotheses to remove.

## `Consumer.reedyWFS_fin_zero`

- Q3: checked — there are no hypotheses to remove.
