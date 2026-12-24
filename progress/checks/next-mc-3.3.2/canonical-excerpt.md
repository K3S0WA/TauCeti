Canonical source: TauCetiRoadmap origin/main 828ae0f6440c119bb75afe6ee12bf775684b62a9,
TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md lines 407–428.

**3.3.2.** Prove: in any model category, the pushout of a weak equivalence between cofibrant objects along a
cofibration is a weak equivalence, and every pushout square of a map between cofibrant objects along a
cofibration is homotopy cocartesian. Hence a model category in which every object is cofibrant is left
proper. (Cisinski, Prop. 2.3.27, Cor. 2.3.28; HTT, Prop. A.2.4.2.)

*Proof route.* Cisinski's. For `x : X ⟶ X'`, pushout along `x` is left adjoint to composition with `x`,
`x^* : Under X' ⥤ Under X`; this is a Quillen adjunction (§2.1.2), with derived adjunction
`Lx_! ⊣ Ho(x^*)` (§2.1.3). The cofibrant objects of `Under X` are the cofibrations `X ⟶ Y`, and the derived
unit at such an object is the image of the map `Y ⟶ Y'` of the pushout square (§1.1.2); by §1.1.4 these
maps are all weak equivalences exactly when `Lx_!` is fully faithful. The functor `x^*` preserves and
detects weak equivalences, and every map of the homotopy category of `Under X'` is isomorphic to the image
of a map between bifibrant objects, so `Ho(x^*)` is conservative by §1.1.4; hence `Lx_!` is fully faithful
exactly when the derived adjunction is an equivalence. Choosing the homotopy categories, `x ↦ Ho(x^*)` is a
functor from `C` to the opposite of the category of categories, in a larger universe, and isomorphism
classes of functors, in which the equivalences are the isomorphisms. It sends trivial cofibrations to
equivalences, pushouts of trivial cofibrations being trivial cofibrations, so by Brown's lemma (§1.1.1) it
sends weak equivalences between cofibrant objects to equivalences. For the second assertion factor the map
between cofibrant objects as a cofibration followed by a weak equivalence. The square is then the pasting
of two pushout squares: the first is homotopy cocartesian by §3.2.3, and the second, whose two parallel
maps are weak equivalences by the first assertion, by §3.2.4; paste by §3.2.4.

*Needs:* §1.1.1, §1.1.2, §1.1.4, §2.1.2, §2.1.3, §3.2.3, §3.2.4; Mathlib `BifibrantObject.toHoCat`.
