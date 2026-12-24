Canonical source: TauCetiRoadmap origin/main 721a307d2d76e4b95b1e4b4f0e49d4be730de5fa,
TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md lines 443–454.

**3.3.5.** Prove the gluing lemma: a map of spans of cofibrant objects whose legs toward one side are
cofibrations and whose three components are weak equivalences induces a weak equivalence of pushouts;
dually for cospans of fibrant objects whose legs toward one side are fibrations. (Cisinski, Cor. 2.3.29.)

*Proof route.* By §3.3.2 both pushout squares are homotopy cocartesian. By §3.1.2 the cocone of the second
pushout, composed with the map of spans, exhibits its point as a homotopy colimit of the first span. The
map of pushouts is compatible with the two cocones on the first span, so its image in the homotopy category
is the isomorphism of §3.1.2, and it is a weak equivalence by §1.1.4. The dual statement is the first one
for `Cᵒᵖ`.

*Needs:* §1.1.4, §3.1.2, §3.3.2; Mathlib the model structure on `Cᵒᵖ`.
