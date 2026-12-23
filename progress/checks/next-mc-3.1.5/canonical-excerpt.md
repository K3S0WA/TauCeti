Canonical source: TauCetiRoadmap origin/main 6a08b506946b64b1a6cbdf32bbddf62fb0b1e0f4, ModelCategories README lines 313–327.

**3.1.5.** Prove: a left Quillen functor `Φ : C ⥤ C'` between model categories that preserves the initial
object and colimits of shape `J` (for instance a left adjoint), in the presence of model structures as in
§3.1.4 on `J ⥤ C` and `J ⥤ C'` for which postcomposition with `Φ` is left Quillen and whose cofibrant
diagrams are levelwise cofibrant, as for the projective structures, sends a cocone with cofibrant point `X`
on a levelwise cofibrant diagram `F` that exhibits a homotopy colimit to one that exhibits a homotopy
colimit.

*Proof route.* As `Φ` preserves the initial object, postcomposition with `Φ` preserves cofibrant objects,
and so does `colim`, a left Quillen left adjoint. Take a weak equivalence `F' ⟶ F` with `F'` cofibrant.
Then `F' ⋙ Φ` is cofibrant, and `F' ⋙ Φ ⟶ F ⋙ Φ` is a levelwise weak equivalence by §1.1.1, as `F'` and
`F` are levelwise cofibrant. Up to the isomorphism `colim (F' ⋙ Φ) ≅ Φ (colim F')`, which holds
because `Φ` preserves colimits of shape `J`, the induced map `colim (F' ⋙ Φ) ⟶ Φ X` is the image under `Φ`
of `colim F' ⟶ X`. That map is a weak equivalence between cofibrant objects by §3.1.4, so its image is a
weak equivalence by §1.1.1. Conclude by §3.1.4.
