### 3.1 Homotopy colimit cocones

**3.1.1.** Define: for a category with weak equivalences `(C, W)`, a small category `J` and `F : J ⥤ C`, a
cocone `c` over `F` with point `X` *exhibits `X` as a homotopy colimit of `F`* when, for every object `Y` of
the homotopy category of `C`, composition with the image of `c` is a bijection from maps `L X ⟶ Y` to maps
`L_J F ⟶ Ho(const) Y` in the homotopy category of `J ⥤ C`. Dually a cone exhibits a homotopy limit. The
property does not depend on the chosen localizations.

**3.1.2.** Prove: the property of §3.1.1 is invariant under replacing `F` by a levelwise weakly equivalent
diagram and the cocone by the transported one, and under composing the cocone with a weak equivalence out of
its point; a cocone with point `X` exhibiting a homotopy colimit and another cocone with point `X'` exhibiting
one determine an isomorphism between `L X` and `L X'` compatible with the cocones.

*Needs:* §3.1.1.
