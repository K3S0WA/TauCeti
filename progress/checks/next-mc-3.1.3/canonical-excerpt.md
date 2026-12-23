
**3.1.3.** Prove: suppose `C` has colimits of shape `J`, `colim : (J ⥤ C) ⥤ C` composed with `L` has a left
derived functor `Lcolim`, with `α : L_J ⋙ Lcolim ⟶ colim ⋙ L`, for the levelwise weak equivalences, and
`Lcolim` is left adjoint to `Ho(const)` by an adjunction compatible with `colim ⊣ const`: for every diagram
`F`, its unit at `L_J F` followed by `Ho(const)` applied to `α_F` is the image of the unit
`F ⟶ const (colim F)`, as for Mathlib `Adjunction.derived`. Then `c` exhibits `X` as a homotopy colimit
exactly when the induced map `Lcolim F ⟶ L X`, `α_F` followed by the image of `colim F ⟶ X`, is an
isomorphism. (Cisinski, Def. 2.3.20, with 2.3.14.)

