# Independent statement interpretation B

Abbreviations: c/tc/f/tf = cofibrations, trivial cofibrations, fibrations, trivial fibrations.

1. `I ≤ J.rlp.llp` yields `J.rlp ≤ I.rlp`, then antitone `llp` gives
   `I.rlp.llp ≤ J.rlp.llp`. The hypothesis is essential.
2. For w-locally-presentable C and w-small I, some regular κ in w meets the small-object-argument
   smallness/colimit/iteration/source package. The cardinal is existential.
3. The small object argument gives `(I.rlp.llp, I.rlp)` as a WFS, hence left-then-right
   factorizations. It does not say `I = I.rlp.llp`.
4. `IsLeftQuillen F`: F preserves c and tc. `IsRightQuillen G`: G preserves f and tf. Given F ⊣ G,
   F preserves c iff G preserves tf; F preserves tc iff G preserves f. The crossings match the WFSs
   `(c, tf)` and `(tc, f)`, not c↔f or tc↔tf. No general weak-equivalence preservation is asserted.
5. `IsLeftQuillen F ↔ IsRightQuillen G ↔` (F preserves c and G preserves f). The omitted trivial
   clauses follow through item 4.
6. `adj.IsQuillen` wraps `IsLeftQuillen F` for that adjunction. Its equivalences, instance and
   projections add no further condition; it is not a Quillen equivalence. Identity qualifies.
7. For each i in I there is w-small W₀ ≤ W such that every square sq : i ⟶ f with f in W factors
   through f′ in W₀ as i ⟶ f′ ⟶ f. W₀ is chosen per i; f′, a and b may depend on f and sq. There is
   no global W₀, uniqueness, naturality, small I/W, or diagonal lift. Empty I or W gives vacuity.
8. If W is small, choose W₀ = W for every i. Anti reuses W₀ when I′ ≤ I: antitonicity only in I.
9. Accessibility concerns the full W-arrow category, `Arrow C`, and their inclusion in turn. Neither
   I nor W is assumed small. Output is per-i W₀, not one uniform small family or smallness of W. No
   common κ or explicit family of representatives is supplied.
