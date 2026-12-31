Title: feat: a braided fusion category is modular iff only the unit is transparent

Roadmap: BraidedFusionAndModularData

This PR proves that the S-matrix of a braided spherical fusion category over an algebraically closed field of characteristic zero is invertible if and only if the tensor unit is its only transparent simple object. Target: `TauCetiRoadmap/BraidedFusionAndModularData/README.md`, "3.3 Modular identities over algebraically closed characteristic-zero fields": "Also prove, over the same `k`, that `S` is invertible if and only if the tensor unit is the only transparent simple class, equivalently `C′ ≃ Vec_k`." It is also an input to "1.2 Transparent centre and factorizability". On main are the implication from an invertible S-matrix (`Modular/Transparent.lean`) and the identities for an invertible S-matrix (`Modular/Verlinde.lean`); the new implication is the converse.

- `isUnit_sMatrix_iff_globalDim_ne_zero_and_forall_transparent`: in any characteristic, `S` is invertible if and only if the global dimension is nonzero and every transparent simple object is isomorphic to the unit. `isUnit_sMatrix_iff_forall_transparent` is the case of characteristic zero.
- `transparentCenter_repr_of_sMatrix_mulVec_simpleDim_ne_zero`: a simple class `b` with `(S *ᵥ d)_b ≠ 0` is transparent. `transparentCenter_repr_iff_forall_sMatrix_eq`: for nonzero global dimension, `b` is transparent if and only if `S_bj = d_b * d_j` for all `j`.
- `sum_rightDim_smul_leftPartialTrace_whiskerRight_comp_braiding`: the handle slide, in a braided pivotal fusion category, for any object encircled by all simple objects weighted by their dimensions.
- `Center.averageHom` (new file `Center/Average.lean`): the average of a morphism `f` of `C` between objects of the Drinfeld centre. It is the unit of `forget ⊣ induction`, followed by the induced morphism of `f` and the counit of `induction ⊣ forget`. It is linear and natural, and is multiplication by the global dimension on morphisms of the centre. In the pivotal case `averageHom_f` writes it as a sum of loops. The handle slide says that the average of `𝟙 X`, from `X` with the reverse braiding to `X` with the braiding, commutes with the half-braidings.
- `normalizedExactPairing_evaluation_eq_smul` compares two pairings already on main; `averageHom_f` needs it.
- In `Verlinde.lean` two steps of existing proofs become the lemmas `sMatrix_mulVec_simpleDim_eq_single` and `sMatrix_sq_of_sMatrix_mulVec_simpleDim`, which do not assume that `S` is invertible. The statements of `IsUnit.sMatrix_mulVec_simpleDim` and `IsUnit.sMatrix_sq` are unchanged.

Sources: the two criteria are Corollaries 2.14 and 2.16 of M. Müger, *On the structure of modular categories* (arXiv:math/0201017), where Remark 2.17 also mentions a proof by a handle slide. The average is the map of Lemma 3.10 in his *From subfactors to categories and topology II* (arXiv:math/0111205), there defined by the formula with loops; here it is defined by the adjunctions, and the formula is a theorem.

Not here: the equivalence of a trivial transparent centre with `C′ ≃ Vec_k`, the rank formula of [EGNO] Theorem 8.20.7, and factorizability.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. Mathlib has the Drinfeld centre and braided categories, but no S-matrix, spherical category or induction functor to the centre; I searched its category theory for these terms and its open pull requests for the criterion.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — on main I looked for averages over simple objects, handle slides, and invertibility of `sMatrix` as a conclusion. Main has the average only for `f = 𝟙` (the identity in `Center/Induction/LeftAdjunction.lean`, used here). In open PRs I searched for transparent simple objects, nondegenerate braidings, handle slides, encircling, averages, the Drinfeld centre and an invertible S-matrix, and read the descriptions of #67861, #67251, #72508 and #71027. None contains these results; #67861 names the criterion as remaining. I did not read the code of these PRs.
- Q3 Hypotheses: declined — I have no counterexample for the following and did not remove them. `globalDim C ≠ 0` in `transparentCenter_repr_iff_forall_sMatrix_eq` and `[CharZero k]` in `isUnit_sMatrix_iff_forall_transparent`; I expect that the second can be removed through factorizability, which is not on main. Sphericality in the results on the S-matrix. `[∀ X Y : C, FiniteDimensional k (X ⟶ Y)]`, of which the unit object should suffice, is the convention of the neighbouring files. `[IsAlgClosed k]` belongs to the definition of the S-matrix on main; split fields are a separate roadmap item, 3.4.
- Q4 Section variables: changed — `omit` on two lemmas that do not use all of the section's instances.
- Q5 Proofs of at most 50 lines: checked — all are under 40 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
