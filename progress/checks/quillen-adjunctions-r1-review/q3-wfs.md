# Q3 analysis: generic WFS lemma and its two model-category specializations

## Scope and provenance

This is a design-only Q3 note for three declarations in the exact candidate
`TauCeti/AlgebraicTopology/ModelCategory/Quillen.lean`:

1. `CategoryTheory.Adjunction.le_inverseImage_iff_of_wfs` (candidate lines 137--152);
2. `CategoryTheory.Adjunction.cofibrations_le_inverseImage_iff_trivialFibrations_le_inverseImage` (lines 158--163);
3. `CategoryTheory.Adjunction.trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage` (lines 167--172).

It does not cover the mapping, identity/composite/opposite, `IsQuillen`, or slice declarations. No declaration change is proposed. No Lean file is proposed, and no Lean/Lake/build/replay/verifier command was run.

Candidate verification, independently repeated here read-only:

- Git head: `7969d70ba4da12eca66b55b026689aa13b3967ab`.
- Candidate SHA-256: `d14b24213c5e552a77173affe4d4e22d911e495effa2ca08cae26a72566356b5`.
- Reference checkout: Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, toolchain `leanprover/lean4:v4.37.0`.

## What the base definitions actually say

In pinned `Mathlib/AlgebraicTopology/ModelCategory/CategoryWithCofibrations.lean`:

- `CategoryWithCofibrations C` contains only `cofibrations : MorphismProperty C` (lines 37--41);
- `CategoryWithFibrations C` contains only `fibrations : MorphismProperty C` (lines 31--35);
- `CategoryWithWeakEquivalences C` contains only `weakEquivalences : MorphismProperty C` (lines 43--47);
- `trivialFibrations C` is `fibrations C ⊓ weakEquivalences C` (line 113), and `trivialCofibrations C` is `cofibrations C ⊓ weakEquivalences C` (line 139).

Thus the notation in the specializations needs the three category-with-classes structures on each category, not the whole `ModelCategory` structure merely as a matter of type formation. In the present signatures, however, deleting `[ModelCategory C]` or `[ModelCategory D]` without adding those structures leaves `cofibrations`, `fibrations`, or the corresponding trivial classes unable to elaborate. `ModelCategory` supplies exactly those structures as instance projections (`ModelCategory/Basic.lean`, lines 46--49 and 67--70).

For truth, the extra model-category input used here is exactly the appropriate WFS instance:

- `(trivialCofibrations C, fibrations C)` at `ModelCategory/Basic.lean`, lines 76--80;
- `(cofibrations C, trivialFibrations C)` at lines 82--88.

The generic lemma already records the weaker formulation: arbitrary categories, the three class structures where applicable, and just the two relevant WFSs. Accordingly, the model-category arguments below are marked **needed to state** in their current declarations, not falsely described as the logically weakest possible axioms for truth.

Pinned `MorphismProperty/WeakFactorizationSystem.lean`, lines 38--41, defines a WFS by the two equalities `L.rlp = R`, `R.llp = L`, together with factorization. The adjunction input is mathematically relevant independently of these equalities: `LiftingProperties/Adjunction.lean`, lines 95--101, proves
`HasLiftingProperty (F.map i) p ↔ HasLiftingProperty i (G.map p)` only from an actual adjunction.

## Proposed Q3 checklist entries

The labels below have the meanings required by the PR template. In particular, **kept** always has a counterexample below; **needed to state** is not being used as a disguised truth claim.

### 1. `le_inverseImage_iff_of_wfs`

> **checked** — `[Category C]`, `[Category D]`, `F`, `G`, `L`, `R`, `L'`, and `R'` are **needed to state** the two inverse-image inequalities; `adj : F ⊣ G` is **kept** (CM3); `[IsWeakFactorizationSystem L R]` is **kept** (CM1); `[IsWeakFactorizationSystem L' R']` is **kept** (CM2). The `include adj` command correctly preserves the otherwise conclusion-invisible but logically essential adjunction premise.

Individually:

| Argument | Q3 status and reason |
|---|---|
| `C`, `[Category C]` | **Needed to state**: `L,R : MorphismProperty C`, `F`'s source, and `G`'s target require this category and its hom structure. |
| `D`, `[Category D]` | **Needed to state**: `L',R' : MorphismProperty D`, `F`'s target, and `G`'s source require it. |
| `F : C ⥤ D` | **Needed to state**: it occurs in `L'.inverseImage F`. |
| `G : D ⥤ C` | **Needed to state**: it occurs in `R.inverseImage G`. |
| `L` | **Needed to state**: it is the left side of the left inequality. |
| `R` | **Needed to state**: it is the target class of the right inequality. |
| `L'` | **Needed to state**: it is the target class of the left inequality. |
| `R'` | **Needed to state**: it is the left side of the right inequality. |
| `adj : F ⊣ G` | **Kept**: CM3 gives both WFSs but makes the displayed equivalence `False ↔ True` without adjointness. |
| `[IsWeakFactorizationSystem L R]` | **Kept**: CM1 retains the target WFS and gives `True ↔ False` without the source WFS. |
| `[IsWeakFactorizationSystem L' R']` | **Kept**: CM2 retains the source WFS and gives `False ↔ True` without the target WFS. |

No claim is made that every field of a WFS is separately indispensable in every direction of the proof. The counterexamples concern removing the stated WFS hypotheses exactly as Q3 requests.

### 2. `cofibrations_le_inverseImage_iff_trivialFibrations_le_inverseImage`

> **checked** — `[Category C]`, `[Category D]`, `F`, and `G` are **needed to state** the displayed inverse-image inequalities. `[ModelCategory C]` and `[ModelCategory D]` are **needed to state** in the present signatures because they supply the cofibration/fibration/weak-equivalence class structures; the general property can be reformulated with those structures and only the two WFSs, as in declaration 1, rather than claiming all model axioms are logically minimal. `adj : F ⊣ G` is **kept** (CM4, a genuine model-category counterexample).

| Argument | Q3 status and reason |
|---|---|
| `C`, `[Category C]` | **Needed to state**: source category for `F`, target for `G`, and base of the morphism properties. |
| `D`, `[Category D]` | **Needed to state**: target for `F`, source for `G`, and base of the other morphism properties. |
| `F : C ⥤ D` | **Needed to state**: occurs in `(cofibrations D).inverseImage F`. |
| `G : D ⥤ C` | **Needed to state**: occurs in `(trivialFibrations C).inverseImage G`. |
| `[ModelCategory C]` | **Needed to state** as written: it supplies `CategoryWithCofibrations C`, `CategoryWithFibrations C`, and `CategoryWithWeakEquivalences C`, hence both `cofibrations C` and `trivialFibrations C`. Its WFS consequence supplies truth; a weaker WFS-based restatement is possible, not a deletion with the notation unchanged. |
| `[ModelCategory D]` | **Needed to state** as written: it supplies the same three class structures on `D`, hence `cofibrations D` and `trivialFibrations D`; its `(cof, trivFib)` WFS supplies truth. |
| `adj : F ⊣ G` | **Kept**: CM4 retains both model categories, has left side false and right side true, and therefore falsifies the equivalence without adjointness. |

The WFS arguments used to apply declaration 1 are **derived** by the existing model-category instances, not extra hypotheses of this specialization.

### 3. `trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage`

> **checked** — `[Category C]`, `[Category D]`, `F`, and `G` are **needed to state** the inequalities. `[ModelCategory C]` and `[ModelCategory D]` are **needed to state** in these signatures for the class structures used by `trivialCofibrations` and `fibrations`, while the generic lemma shows precisely the weaker WFS assumptions sufficient for truth. `adj : F ⊣ G` is **kept** (CM5, with its own left/right orientation, not merely a reuse of CM4).

| Argument | Q3 status and reason |
|---|---|
| `C`, `[Category C]` | **Needed to state**: source/target of the functors and base of `trivialCofibrations C` and `fibrations C`. |
| `D`, `[Category D]` | **Needed to state**: target/source of the functors and base of the corresponding classes on `D`. |
| `F : C ⥤ D` | **Needed to state**: occurs in `(trivialCofibrations D).inverseImage F`. |
| `G : D ⥤ C` | **Needed to state**: occurs in `(fibrations C).inverseImage G`. |
| `[ModelCategory C]` | **Needed to state** as written: `trivialCofibrations C` needs its cofibration and weak-equivalence classes and `fibrations C` needs its fibration class. Its `(trivCof, fib)` WFS supplies truth; it is not asserted that every model axiom is individually minimal. |
| `[ModelCategory D]` | **Needed to state** as written for the same three kinds of class on `D`; its `(trivCof, fib)` WFS supplies truth. |
| `adj : F ⊣ G` | **Kept**: CM5 retains both model categories and makes the trivial-cofibration inclusion false while the fibration inclusion is true. |

Again, the two WFS premises required by declaration 1 are **derived** from the model-category instances.

## Countermodels and complete proofs

Throughout, `I` denotes all isomorphisms and `T` denotes all morphisms in a category. These are respectively `MorphismProperty.isomorphisms` (`MorphismProperty/Basic.lean`, line 437) and the top morphism property. Composition is written in diagrammatic order, as in Lean.

### WFS facts used by every countermodel

**Lemma A. In every category, `(I,T)` and `(T,I)` are weak factorization systems.**

Proof. An isomorphism on the left lifts against every morphism, and every morphism lifts against an isomorphism on the right; these are the pinned `HasLiftingProperty.of_left_iso` and its dual, with the property forms `llp_of_isIso`/`rlp_of_isIso` in `MorphismProperty/LiftingProperty.lean`, lines 45--51. Consequently `I.rlp = T` and `I.llp = T`.

If `i : A ⟶ B` has the left lifting property against every morphism, use it against `i` itself in the square with top `id_A` and bottom `id_B`. A lift `l : B ⟶ A` satisfies `i ≫ l = id_A` and `l ≫ i = id_B`, so `i` is an isomorphism. Hence `T.llp = I`.

Similarly, if `p : X ⟶ Y` has the right lifting property against every morphism, use the square with left vertical map `p`, right vertical map `p`, top `id_X`, and bottom `id_Y`. A lift `l : Y ⟶ X` satisfies `p ≫ l = id_X` and `l ≫ p = id_Y`, so `p` is an isomorphism. Hence `T.rlp = I`.

Every `f : X ⟶ Y` factors as `id_X ≫ f` with `(id_X,f) ∈ (I,T)`, and as `f ≫ id_Y` with `(f,id_Y) ∈ (T,I)`. These are exactly the three fields in the pinned WFS definition, so both pairs are WFSs. ∎

**Lemma B. If the category has a non-isomorphism, `(I,I)` is not a WFS.** Indeed, a WFS would force `I.rlp = I`, whereas Lemma A gives `I.rlp = T`, and `T ≠ I`. (Its factorization axiom would fail as well, but that is not needed.) ∎

Let `K` be the walking-arrow category `0 → 1`, with `k : 0 ⟶ 1`. It has no morphism `1 ⟶ 0`, so `k` is not an isomorphism. Let `U = Id_K`, and let `Z : K ⥤ K` be constant at `0`; every `Z.map f` is `id_0`, hence an isomorphism. This small category is non-discrete, which is essential: a discrete counterexample would make all the relevant iso-class inclusions vacuous.

### CM1 — the source WFS cannot simply be removed

Take `C = D = K`, the identity adjunction, `(L,R) = (I,I)`, and `(L',R') = (I,T)`. Lemma B shows that the source pair is not a WFS; Lemma A shows that the retained target pair is one.

- `L ≤ L'.inverseImage U` is true: every functor, in particular `U`, preserves isomorphisms.
- `R' ≤ R.inverseImage U` is false: its left side is `T`, its right target is `I`, and `k ∈ T \ I`.

The proposed equivalence is `True ↔ False`.

### CM2 — the target WFS cannot simply be removed

Take the identity adjunction, `(L,R) = (T,I)`, and `(L',R') = (I,I)`. The retained source pair is a WFS by Lemma A; the target pair is not, by Lemma B.

- `L ≤ L'.inverseImage U` is false at `k`, since `T k` holds but `I (U.map k)` does not.
- `R' ≤ R.inverseImage U` is true, since functors preserve isomorphisms and both classes here are `I`.

The proposed equivalence is `False ↔ True`.

### CM3 — `adj` in the generic lemma cannot simply be removed

Keep both WFSs: `(L,R) = (T,I)` on `C = K` and `(L',R') = (I,T)` on `D = K`, but impose no relationship between `U : C ⥤ D` and `Z : D ⥤ C`.

- The left inclusion `T ≤ I.inverseImage U` is false at `k`.
- The right inclusion `T ≤ I.inverseImage Z` is true, because every `Z.map p = id_0 ∈ I`.

The claimed equivalence is `False ↔ True`. For completeness, this particular pair really is not adjoint: `U ⊣ Z` would give a bijection `Hom_K(1,1) ≃ Hom_K(1,Z(1)) = Hom_K(1,0)`, but the first set is inhabited and the second empty. That additional fact is not needed for the no-`adj` countermodel.

### Three fully valid model structures on `K`

For the two specializations, use three choices of `(W,Cof,Fib)` on the same walking-arrow category:

| Name | `W` | `Cof` | `Fib` | `TrivCof = Cof ⊓ W` | `TrivFib = Fib ⊓ W` |
|---|---|---|---|---|---|
| `M₀` | `I` | `T` | `T` | `I` | `I` |
| `M_L` | `T` | `I` | `T` | `I` | `T` |
| `M_R` | `T` | `T` | `I` | `T` | `I` |

All three are model structures, with no remaining closure obligation. First, `K` has all finite limits and colimits: it is a finite poset and finite lattice with minimum `0` and maximum `1`. For a nonempty finite diagram, the meet of its objects carries the limit cone, and any cone factors through it by the definition of meet; the empty limit is `1`. Joins and `0` give finite colimits dually. All cone commutativity conditions are automatic in a poset.

Second, `I` has two-out-of-three and is stable under retracts, while `T` trivially has both properties. Both `I` and `T` are stable under retracts, so all three choices of `Cof` and `Fib` have the required retract closure.

Finally, the table shows that the two WFS pairs `(Cof,TrivFib)` and `(TrivCof,Fib)` are, in each case, either `(I,T)` or `(T,I)`. Lemma A therefore proves both lifting axioms CM4 and both factorization axioms CM5, not just the lifting inclusions. This also exactly fulfils the hypotheses of `ModelCategory.mk'` in pinned `ModelCategory/Basic.lean`, lines 118--126: category-with-classes structures, finite limits/colimits, two-out-of-three for `W`, and the two WFSs. The weak-equivalence two-out-of-three facts are standard for isomorphisms and immediate for `T`. Thus CM1--CM5 all hold; nothing here is being called a model category merely on the basis of a few membership assignments.

### CM4 — `adj` in the cofibration/trivial-fibration specialization

Take source `C = M₀` and target `D = M_L`, with `F = U : C ⥤ D` and `G = Z : D ⥤ C`; retain both model categories and omit only the adjunction premise.

- Left side: `cofibrations C = T`, `cofibrations D = I`. The inclusion `T ≤ I.inverseImage U` is false at the deliberately non-isomorphic `k`.
- Right side: `trivialFibrations D = T` and `trivialFibrations C = I`. The inclusion `T ≤ I.inverseImage Z` is true because every mapped morphism is `id_0 ∈ I`.

Hence the actual specialized equivalence is `False ↔ True`. Both directions of the analysis are non-vacuous: a concrete morphism witnesses failure on the left, while every possible right-side test morphism is sent to a proved isomorphism.

### CM5 — `adj` in the trivial-cofibration/fibration specialization

This has the opposite pair of defining classes from CM4, so use source `C = M_R` and target `D = M₀`, again with `F = U` and `G = Z`.

- Left side: `trivialCofibrations C = T` and `trivialCofibrations D = I`. The inclusion `T ≤ I.inverseImage U` is false at `k`.
- Right side: `fibrations D = T` and `fibrations C = I`. The inclusion `T ≤ I.inverseImage Z` is true because every `Z.map p = id_0 ∈ I`.

Hence this specialized equivalence is also `False ↔ True`, now for its own trivial-cofibration/fibration reasons. It is not inferred from CM4 by an equality conversion or by an assumed adjunction.

## Coverage index

| Candidate declaration / hypothesis offset | Covered arguments | Evidence |
|---|---|---|
| `Quillen.lean:128--130`, generic section variables | `C,D`, categories, `F,G`, `adj` | needed-to-state table; CM3 for `adj` |
| `Quillen.lean:137--138`, `L,R` | both property parameters and source WFS instance | needed-to-state table; CM1 |
| `Quillen.lean:137--138`, `L',R'` | both property parameters and target WFS instance | needed-to-state table; CM2 |
| `Quillen.lean:154`, `:158` specialization | source/target model structures, categories, functors, `adj` | needed-to-state table; CM4 for `adj` |
| `Quillen.lean:154`, `:167` specialization | source/target model structures, categories, functors, `adj` | needed-to-state table; CM5 for `adj` |

There are no unresolved Q3 items within this three-declaration scope and no proposed changes to the verified candidate.
