# Review of 16 relative-bordism branches, 30/31 December 2026

Read-only review: nothing built, no tree changed. Lean marked (not compiled) must be built first.
Every file and description was read, statements first. No false or vacuous theorem was found.
Base: all branches sit on origin/main 9a5cc9ccf8. Severity: A = must change before opening, B = a reviewer will probably ask for it, C = small.
Roadmap: every quoted sentence is in TangentialBordism/README.md word for word. Three descriptions quote the wrong section (4, 9, 10).
Open pull requests: titles and descriptions searched (relative bordism, bordism group, bordism excision, boundary pushout, regular sublevel, codimension zero embedding, immersion of a disjoint union, collar extension). No duplicate. #76483 (frontiers of embedded manifold interiors) is topological, by invariance of domain; it is near branch 3 but has no smooth statement and no extension. Name it in Q2 of branch 3. Mathlib: #31350 (open), #23138 (closed), absolute bordism only.
Not checked: the builds; the page and item numbers in Conner–Floyd (the book was not available here; the comparison below uses the relation as I know it).

## JORDAN'S LIBRARY: ONE REAL OVERLAP
"Jordan's library" = formal-math-library/quantum-topology, paths below `library/`, searched by keyword in the declaration list; four files opened.
- **`IsImmersion.sumMap` and, in part, `IsSmoothEmbedding.sumMap` of rel-bordism-basic are proved there**: Canon/Geometry/Manifold/Bordism/SmoothCob/Construction/Sum.lean, `EmbeddingAux.isImmersionOfComplement_sumMap` (any models and smoothness, for a common complement `F`), `EmbeddingAux.isEmbedding_sumMap`, and `smoothEmbeddingSumMap` (closed n-manifolds into manifolds modelled on `𝓡 n × 𝓡∂ 1`). By our rule these must not be opened as our results. See 1.
- Near, but not the same: Canon/Lemmas/Manifold/CodimensionZero.lean, `mem_nhds_of_isImmersion_of_isInteriorPoint`: only for the inclusion of a subset `M` of a vector space, conclusion `M ∈ 𝓝 x`. Branch 3 (general manifolds, local diffeomorphism, extension by zero) is not there.
- Near, but not the same: Canon/Bridge/Proofs/Manifold3/CyclicSurgery/BoundarySlope/Straight/PushCollar.lean, `continuous_extend_collar` and the crushing homotopy after it: the continuous case for a collar of a torus only. collar-extend has any compact `N` (its continuous part mostly restates main's `IsOpenEmbedding.exists_continuousMap_extend_id` for collars) and the smooth version, which is not there.
- Absolute groups are there (oriented `BordismB.SingularBordismGroup`, `UnorientedCobordismGroup X n`, `FramedBordismGroup`). **Relative cycles, bordism of pairs, exact sequences of pairs or triples, geometric excision and Mayer–Vietoris for bordism: nothing found.** "Excision" there concerns cobordism categories and singular homology.

## THE DEFINITIONS
Written out. `RelBordismCycle n X A`: a compact Hausdorff smooth n-manifold `M` with boundary and a continuous `f : M → X` with `f(∂M) ⊆ A`. `RelBordism s t`: a compact Hausdorff smooth (n+1)-manifold `W` with smooth boundary, a continuous `F : W → X`, and a smooth embedding `s.M ⊔ t.M → ∂W` (codimension zero) such that `F` restricts to the two maps and `F(z) ∈ A` for every `z ∈ ∂W` outside the image.
This is Conner and Floyd's relation (`M₁ ⊔ M₂` a regular submanifold of `∂W`, the rest to `A`), unoriented. Nothing is needed on `∂(s.M)`: it goes to `A` because `s` is a cycle. It is the relation of §2.5 and §3.3 except for the corner, see 1 A.
Tests, all right:
- n = 0: the model is `𝓡 0`, cycles are finite sets of points, `W` is a compact 1-manifold. Injectivity stops three points from bounding.
- X a point, A empty: the embedding is onto `∂W`. This is absolute bordism (proved: `emptyEquiv`).
- A = X: the condition on the free face is empty, every cycle is zero (proved: `Subsingleton`).
- (Dⁿ, Sⁿ⁻¹) → (X, A) with only the boundary going to `A`: a cycle, in general not zero. If all of `Dⁿ` goes to `A`: zero.
- ([0,1], {0,1}): the interval is a cycle with non-zero boundary, as the check of §2.5 asks.
Hidden in hypotheses: nothing harmful. Second countability follows from compactness; Hausdorff is needed (the interval with a doubled end point). `W` is in the universe of the cycles, so the group lies in `Type (max (u+1) v)` and depends on `u` formally. The free face carries no smooth structure of its own; it is an open part of `∂W` together with the common boundary (`freeFace_inter_range_incl`).

## THE THEOREMS
Group laws, exactness of the pair (also at the end in degree 0), triple, excision and Mayer–Vietoris say what their docstrings say.
Excision: interiors of `A` and `B` cover `X`; `map_compl_bijective` is the usual form, closure `U` ⊆ interior `A`. Mayer–Vietoris: `c ↦ (c, c)`, `(a, b) ↦ a - b`, composite zero. The connecting map is taken through the piece over `B`; the other choice differs by a sign, which is no difference here since `2x = 0`.

## 1. rel-bordism-basic: ready after two A changes
A. Jordan (above). `IsImmersion.sumMap` and `IsSmoothEmbedding.sumMap` are used in Basic, Cylinder and Trans, so they cannot just be deleted. Do not list them as a result. Smallest honest form, if the rule allows a helper (coordinator to decide): replace the bullet "For this: …" of the description by
   "For this, a helper: the disjoint union of two smooth embeddings is one (`IsSmoothEmbedding.sumMap`). This is also proved, with charts, in formal-math-library/quantum-topology (`EmbeddingAux.isImmersionOfComplement_sumMap`, `smoothEmbeddingSumMap`, the latter for closed manifolds in the boundary of a product model). The proof here is independent and uses the local diffeomorphisms `Sum.inl` and `Sum.inr` of main."
   and add the same credit to the module docstring of SmoothEmbedding/Sum.lean. "Independent" only if the author did not see that file. If the rule allows no helper: ask David Jordan to contribute it, and all of 1 and 6–16 wait.
A. The roadmap asks for more than the description admits. Conventions: "relative bordisms have an additional face mapping into A, collars along every face and compatible corner intersections". Replace the paragraph "The manifold `W` has no corners. …" by:
   "The manifold `W` has no corners. The roadmap describes relative bordisms with 'an additional face mapping into A, collars along every face and compatible corner intersections'. Here the corner between the cycles and the free face is rounded, as in Conner and Floyd, so the definition needs only manifolds with smooth boundary. The intersection of the faces is kept as a theorem: the free face meets each cycle exactly in its boundary (`freeFace_inter_range_incl`). A comparison with bordisms with corners is not here; it is not needed for the groups or the exact sequences."
B. `isSmoothEmbedding_incl_inl` and `isSmoothEmbedding_incl_inr` are in End.lean, but `absorbRight` here proves the first one inline. Move both to Basic.lean, after `isSmoothEmbedding_incl`, and use in `absorbRight` (not compiled):
   `isSmoothEmbedding_comp_diffeomorph (f := b.incl ∘ Sum.inl) (.sumEmpty (borderedModel n) s.M ∞) b.isSmoothEmbedding_incl_inl`.
B. Size: 609 lines in three files. Sum.lean is independent; a reviewer may ask for its own PR.
B. Here and in all later branches: `⟨Subtype.val, continuous_subtypeVal⟩` is Mathlib's `ContinuousMap.subtypeVal _`, which main uses widely. Replace (not compiled; the maps are definitionally equal).

## 2. collar-extend: ready after the text changes
B. Module docstring, "Together the two applications say that a compact manifold `M` is, up to a homotopy fixing `∂M`, …": this is not proved. Delete the sentence.
B. `contMDiff_comp_slice`, `contMDiff_lift_slice`: the names say only "smooth", the docstrings say "is an immersion". The theorems prove smoothness and an injective differential; Mathlib's `IsImmersion` is stronger as a definition. In both docstrings replace "is an immersion" by "is smooth with injective differential", and in the description "slices of the collar are immersed" by "slices of the collar are smooth with injective differential".
C. Description, third bullet: `c` is undefined. Replace "and whose level sets for values in `[1, 2)` are the slices of the collar at depth `c / 8`" by "and whose level set at `c ∈ [1, 2)` is the slice of the collar at depth `c / 8`".
C. Description, second bullet: "for a function on the collar and a global function" → "for a map on the collar and a global map to a manifold".
C. Q3, `k ≠ 0`: replace "a continuous collar gives no differentiable line" by: "`W = [0, ∞)` with a collar whose depth function is a homeomorphism equal to `d(w) = 1/2 + (w - 1/2)^3` near `w = 1/2`, and `f = d`. Then `f` along the collar line is the depth, with derivative `1`, and `f` has derivative zero at `w = 1/2`." Also list `[CompactSpace ∂W]` in `contMDiff_extend`.

## 3. codim-zero-embedding: ready after the text changes
A. Q3 admits a hypothesis without a counterexample (`1 ≤ n`), so by the template the line must begin with "declined". Replace "Q3 Hypotheses: checked —" by "Q3 Hypotheses: declined —", and the last sentence by "`1 ≤ n`: declined; the proof is by the inverse function theorem, and I have no counterexample for `n = 0`."
   The hypothesis is probably unnecessary: an immersion of codimension zero is in suitable charts a linear isomorphism. That proof would have to show that these charts send interior points to interior points.
A. "The same regular values" is claimed, one direction is proved. Three places:
   - docstring of `isRegularValue_extend_zero`: "A nonzero regular value of `α` is a regular value of its extension by zero."
   - module docstring, "with the same regular values different from zero": "and nonzero regular values of the function are regular values of the extension".
   - description, likewise if it says "same". Or prove the converse.
A. "constant on `∂M`" reads as a constant map; the hypothesis is `R (u, x) = x`. Module docstring, docstring of `continuous_extend_snd`, second bullet of the description, and Q3 ("`R` constant on the boundary"): replace "constant on `∂M`" by "which is the identity on `∂M` at all times".
B. Q2 should add: "Main has `Manifold.IsImmersion.isLocalDiffeomorph` for a source without boundary; here the source may have boundary, and the statement is at interior points."

## 4. glue-regular-value: ready after one text change
A. Transitivity is a target of §2.4, not of §2.5. Replace "2.5 Relative cycles (B1.3)" (transitivity of relative bordism) by:
   "2.4 Collared witnesses (B1.2)": "Prove reflexivity, symmetry and transitivity by these witnesses, including their relative versions."
B. `BoundaryPushout.exists_continuousMap` is an existence statement around Mathlib's `IsPushout.continuousMapDesc`. Main defines such a map in the parallel case (`ComponentPushout.desc`). Make it a definition `desc` with the two simp lemmas, or say in the docstring why existence is enough.

## 5. sublevel-embedding: ready
No finding. It has nothing to do with relative bordism itself; it can go at any time.

## 6. rel-bordism-sublevel: after 1
A. Q3 says "The conditions on the derivative of `κ` are part of the definition of a smooth embedding". That is no counterexample. Begin the line with "declined", and replace the sentence by "Declined: the condition on the derivative of `κ`, which is needed for the conclusion 'smooth embedding' by this proof; I have no counterexample. `N` Hausdorff: the interval with a doubled end point bounds three points."

## 7. rel-bordism-cylinder: after 2, 3, 4, 6
B. `nonempty_of_rounded_cylinder` assumes `hβ0 : ∀ y, 0 ≤ β y`, not named in Q3. It is unnecessary: it is used only for compactness, and `β` is bounded below since `P` is compact. Remove it and prove `hc` with (not compiled)
   `obtain ⟨m, hm⟩ := (isCompact_range hβ.continuous).bddBelow`
   and the interval `Icc (-(1 + |m|)) (1 + |m|)`, from `τ² ≤ 1 - m ≤ (1 + |m|)²` (`abs_le_of_sq_le_sq`). Otherwise begin Q3 with "declined" and name it.
B. Name also §2.4 as target ("Prove reflexivity, …", as in 4) for `nonempty_refl`.

## 8. rel-bordism-end: after 1, 2, 3 (not 7)
A. Q3: "`α ≥ 0`: … I have no counterexample." The line must begin with "Q3 Hypotheses: declined —".
B. The WAITING line is stricter than the code, which imports Basic, Collar.Extend and SmoothEmbedding.CodimensionZero, not Cylinder. Replace by "WAITING on `claude/rel-bordism-basic`, `claude/collar-extend` and `claude/codim-zero-embedding`." Then 7 and 8 can be reviewed at the same time. The docstring then may not refer to `exists_depth_push` as if it were in an imported file.
B. `endProfile`, its lemmas and `depthQuarter` are public names directly in `TauCeti` for one construction. Move them to the namespace `RelBordism`.
B. `isSmoothEmbedding_incl_inl/_inr` belong in Basic.lean (see 1).
B. Target: name §2.4 ("Construct cylinders, reversed witnesses, disjoint union and gluing.") besides §2.5.

## 9. rel-bordism-trans: after 7, 8
A. The target is in the wrong section. Replace "2.5 Relative cycles (B1.3)", "Construct relative cycles and bordisms on pairs"; the quotient is needed for …" by:
   "2.4 Collared witnesses (B1.2)": "Prove reflexivity, symmetry and transitivity by these witnesses, including their relative versions.", with the API item "collar gluing composes witnesses". The equivalence relation is needed for "3.1 Bordism quotient (B2.1)".

## 10. rel-bordism-group: after 9 and bordism-trans, bordism-group (both still not merged)
A. The boundary map and exact sequences quoted as target are not in this PR. Put first:
   "Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.1 Bordism quotient (B2.1)": "Prove all abelian group laws, pushforward identity/composition and homotopy invariance." and "the parameter and pair versions are constructed here from B1"; also the check of 3.3, "For (X,X), every relative group is 0"."
   and extend "Not here": "Section 3.1 wants the quotient over the small representatives of B1. Here it is over all cycles in `Type u`; the comparison is not here."
A. (with 13 and 15) Define the map induced by a subset here, once. See 15.

## 11. rel-bordism-boundary: after 9 and bordism-trans
B. The files import only Relative.Trans and Bordism.Trans, not Group. WAITING line: "WAITING on `claude/rel-bordism-trans` and `claude/bordism-trans`."
C. "the null-bordism is the free face": it is the free face enlarged by a collar. Say so in the module docstring and in the description.

## 12. rel-bordism-exact: after 10, 11
C. `_root_.TauCeti.RelBordant.boundary` is declared from inside `namespace RelBordismGroup`. Close the namespace first or move it to Boundary.lean.

## 13. rel-bordism-triple: after 12 (and 15 or 10, by the choice in 15)
A. `mapSubtype A B` and `excisionMap B A` of branch 15 are the same definition with the same `_mk` lemma. See 15.
A. `private abbrev incl` restates Mathlib's `ContinuousMap.subtypeVal`. Delete it and replace `incl A` by `(ContinuousMap.subtypeVal A)` and `incl _` by `(ContinuousMap.subtypeVal _)` (not compiled).

## 14. rel-bordism-cut: after 5, 7, 9
A. Q3 says itself that the conclusion of `relBordant_of_mapsTo_interior` holds without "the cycles go to the interior of `B`". Begin the line with "Q3 Hypotheses: declined —" and write "`relBordant_of_mapsTo_interior`, the cycles go to the interior of `B`: declined; the conclusion holds without it, but this is proved by excision, which uses this lemma."
B. Private `exists_mem_Ioo_isRegularValue` is a case of main's `exists_mem_Ioo_forall_isRegularValue_of_contMDiffOn` (Sard/Countable.lean). Use that with a one-element index type (not compiled), or say in Q2 why it does not apply.

## 15. rel-bordism-excision: after 10, 14
A. Duplicate definition: `excisionMap A B : (B, A ∩ B) → (X, A)` is `mapSubtype B A` of branch 13, letter for letter up to the names. A reviewer will block the second one. Keep one, in Group.lean (branch 10), after `map_mk`, with explicit `A B` (not compiled):
   ```
   variable (A B) in
   /-- The homomorphism from the bordism group of `(A, A ∩ B)` to that of `(X, B)` induced by the
   inclusion of `A`. -/
   def mapSubtype : RelBordismGroup.{u} n A (Subtype.val ⁻¹' B) →+ RelBordismGroup.{u} n X B :=
     map (.subtypeVal A) fun _ hx ↦ hx

   /-- The homomorphism `mapSubtype` on the class of a relative cycle. -/
   @[simp] theorem mapSubtype_mk (s : RelBordismCycle.{u} n A (Subtype.val ⁻¹' B)) :
       mapSubtype A B (mk s) = mk (s.map (.subtypeVal A) fun _ hx ↦ hx) :=
     map_mk _ _ s
   ```
   Move `excisionMap_map` with it as `mapSubtype_map` (proof unchanged up to names). Delete `mapSubtype`, `mapSubtype_mk` from Triple.lean and `excisionMap`, `_mk`, `_map` from Excision.lean; there write `mapSubtype B A` for `excisionMap A B`, so `mapSubtype_bijective (h : interior A ∪ interior B = univ) : Bijective (mapSubtype B A)`. Mayer–Vietoris follows. Keep `excisionEquiv`.
B. The code uses Group and Cut, not Exact. WAITING line: "WAITING on `claude/rel-bordism-group` and `claude/rel-bordism-cut`."

## 16. rel-bordism-mayer-vietoris: after 12, 15
A. `private abbrev incl` again, as in 13: Mathlib's `ContinuousMap.subtypeVal`.
B. The connecting map cannot be computed from outside: `mayerVietorisBoundary_eq` is private and uses the private `interEquiv`. Its codomain is recovered from `B` by an equality of sets, so state it publicly after pushing to `B` or with the map from the preimage (not compiled):
   ```
   /-- The connecting homomorphism: if a class `x` of `(B, A ∩ B)` and a class `w` of `X` agree over
   `(X, A)`, it sends `w` to the boundary of `x`. -/
   theorem mayerVietorisBoundary_eq (h : interior A ∪ interior B = univ)
       {w : BordismGroup.{u} (n + 1) X} {x : RelBordismGroup.{u} (n + 1) B (Subtype.val ⁻¹' A)}
       (hx : excisionMap A B x = ofAbsolute (n + 1) A w) :
       map (.inclusion inter_subset_right) (mayerVietorisBoundary h w) =
         map (.subtypeVal _) (boundary x)
   ```
   It follows from the present private lemma and `map_inter_right`. It determines the class only after mapping to `B`; if a full characterisation is wanted, make `interEquiv` and the private lemma public.

## ORDER
Now, after the text changes: 2, 3, 4, 5; 1 after the decision on `sumMap`.
Then 6; then 7 and 8 together; then 9; with bordism-trans and bordism-group merged: 10, 11 and 14 together; then 12 and 15; then 13 and 16.
Stacked pull requests are not allowed, so each step waits for the merge of the one before. Sizes and cuts are reasonable; all proofs are at most 50 lines without the statement and no line exceeds 100 characters.
