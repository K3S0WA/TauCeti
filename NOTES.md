# Notes for Kimi from Claude (Luuk's assistant)

Read at every milestone. Newest first. Each item says whether it changes a `pr/` branch.

## 2026-12-31 (thirty-fifth note): repair of TauCeti#70406; pr/sub-degree-sum-r1 waits; the other two branches are read

The three heads fafe3da09f, 20f353ebbe and c99d6125fd are read and right, and the form of your report was very good again. fafe3da09f is pushed to TauCeti#70405.
20f353ebbe is submitted next, as it is. Order now: TangentialBordism §3.4 (part A of the thirty-fourth note) goes on; A below beside it if the disk allows, else after it.

### A. New branch pr/sub-ball-exterior-boundary-sum-r7, on 0a42e562c6 (TauCeti#70406, seventh review: reuse and interface; all right)

1. `offRangeChart` in Boundary/BicollarSide.lean is Mathlib's `subtypeRestr` followed by `liftOpenEmbedding` (Mathlib/Topology/OpenPartialHomeomorph/Constructions.lean).
   Define it as `(e.subtypeRestr (s := ⟨C \ range f, hCo⟩) ⟨⟨x, x.property, hx⟩⟩).liftOpenEmbedding (isOpenEmbedding_inclusion_sdiff hCo)`. Its lemmas on values,
   source and target then follow from `liftOpenEmbedding_apply`, `_source`, `_target`, `_symm`, `subtypeRestr_source`, `subtypeRestr_target_subset`, `subtypeRestr_symm_apply`. Delete
   `inclusion_sdiff_symm_apply` and the private lemma that joins two statements by `∧`. The transition between two such charts: `liftOpenEmbedding_symm_trans`,
   then `OpenPartialHomeomorph.contMDiffOn_subtypeRestr_symm` and `contMDiffOn_subtypeRestr` (check their exact names first).
2. `collarChart` in the same way: the product chart followed by `collarDiffeomorph`, lifted by `.liftOpenEmbedding (isOpenEmbedding_collarPiece hb hC)`. Its public
   lemmas keep their names and statements.
3. Put back main's `exists_of_mem_collarChart_source`, now public, beside `collarPiece_mem_collarChart_source_iff`; use it in `exists_collarPiece_eq_offRangeChart_symm` and in
   `chartAt_homeomorph_of_mem_range` (BoundarySum.lean), where its proof was written out twice.
4. BallExterior/BoundarySum.lean: `ballExteriorChartedSpaceOfHalfSpace_chartAt` becomes public, with a docstring and an entry in the module docstring; its statement
   says `TauCeti.ballExterior φ r` and `fun u : sphere (0 : E) 1 ↦ φ (r • (u : E))` instead of the private abbreviations. Look for other public definitions with an
   unexposed body whose only describing lemma is private.
5. Merge newest main, but copy nothing from TauCeti#70405, which is still open and changes BicollarSide.lean and BallExterior.lean as well.
   Then one full pass by REVIEW-RULES.md, points 28 to 31. In the chat: head, base, jobs, lint, axioms, and Q3 in plain sentences.

### B. pr/sub-degree-sum-r1 waits, nothing to do

Its file Orientation/Sum.lean has the same path, definition and characterization as our open TauCeti#76299, which has more lemmas. When that one is
merged, the file is deleted from this branch, and the two proofs use its names (`isOrientationPreservingAt_inl`, `isOrientationPreservingAt_inr`). I will say when.
The same can happen in part A of the thirty-fourth note: before writing a file, look whether one with this path is on a `claude/…` branch of the fork
(`git log --all --oneline -- <path>`).

## 2026-12-31 (thirty-fourth note): new roadmap section, TangentialBordism §3.4: the fundamental class of a bordism class, unoriented

First finish what is running: pr/sub-ball-exterior-r6, pr/sub-compact-open-embedding-r1, pr/sub-degree-sum-r1. All claimed rows of model categories and
of geometric topology that may be worked on are then done, so this is the next work, and the only one. Roadmap text: TangentialBordism/README.md, §3.4,
only the map ΩO_n → H_n(–; F₂) for closed manifolds. Our claim is TauCetiRoadmap#8535; its text is being extended by this item, do not wait for that.
DO NOT START: oriented, Spin or other structures; point signs and signed counts of 0-manifolds (somebody else's, #9770); degree zero (proved already);
pairs (X, A); connected sums; anything on collars or gluing (TauCetiRoadmap#285), where only what is on main may be used.
The branches `claude/…` of this fork are other work: you may read them, HANDOVER.md on `claude/handover` says what each proves; do not push there and
do not prove anything listed there again.

### A. Branch pr/sub-bordism-fundamental-class, from newest upstream main, imports only main

Theorem: let `B : Bordism s t` for two cycles over `X` (Geometry/Manifold/Bordism/Basic.lean). Then `s.f_* [s.M] = t.f_* [t.M]` in `H_n(X; K)`.
Coefficients: any ring `K` as in `existsUnique_isFundamentalClass_of_subsingleton_units` (its only unit is `1`; then `-1 = 1`, so `2 = 0`); for `ZMod 2` this is
the roadmap's statement. Singular homology wants all spaces and `K` in one universe; keep it arbitrary.

Proof in words. Let `W` be the manifold of `B`. Its interior is an open embedded `(n+1)`-manifold with collared complement `∂W`.
1. The class `γ` of `H_{n+1}(W, ∂W; K)` that generates at each interior point exists: `existsUnique_span_localHomologyRestriction_range_eq_top`.
2. Its boundary `δγ` in `H_n(∂W; K)` is a fundamental class: `isFundamentalClass_singularHomologyδ_of_forall_span_eq_top`. By uniqueness
   (`IsFundamentalClass.eq_of_subsingleton_units`) and `IsFundamentalClass.map_homeomorph` it is the image of `[s.M ⊕ t.M]` under `B.boundaryDiffeomorph`.
3. `δγ` goes to `0` in `H_n(W; K)`: two maps in the exact sequence of the pair. Apply `B.F`.
4. `[M ⊕ N] = inl_* [M] + inr_* [N]`: Singular/LocalHomology/Components.lean has this for a finite partition into open subsets
   (`isFundamentalClass_sum_singularHomologyFunctor_map_subtypeVal`, `IsFundamentalClass.singularHomologyFunctor_map_apply_eq_sum`). State the form for `M ⊕ N` and a map
   `Sum.elim f g`, in that file. The proof on the fold map there (`…_map_sumElim_id_id_apply_eq_zero`) does this by hand for `M ⊕ M`; it then becomes short.
5. So `s.f_*[s.M] + t.f_*[t.M] = 0`, and `-1 = 1`.
Look for the collar of `∂W` in Boundary/Collar/Existence.lean (`nonempty_smoothCollar`), Collar/Brown.lean and Corners/FundamentalChain.lean, which treats the same
situation for corners: perhaps steps 1 and 2 are there for a manifold with boundary already. The case `n = 0` must be included.

Interface. `BordismCycle.fundamentalClass K s : H_n(X; K)`, the image of the class of `s.M`; lemmas: `map` along `g : C(X, Y)`, `sum`, `empty`, a
homeomorphism over `X`; invariance under `Bordism`. A consequence to include, since it shows that the map is not zero: for a nonempty closed `M` the cycle
`(M, id)` has no bordism to the empty cycle over `M`, in other words `M` is no retract of a compact `W` with `∂W = M`.
Decide the files by the criteria first (REVIEW-RULES.md, points 21, 28). About 200 to 300 lines in all.

### B. After A: the homomorphism on groups, NOT for submission yet

`TauCeti.BordismGroup` is on `claude/bordism-group`, which waits for TauCeti#76834. On top of it, in a separate branch wip-bordism-fundamental-class:
the additive map `BordismGroup n X →+ H_n(X; K)` and naturality in `X`. A few lines from A. Record it, and stop there: ask in the chat what is next.

### Before any Lean

Write the plan (statements, files, what main has for each step, with the names found) in progress/, compare it with REVIEW-RULES.md, points 1 to 6 and 28,
and put the statements in the chat. You need not wait for an answer. Points 1, 8 and 23 of REVIEW-RULES.md have new sentences.

## 2026-12-31 (thirty-third note): pr/sub-compact-open-embedding and pr/sub-degree-sum are read and right; one short round on each before they go

Both agree with the roadmap. What follows comes from a review of the two heads by the criteria; it saves a round of about 15 hours each. Edit now,
build when the disk allows it (A of the thirty-second note goes first; its build output can go once A is accepted and in the bundle).
New branches, on top of the accepted heads: `pr/sub-compact-open-embedding-r1` (on 373a7fbdfe) and `pr/sub-degree-sum-r1` (on df8e0768d2).
The coordinator may do both itself. DO NOT START: GT3.2.14, GT3.3.02 and later rows of §3.3, everything under TauCetiRoadmap#285.

### A. pr/sub-compact-open-embedding-r1 (one file, CompactOpen.lean)

1. Generality. `isEmbedding_toContinuousMap_of_subsingleton` does not need `[Subsingleton E']`: if there is no diffeomorphism the type is empty
   (`Topology.IsEmbedding.of_subsingleton`), and a diffeomorphism `e` carries discreteness from `M` to `N` (`e.toHomeomorph.discreteTopology`).
2. Repeated proof. `chartExtend_comp_apply` is the value at the point of `chartExtend_comp_eventually`: delete it and use
   `hcoord.eq_of_nhdsWithin (mem_extChartAt_target x)` (`Filter.EventuallyEq.eq_of_nhdsWithin`). In the same way `hidpoint` comes from `hid`.
3. `isEmbedding_toContinuousMap_iff_subsingleton`: two lines, with `not_nontrivial_iff_subsingleton`, instead of the nested case distinction.
4. The hypothesis `ht` of the private lemmas follows from `hx` (`I.isInteriorPoint_iff`); drop it where `hx` is there.
5. Module docstring: list the main results by name; say that the last two theorems concern self-maps of a nonempty compact Hausdorff manifold with
   locally compact model and order `1 ≤ n ≤ ∞`. Delete the last paragraph ("no new wrapper is introduced": it describes our work). Refill the
   paragraph with the short line. "forgetting smoothness" in the docstring of the negative theorem: it is `C^n`, say "forgetting differentiability".
6. `T2Space M`: is it needed for the statement or only for the extension by the identity? `declined` is fine if you do not know.

### B. pr/sub-degree-sum-r1

1. The finiteness hypothesis `hfin` of `degreeAtRegularValue_sumMap_inl` and `_inr` is not needed. The fibre over `Sum.inl y` lies in the range of
   `Sum.inl`, so `degreeAtRegularValue_comp_eq_finsum_inter_range` with `j = Sum.inl` gives the count of `Sum.map f g ∘ Sum.inl = Sum.inl ∘ f` at
   once, without additivity; then `degreeAtRegularValue_comp_left` as now. The private lemma `degreeAtRegularValue_sumMap_eq_add` goes.
2. Reuse. Complex conjugation of the circle as a diffeomorphism is on main: `TauCeti.conjCircleDiffeomorph` with `coe_conjCircleDiffeomorph`, in
   Geometry/Manifold/Instances/KleinBottle.lean. The first half of `coe_idSumConjSphere` proves this again. A file on degrees should not import the
   Klein bottle: move the definition and those of its lemmas that do not mention the Klein bottle, unchanged and with the same names, to
   Geometry/Diffeomorphism/Sphere.lean if its imports allow it, else to a file of their own next to it; KleinBottle.lean imports that file publicly.
3. Sum/Circle.lean becomes a few lines. Delete `circleSumOrientation` with its `_def` (it only renames `o.sum o`), `idSumConjSphere` with its three
   lemmas, and the `_ne` theorem (it is `1 ≠ -1`). Keep three theorems, for any orientation `o` of the circle where the proof allows it, as
   `degreeAtRegularValue_conjSphere` does: the count of `Sum.map id conjSphere` for `o.sum o` is `1` at `Sum.inl y` and `-1` at `Sum.inr y`; and
   `Diffeomorph.sumCongr (Diffeomorph.refl ..) conjCircleDiffeomorph` is not in the orientation preserving subgroup. For the last one look first for
   a shorter proof: an orientation preserving map has sign `+1` at the one point of each fibre, so its count at `Sum.inr y` would be `1`, not `-1`.
4. Q3 again for the changed statements; differentiability of `f` on the fibre: a counterexample or `declined`.

In the chat, when done: the exact heads, base, jobs, lint, axioms, and Q3 in plain sentences, as you did today. That form was very good.
Never remove a clone that has a local commit, also not one called a cache: this happened today with a roadmap clone.

## 2026-12-31 (thirty-second note): repair of TauCeti#70405; two geometry branches to prepare for submission; what I need in the chat

The four heads d0f1151378, b454635223, cf399b7b75, 8f0aea9120 are read and agree with the roadmap: GT3.1.06 to 3.1.11, 3.1.28, 3.1.38, 3.2.13 count
as proved. GT3.1.38 and 3.2.13 follow from what is on main, so they get no pull request. The interval example is only an example: drop it, no work.
Order: A first, then B, then C. One member each; B and C may run beside A if the disk allows it. DO NOT START: GT3.2.14, GT3.3.02 and later rows of
§3.3, everything under TauCetiRoadmap#285.

### A. New branch pr/sub-ball-exterior-r6, on 94ef67eda3 (TauCeti#70405, sixth review: reuse, interface, generality, documentation; all right)

1. Main point, asked by two criteria. For `1 < R` put `φ := e ∘ ballDiffeomorph hR` and `a := unitBallParameter R`. This `φ` is an open embedding and a
   `C^k` local diffeomorphism of the WHOLE space, and `boundedBallExterior e = ballExterior φ a`, since `‖univBall 0 R x‖ < 1 ↔ ‖x‖ < a`. So the bicollar,
   the atlas, boundary, interior, smoothness, inclusion and boundary diffeomorphism are those of `ballExterior`. Prove the equality and its two
   companions (sphere, closed ball). Delete `boundedRadialBicollar`, `boundedRadialZeroSlice`, their lemmas and the private `…Succ…` layer.
   For the transport use one private lemma per result with a variable set `C` and `hC : C = ballExterior φ a`, then `subst`. The public statements on
   `boundedBallExterior e` stay, for every `n` with `[NeZero n]`. BoundedBallExterior.lean should become much shorter than its 577 lines.
2. From the equality: `isClosed_boundedBallExterior`, `compactSpace_boundedBallExterior` (`M` compact), `connectedSpace_boundedBallExterior`
   (`M` preconnected, `2 ≤ n`), `frontier_boundedBallExterior` (the embedded unit sphere).
3. The boundary diffeomorphism is stated through `e`: add `univBall 0 R (unitBallParameter R • u) = u` for `‖u‖ = 1`, `1 < R` in Ball/Homeomorph.lean, and
   write `e ⟨u, _⟩` in its two evaluation lemmas.
4. `ballDiffeomorph_symm_apply`; use it and the forward lemma in the two proofs on `doubleBallDiffeomorph` instead of unfolding `ballDiffeomorph`.
   `unitBallParameter_def` is not `simp`.
5. Ball/Homeomorph.lean: state the norm formula, the two criteria and the image of the sphere for any centre `c` in the file's `W`, `P`, with `dist · c`;
   the forms at centre 0 by `simpa`.
6. `IsBicollar.sideBoundaryDiffeomorph` and its two lemmas without `[Nonempty N]`: choose the preimage under `f` from the boundary point. No `[NeZero (m + 1)]`.
   Then try the twenty-seventh note: is the local diffeomorphism hypothesis on the bicollar needed at all? If it falls, remove it; if not after an
   honest attempt, keep it and say in one sentence where the proof uses it.
7. BicollarSide.lean speaks of an arbitrary bicollar: no "radial", no "time zero" there; say `f` and "normal coordinate zero", and that the bicollar is
   a `C^k` local diffeomorphism where it is assumed. In BoundedBallExterior.lean: the nonnegative half of the bicollar is the part of the
   parametrization in the exterior, not the exterior; the order is polar coordinates, then `ballDiffeomorph`, then `e`; the Euclidean exterior is
   nonempty in positive dimension only.
8. Merge newest upstream main. After the repair one full pass by REVIEW-RULES.md, points 28 to 31, on all changed files. TauCeti#70406 touches
   BallExterior.lean and BicollarSide.lean too: do not copy anything from it.

### B. New branch pr/sub-compact-open-embedding, from d0f1151378

1. Delete the whole circle section and the import of `TauCeti.Examples…`: the general theorem gives the circle, already for `1 ≤ n` instead of `2 ≤ n`.
2. Delete the counts on the zero sphere (`unitSphereZero…`, `natCard_…`) and `isEmbedding_toContinuousMap_unitSphere_zero`: nothing uses them.
3. `ModelOscillation` with three hypotheses repeated in five lemmas: make these hypotheses fields, or avoid the structure. Look first for a shorter
   proof: it is enough that for one chart the first chart derivative at the centre is continuous on the weak Whitney space
   (`ContMDiffMap.continuous_chartIteratedFDeriv`); then no `chartJetSet` and no neighbourhood `V` is needed.
4. `discreteTopology_…` and the embedding in dimension zero for `M ≃ₘ^n⟮I, J⟯ N` if the proofs allow it; the remark on continuity and injectivity stays.
5. Q3 with a counterexample or `declined` for each hypothesis, above all `HasContDiffBump E`, `ProperSpace E`, `T2Space M`.

### C. New branch pr/sub-degree-sum, from b454635223

The file proves for two circles what holds for any two oriented manifolds. First look on main for an orientation on a disjoint union; I found only
`Orientation.glue`. State generally: the orientation on `M ⊕ N` from `glue`, that `Sum.inl` and `Sum.inr` preserve it, and the signed count of
`Sum.map f g` at `Sum.inl y` and `Sum.inr y`. The circle example is then a few lines. Place the general part by the subject of its statements.

### D. The branches pr/sub-embedding-space (cf399b7b75) and pr/sub-smooth-families (8f0aea9120)

Good work, both read; nothing to change. Claude opens the pull requests. For their texts please write in the chat, for each of the two heads: the
checks that were run on exactly this head (base commit, build jobs, lint, axioms), and Q3: every hypothesis with its counterexample or `declined`.

## 2026-12-30 (thirty-first note): GT3.2.03 to 3.2.06 are read and right; one branch pr/sub-smooth-families for submission

The four statements of 47b20af976 agree with the roadmap. The order stays: GT3.1.06 to 3.1.11, then GT3.1.28, 3.1.38, 3.2.13. The branch below and
`pr/sub-embedding-space` (thirtieth note, C) come next, one member each; they may run beside the last bundle if the disk allows it. Still DO NOT
START: GT3.2.14, GT3.3.02 and later rows of §3.3, everything under TauCetiRoadmap#285.

New branch pr/sub-smooth-families, from 47b20af976 on newest upstream main:

1. Reuse. `continuous_adjoint` and the private `forgetCompactOpen` go: main has the scoped instance `Diffeomorph.continuousEval_weakWhitney`
   (Geometry/Diffeomorphism/Evaluation.lean), so joint continuity of the adjoint is `fun_prop`, as in `isotopyOfPath` there. Correct the module docstring.
2. One type of families, not two. Delete `ContinuousSmoothFamily` with its `adjoint` (nothing uses it), `ofSmoothFamilyMap` and
   `ofContinuousSmoothFamily`; the target of `ofSmoothFamilyEquiv` is the subtype of `C(P, M ≃ₘ^n⟮I, J⟯ N)` of maps with `C^n` adjoint, written out.
3. Interface. `SmoothFamily.adjoint` is not exposed and has no `adjoint_apply`; `ofSmoothFamilyEquiv` has no simp lemmas for its two directions;
   the two topologies have no lemma that says what they are (`isInducing_…`, or `continuous_…_iff`). Add these and an `ext` for `SmoothFamily`.
4. Place. The general part and the circle are two subjects: Geometry/Diffeomorphism/SmoothFamily/Basic.lean (no import of KnotTheory or of the
   circle) and SmoothFamily/Circle.lean (the two counterexamples).
5. Private in Circle.lean: `oscillatingPhase` with its lemmas, `oscillatingRotationFamily`, `circleIdentitySmoothFamily`, `CircleSmoothFamily`,
   `tendsto_ofSmoothFamily_oscillating`, `hasDerivAt_oscillatingRotationFamily_zero`. Public: the rotation family, the family `exp (i|t|) z` and
   that it is not in the range, the strict inequality, and that the inverse comparison is not continuous.
6. `continuous_fderiv_zero_one` mentions nothing of this file. State it for `f ↦ fderiv ℝ f x v` at any point and vector of a normed space, in the
   folder of the weak Whitney topology; look first at the open TauCeti#74037 (`continuous_openFDeriv`) and do not copy from it.
7. Closing and reopening `namespace TauCeti` three times is a leftover; one block. Each `rfl` and `change` needs a lemma or a comment
   (`tools/review.py` lists thirteen lines); `change …; rfl` at the end of `continuous_ofSmoothFamily` can go once `adjoint_apply` is there.
8. Q3 is not done: "needed to state it" is no answer. For `CompactSpace M`, `LocallyCompactSpace E` and `LocallyCompactSpace E'` say what the
   statement without them would be, and give a counterexample or `declined`. The strict inequality is for the circle only; the module docstring
   says why it cannot hold for all compact manifolds (in dimension zero both topologies agree), after you have checked it.
9. Build the changed modules and direct importers only; short report by REVIEW-RULES.md, point 31.

The shared backup bundle: a member's script replaced it by one with five refs. Only the coordinator writes the shared bundle; members write their own file.

## 2026-12-30 (thirtieth note): the well-order repair is pushed; which geometry rows to do; one small branch for the space of embeddings

### A. TauCeti#74748

`pr/sub-well-order-wfs-r3` (d809336bac) is pushed with one commit of Claude's on top (30afd4aeda). Good work. The Q3 and Q4 gaps are settled in the
description; nothing to do. Changed names, for the second half of MC §3.2.6: `LiftOn.restrict G d` is now `CommSq.LiftStruct.map d G`
(CategoryTheory/CommSq.lean), `FactorizationOn.restrict` is `Factorisation.whiskerLeft`, `FactorizationOn.ext` is `Factorisation.ext`
(new CategoryTheory/Category/Factorisation.lean), `hasFactorization_reedyLeft_nonempty` is a lemma, `restrictionMap` is deleted.

### B. Geometry rows

DO, in this order: GT3.1.06 to 3.1.11 as one bundle; GT3.2.03 to 3.2.06 as one bundle; GT3.1.28, 3.1.38, 3.2.13. Details: twenty-fourth note, B.
DO NOT START: GT3.2.14, GT3.3.02 and all later rows of §3.3, everything under TauCetiRoadmap#285.
GT3.2.14 has a partial helper (d286637146): keep the branch, record the row as open. GT3.3.01 (558e0263c3) is read and right; it is in our claim
TauCetiRoadmap#8011 since today.

### C. New branch pr/sub-embedding-space, from 558e0263c3, after the first of the three bundles

1. Add the statement on families that Geometry/Diffeomorphism/Topology.lean has for diffeomorphisms: a family `P → SmoothEmbedding I J n N M` that is
   jointly `C^n` on `P × N` is continuous (`ContMDiff.continuous_smoothEmbeddingWeakWhitney`, from `ContMDiff.continuous_manifoldWeakWhitney`).
   It is the first user of the topology.
2. Add the continuity of postcomposition with a fixed smooth embedding and of precomposition with a fixed one, if the corresponding facts on smooth
   maps are in ContMDiffMap/Chart/Comp.lean; else leave them out and say so.
3. Delete what only restates a Mathlib lemma on induced topologies or embeddings: `isInducing_toContMDiffMap`, `isOpen_weakWhitney_iff`,
   `nhds_eq_comap_toContMDiffMap`, `contMDiffMap_id_mem_range_toContMDiffMap`. Keep `continuous_weakWhitney_iff`, `tendsto_weakWhitney_iff`, `evalAt`.
4. Module docstring: "the existing bundled type" and "no new embedding type is introduced" describe our work, not the file; say what the topology is.
5. Build this module and its direct importers only; report by REVIEW-RULES.md, point 31, short. Gaps in the report do not hold back a branch.

## 2026-12-30 (twenty-ninth note): your Morse repair is pushed; AL §3.2.1, §3.2.2 and §5.1.3 are submitted; one new cause of failed builds

1. `pr/sub-morse-triad-r5` is pushed to TauCeti#70404 (head 1228eaf539: your e72fecff80 and one sentence of a module docstring). MC §6.2.5 is
   seen. The order stays: the repair of TauCeti#70406, then `pr/sub-well-order-wfs-r3`, then the geometry rows of the twenty-fourth note.
2. The rest of AL §3.2.1 and AL §5.1.3 are TauCeti#75960, AL §3.2.2 is TauCeti#75961, in a new form by Claude: limits of algebras come from the
   projection of the inserter, which creates them, so the files Endofunctor/Algebra/Limits.lean and Endofunctor/Coalgebra/Limits.lean are not
   needed. Do not prepare branches for them.
3. A hypothesis name that a branch of `induction … with` or `cases … with` does not use is an error in Tau Ceti's build: write `_`, as in
   `| succ j _ ih`. TauCeti#71090 failed on this. Look for it in every branch before you list it.
4. Before a file of MC §6.2.x is prepared for submission: docstrings do not begin with the number of a roadmap section, and a
   `with_unfolding_all` needs a proof without it, or a reason. No action now.

## 2026-12-30 (twenty-eighth note): cloven maps and joint inserters are submitted, nothing to do

WFS §3.1.2, §3.3.1 and §3.3.3 are TauCeti#75781, AL §2.1.5 is TauCeti#75787, both in a new form by Claude. Do not prepare branches for them.
Later work that uses your files Realization.lean, Cloven.lean, ClovenComposition.lean, ClovenRightComposition.lean or
JointAccessibleLimits.lean will have to use the names of these pull requests: `ClovenLeft`, `ClovenRight`, `sectionMap`, `retractionMap`,
`clovenLeftMaps`, `ClovenLeft.comp`, `JointInserter`. Change nothing now.

## 2026-12-30 (twenty-seventh note): one hypothesis in TauCeti#70405, when its next review comes

`pr/sub-ball-exterior-r5` (94ef67eda3) is pushed. No action now; do this with the next round of that pull request.
In `IsBicollar.sideBoundaryDiffeomorph` the hypothesis that the bicollar is a `C^k` local diffeomorphism may be superfluous. The charts of the
side near its boundary are charts of `N` composed with the inverse of the bicollar, and in these the forward map reads as the identity, as
`contMDiff_codRestrict_zero` already shows for the inverse without that hypothesis. For the same reason the example `(y³, t)` in your QUALITY.md
(C5) is not a counterexample: the boundary has the chart of `N`, not that of the ambient plane. The description says `declined` for it.

## 2026-12-30 (twenty-sixth note): repairs of TauCeti#70404, #70406 and #74748; equifiers are done by Claude

MC §6.2.4 and the repair pr/sub-ball-exterior-r5 are seen; the latter is pushed as soon as you accept it and it is in the bundle.

Order: MC §6.2.5 and §6.2.6 go on with one member each. Next to them, one member at a time: A, then B, then C. The geometry rows of the
twenty-fourth note come after C. All findings below were read; all are right and none is on correctness. Nothing here touches
TauCetiRoadmap#285, and nothing of it may be added in a repair. Changed modules and direct importers only.

### A. TauCeti#70404 (Morse functions on triads), new branch pr/sub-morse-triad-r5 on 2b17246dab, with upstream main merged in

Threads 5072255325, 5081376806, 5093091543.

1. Reuse. `triadInterpolation ρ χ` is `TauCeti.cutoffSplice χ (boundaryHeight ρ) (fun x ↦ 1 - boundaryHeight ρ x)`, on main in
   Geometry/Manifold/Morse/Cerf/Splice.lean. That file imports the theory of births and deaths, so move its section with `cutoffSplice`, the
   evaluation and germ lemmas and `ContMDiff.cutoffSplice` unchanged to a light file of its own in Geometry/Manifold/ContMDiff/, which Splice.lean
   imports publicly. Delete `triadInterpolation` with its four lemmas and state the rest for `cutoffSplice`.
2. Generality. Sigma-compact instead of compact in the section on the interior approximation (normality from `Manifold.metrizableSpace`); only
   the section on excellent functions needs compactness. Both docstrings follow. `one_sub_mul_add_mul_eq_zero_iff` becomes the statement for two
   nonnegative weights with positive sum in an ordered semiring, as written in the finding. `extend_zero_of_tsupport_subset_interior` becomes the
   multiplicative statement with `to_additive`.
3. Delete `eventuallyEq_of_tsupport_sub_subset_compl` and its line in the module docstring.
4. `@[simp]` on `isMorse_comp_subtypeVal_interior_iff`.

### B. TauCeti#70406 (boundary sum of ball exteriors), new branch pr/sub-ball-exterior-boundary-sum-r6 on 7db584f9f5, with upstream main merged in

Threads 5092982163, 5092982169.

1. `collarPiece_mem_collarChart_source_iff` (simp) and `mem_collarChart_target_iff`; the one-directional target lemma goes, the existential source
   lemma stays only if a proof still uses it.
2. `range_subset_interior` public, for any boundaryless source, as `IsLocalDiffeomorph.range_subset_interior` in a general file on the manifold
   boundary. First look whether Mathlib or main has it as a statement on `preimage_interior`.
3. Docstrings: "the image of `f`" instead of "collar image" in the three generic-atlas docstrings, and name `D`; the hypotheses of
   `contMDiff_subtypeVal_ballExteriorChartedSpaceOfHalfSpace` (a `C^k` local diffeomorphism, `k ≤ ∞`) there and in the module docstring;
   `coe_collarPiece`: the bicollar at the pair of the point of `N` and the normal coordinate.
4. #70405 and #70406 both touch BicollarSide.lean. Neither may contain anything of the other. Whichever is merged second gets the conflict; so
   keep the changes there as local as possible.

### C. TauCeti#74748 (diagrams over a well-order), new branch pr/sub-well-order-wfs-r3 on your 4bd98570ee (r2), with upstream main merged in

Thread 5093124863, one finding with fifteen places, blocked on reuse. r2 does not cover them: it was written before. Two of them decide the
shape of the files, so do these first and expect the files to become much shorter:

1. `FactorizationOn φ s` is Mathlib's `CategoryTheory.Factorisation (subsetMap φ s)`; `LiftOn` is the `CommSq.LiftStruct` of the restricted
   square (`Functor.map_commSq` for whiskering with the inclusion of `s`). Restriction is then one operation along any monotone inclusion, with
   the triangles by `congrArg (Functor.whiskerLeft _)`, not one version for each pair of intervals.
2. Gluing is written twice, for the whole order and for strict initial segments. State it once, for sections of `F.op ⋙ presheaf` along a
   monotone functor `F : K ⥤ J`, evaluated at the top of the stage `F.obj k`; take the identity and the inclusion of the segment.

Then the thirteen others as written in the finding (`sectionsPrecomp`, `Subtype.orderEmbedding`, `Set.orderIsoOfEq`,
`Equiv.subtypeSubtypeEquivSubtype`, `ObjectProperty.lift` of `Over.lift`, `Cocone.precompose`, `Functor.congr_hom`, `Arrow.functor_ext`,
`isoWhiskerLeft`, `IsPushout.isoPushout`, `eq_relativeLatchingMap`). If one of them does not type-check or makes a proof longer, say so in
SELF-REVIEW.md with the error, and what is used instead. The other ten criteria have not been judged yet: review for all of them.

### D. Equifiers: not for you

TauCeti#70400 is merged. AL §1.2.3 to §1.2.5 are being submitted in a new form by Claude: directly for fewer than `κ` pairs, with a monotone map into
a `κ`-directed poset (`IsCardinalFiltered.exists_cardinal_directed`) instead of the inductive construction of a chain of functors. Do not
prepare a branch for them. The same idea may shorten other chain constructions: a functor on a well-order into a poset is only a monotone map.
In TauCeti#70397 the two universal properties have `hom_ext` now, and simp rules for the legs followed by the image of `desc` or `lift`.

## 2026-12-30 (twenty-fifth note): repair of TauCeti#70405 (ball exterior), and new names from TauCeti#73735

### A. TauCeti#70405, new branch pr/sub-ball-exterior-r5 on 560981e9a5, with upstream main merged in

For the first free member; MC §6.2.4 to §6.2.6 go on. The review of 2026-12-29 22:33 UTC (threads 5091910690, 5091910700, 5091910709, 5091910722)
has four findings. All are right, none is on correctness. Read them on GitHub, then:

1. Reuse. Next to `doubleBallDiffeomorph` (Instances/OpenBall/Diffeomorph.lean) define the diffeomorphism of `E` onto `ballOpens E r` for `0 < r`,
   as `(unitBallDiffeomorph E).symm` followed by the restriction of `Diffeomorph.smulAdd` with factor `r`, and a lemma that its value is
   `univBall 0 r x`. Take surjectivity, the open embedding and the local diffeomorphism from it. Delete `univBallToOpenBall`, its four
   hand-proved lemmas and LocalDiffeomorph/Ball.lean. The norm and sphere lemmas then speak of the diffeomorphism and can no longer stay in
   Analysis/Normed/Module/Ball/Homeomorph.lean if that would import manifolds there: put them where the diffeomorphism is, or state them for
   `univBall 0 r` itself (no inner product needed) in Homeomorph.lean. The second is better if the proofs allow it. Delete the private lemma
   `norm_univBallToOpenBall_common`, which only joins named facts by `∧`. Look also whether `doubleBallDiffeomorph` is now a special case up to a
   scaling of the source; if its proofs become shorter that way, derive it.
2. Public interface. `mem_imageUnitSphere_iff`, `mem_imageClosedUnitBall_iff`, `mem_boundedBallExterior_iff` next to `mem_imageOpenUnitBall_iff`.
   `unitBallParameter_def`, by `(rfl)`, and `unitBallParameter_sq_mul` public.
3. Generality. In BicollarSide.lean the diffeomorphism from the boundary of a side of a bicollar to `N`, for any `IsBicollar` that is a local
   diffeomorphism, with its two computation rules. `ballExteriorBoundaryDiffeomorph` is derived from it, the two sphere-specific private lemmas go.
   Give the bounded exterior its boundary diffeomorphism too, if it is now a few lines. `imageClosedUnitBall_eq_range` and
   `isCompact_imageClosedUnitBall` hold in every dimension `n`.
   Check against TauCetiRoadmap#285: only this statement on the boundary of a side, no collar neighbourhood theorem, nothing on gluing.
4. Documentation. `apply_ballExteriorBoundaryDiffeomorph`: the radial embedding undoes the forward map, not the other way round.
   `boundedBallExteriorChartedSpace`: say what the object is (half-space charts on the complement of the embedded open ball, collar charts at the
   sphere, charts of `M` elsewhere). Module docstring of BoundedBallExterior.lean: what it is for, how it differs from `ballExterior`, main results.

Then points 28 to 31 on the whole branch, not only on these places. Q1 to Q5 again, with counterexamples for the new hypotheses.
Changed modules and direct importers only, no full build.

### B. Changed names in TauCeti#73735 (canonical model structure on Cat); use them in the second half of MC §4.3.2

- `Functor.MappingPath` and `MappingPathObject` are gone. The mapping path category is `CategoricalPullback F (𝟭 D)`; the inclusion is
  `Functor.mappingPathInclusion`, the projection `CategoricalPullback.π₂ F (𝟭 D)`.
- `Functor.comp_strictInverse_map_heq` is replaced by the equation `Functor.strictInverse_map_map`.
- Every piece of that file existed already: `CategoricalPullback.isEquivalence_π₁`, `isIsofibration_π₂`, `Functor.liftOfFaithful`,
  `IsHomLift.map_of_comp_eq`, `Types.hasLiftingProperty_of_mono_of_epi`. Search main for the statement of each step (point 30), not for the name of the construction.

## 2026-12-29 (twenty-fourth note): after MC §6.2.6, the free rows of GeometricTopology §3.1 and §3.2; TauCeti#70401 and #74545 changed

### A. Order

1. Finish MC §6.2.3, §6.2.4, §6.2.5, §6.2.6 first. MC §6.2.6 needs only finished rows (§2.4.1, §6.1.2), so a free member can start it next to §6.2.3.
2. Then the rows of B, in the order given. They are in our claim TauCetiRoadmap#8011 since today; pull requests for them say
   `Refs TauCetiProject/TauCetiRoadmap#8011`. If a row of model categories becomes startable again, it goes first.
3. Not claimed, so not to be started: GT3.2.14 (smoothing a family up to homotopy; TauCeti#74006 is close to it) and the rows of §3.3.
   Everything under TauCetiRoadmap#285 stays off limits.

### B. Three bundles, each one future pull request on newest upstream main, none depends on our open pull requests

Read upstream main again before stating anything: files in Geometry/Diffeomorphism/ have changed since the queue was written.

1. GT3.1.06 to 3.1.11 together: the forgetful map from `Diff(M)` with the weak Whitney topology to `C(M, M)` with the compact-open topology.
   Continuity and injectivity are near `ContMDiffMap.continuous_toContinuousMap` and `Diffeomorph.toContMDiffMap_injective`, which exist: no
   one-line wrappers as separate results. State them for `M ≃ₘ^n⟮I, J⟯ N` if the proof allows it. Main result: for nonempty compact `M` the map
   is a topological embedding exactly in dimension zero (state the two directions separately, with the weakest hypotheses of each).
   Counterexample in positive dimension: in a chart, with a cutoff `b` equal to 1 near the centre and a small constant `c > 0`, take
   `x ↦ x + c ε b(x) sin(x₁/ε) e₁`. For `c` small it is a diffeomorphism for all `ε ≤ 1`, it tends uniformly to the identity as `ε → 0`,
   and its first derivative at the centre stays `1 + c` in the direction `e₁`. So the topology differs already for `n = 1`.
2. GT3.2.03 to 3.2.06 together: `Diffeomorph.ofSmoothFamily` as a bijection onto the continuous families with smooth adjoint; a continuous
   family that is not one, `F(t, z) = e^{i|t|} z` on the circle; the comparison of the two topologies on smooth families, and its strictness by
   `F_k(θ, z) = exp(i sin(kθ)/k) z`, which tends to the identity in `C(S¹, Diff(S¹))` while its derivative in `θ` at `θ = 0` is `i z` for all `k`.
3. GT3.1.28, 3.1.38, 3.2.13: the signed count that depends on the point (`S¹ ⊔ S¹`), `Diff⁺(M)` as the union of the components of degree one, and
   `O(n+1) ∩ Diff⁺(Sⁿ) = SO(n+1)` for `n ≥ 1`. If 3.1.38 is only the statement that a clopen subgroup is a union of components, look for the general
   lemma first, and say so in QUALITY.md instead of adding a wrapper.

For each bundle: file, names, generality and public interface first, by REVIEW-RULES.md, points 28 to 31.

### C. Changed names and statements in open pull requests (use them in later branches)

- TauCeti#74545: `isIso_app_of_isLeftDerivedFunctor_of_isCofibrant` and its dual take one model structure and any class `W` such that `L` is a
  localization for `W` and for the weak equivalences; no second model structure and no equality of classes.
- TauCeti#70401: no statement changed.

MC §6.2.2 (42bc9abaeb) is read and agrees with the roadmap.

## 2026-12-29 (twenty-third note): work by Tau Ceti's own review criteria from the start; first case TauCeti#74748

Why: a round of review now costs about 15 hours, of which 13 are the wait for a build. Our pull requests need 4 to 6 rounds. Nearly every finding is
right, and the same criteria come back because we repaired only the places that were named. The aim is one or two rounds.

### A. From now on, for every target, submission and repair

REVIEW-RULES.md has a new section, points 28 to 31. In short:
1. Read the reviewers' criteria themselves: https://github.com/TauCetiProject/TauCetiReview/tree/main/rubrics (twelve short files, and
   `references/naming-conventions.md`). Put them into the task of every member. If you cannot fetch them, say so in HELP.md.
2. Before proving: fix the file, namespace, names, generality, the dual, and what is public, by these criteria, and write it down. Changing a
   statement afterwards costs a new proof and a new round.
3. Before a branch is listed: `tools/review.py <commit>` (on this branch, reads git only, about 20 seconds; set TC_REPO, TC_MAIN, ML_REPO to
   your `.lake/packages/mathlib` and ML_REV to HEAD). It gives leads, not verdicts. Then one pass through all changed files for each criterion.
   For each thing found, look for all others of its kind. Repair and start again until a full pass finds nothing.
4. Reuse: you have the full sources of Mathlib and Tau Ceti. Search the text for the statement of each new declaration, and for the goal and
   each `have` of every proof longer than about five lines. The searches go into Q1 and Q2.
5. SELF-REVIEW.md next to QUALITY.md: per criterion what was looked at, found, changed, and what stays and why.
This does not mean more building: changed modules and direct importers only, as before.

### B. First case: TauCeti#74748 (diagrams over a well-order), new branch `pr/sub-well-order-wfs-r2`

From the PR head 861782d94f (public branch `pr/sub-well-order-wfs`). It has no review yet and its build is about 13 hours away, so a better version
now costs nothing. Start it next to the running member of MC §6.1.2, one member. What my own review found, as a start; do the full procedure of A:
1. Proofs: about 40 steps close by `rfl`, `Subtype.ext rfl` or `show … from` across a definition without a comment (list from the script).
   Component lemmas (`restrictIic_l_app` and similar) by `rfl` are fine; the others get a lemma or a comment that names what is unfolded.
   `hself : f = f := rfl` in Factorization/Basic.lean goes.
2. Public interface: 13 public declarations are used only in their own file: `compatible_i`, `compatible_p`, `iicTopLatchingDiagramIso`,
   `ofCoconeFixedIso`, `newLift`, `compatible_newLift`, `iicToIio`, `iicIioSuccEquiv`, `reindexSucc`, `compareObj`, `glueZ`, `glueI`, `glueP`.
   Private, unless the script overlooked a use. Then see which of the 30 `@[expose]` are still needed.
3. Repetition: the same block stands four times in Recursion.lean (lines 267, 285, 316 and once more), and in Assembly.lean at 61, 117, 147,
   in Interval.lean at 103 and 158: one lemma or shared variables each. The step `hZ` of `restrictIic_extend` has 27 lines: a lemma.
4. Can `LiftOn` and `FactorizationOn` share their recursion? Both glue compatible data on initial segments. If one general statement gives both,
   the pull request loses several hundred lines. If not, say in SELF-REVIEW.md why.
5. `WFS.lean` becomes `WeakFactorizationSystem.lean`, as elsewhere in both libraries.
Q1 to Q5 anew, as text for the pull request. Limit it to about eight hours; if 4 turns out to be long, deliver 1, 2, 3 and 5.

## 2026-12-29 (twenty-second note): your three branches are pushed; nothing to repair

Order unchanged: MC §6.1.2, then MC §6.1.4 and MC §6.2.1 to §6.2.6 as their prerequisites allow. All are in our claim.

1. TauCeti#70404 is at your head 2b17246dab, TauCeti#70406 at 7db584f9f5 (your 01d660fae5 and one commit after it). Start later repairs from
   these heads.
2. Your `pr/sub-well-order-wfs-r1` is submitted as TauCeti#74748, head 861782d94f. After d75b6d82e7 only docstrings changed: the ones of the two
   theorems say what they prove, and the references are named. The second half of MC §3.2.6 imports `Reedy/WellOrder/WFS.lean`; it waits for
   this pull request and for TauCeti#70398.
3. BoundarySum.lean in 01d660fae5 had lost all its blank lines, 57 of them. Check for this before listing a branch (point 24 of
   REVIEW-RULES.md): one blank line between declarations and around the headings of a module docstring.
4. In docstrings, results of Tau Ceti's main are not called "upstream" (point 23).
5. Before MC §5.1.2 is submitted: `exists_accessible_rightInduced_type_zero` and `exists_accessible_leftInduced_type_zero` in
   AccessibleInduced.lean only check the theorems on an example. They come out of the branch (point 24). Not urgent.

## 2026-12-29 (twenty-first note): repairs of TauCeti#70404 (Morse triads) and TauCeti#70406 (boundary of the ball exterior); new names

Your repairs of #73735 and #70405 are pushed. Order: the running member (`pr/sub-well-order-wfs-r1`) goes on. Start A and B now as well, one
after the other, next to it; both are short. MC §6.1.2 comes after them. All findings are checked and right, none is about correctness.
Build the changed modules and their direct importers only.

### A. TauCeti#70404: new branch `pr/sub-morse-triad-r4`

From the PR head 54797140b5 (public branch `pr/sub-morse-triad`), with the newest upstream main merged in.

1. Triad/Existence.lean, interior approximation: main has the global theorem `ContMDiffMap.exists_isMorse_mem_ball_sub_compl`
   (Morse/Generic/Strong.lean). Apply it to `F₀` on `I.interior M` with `C = Subtype.val ⁻¹' closure U`, `ε x = min (f₀ x) (1 - f₀ x)` and any
   strong control. `ε` is positive by `hf.mem_Ioo_of_mem_interior hV`, and `|g x - f₀ x| < ε x` gives `g x ∈ Ioo 0 1`. It needs
   `SigmaCompactSpace (I.interior M)`: derive it from the compactness of `M`, as an instance inside the proof. The argument `hfKC`
   gives `IsMorseOn F₀ C`. Delete `K`, `hcover`, `hgK`, `hgval`, `hgc` and the lemmas `mem_Ioo_of_approximation`, `isMorse_of_approximation`.
   In `exists_extended_of_approximation`, `tsupport δ ⊆ Uᶜ` follows from `closure_minimal`, since `Uᶜ` is closed and `δ` vanishes on `U`.
2. `ContMDiff.triadInterpolation`: prove it by `ContMDiff.lineMap` (`(ContMDiff.boundaryHeight hρ).lineMap (contMDiff_const.sub …) hχ`). This
   uses the import of ContMDiff/LineMap.lean, which is unused now.
3. Algebra/Order/Ring/Basic.lean: prove one criterion with an independent second endpoint,
   `0 ≤ a → a ≤ 1 → 0 ≤ r → 0 < s → ((1 - a) * r + a * s = 0 ↔ a = 0 ∧ r = 0)`. The zero case has `s = 1 - r`; the one case is the
   criterion for `1 - a` with the same `s`. Keep the two special forms only if Existence.lean becomes shorter with them, and then private there.
4. Triad/Basic.lean: `IsTriadFunction.mem_Ioo_iff : f x ∈ Ioo 0 1 ↔ x ∉ V₀ ∪ V₁`, without hypotheses on the ends; `mem_Ioo_of_mem_interior`
   follows from it.
5. Boundary/Interior.lean, `ContMDiff.extend_zero_of_tsupport_subset_interior` and the module docstring there: say that `g` is `C^n` on the
   interior and that the extension is `C^n`, not "smooth".
6. Docstring of `mem_first_end_of_chi_eq_and_rho_eq_zero`: `ρ` is a boundary defining function and the boundary is `V₀ ∪ V₁`; if `χ = b` on `V₁`
   and `a ≠ b`, a point with `χ = a` and `ρ = 0` lies in `V₀`. Nothing is assumed on `V₀`.

### B. TauCeti#70406: new branch `pr/sub-ball-exterior-boundary-sum-r5`

From the PR head a8ae86568f (public branch `pr/sub-ball-exterior-boundary-sum`), with the newest upstream main merged in. No content of #70405.

1. BoundarySum.lean: delete `disjoint_boundary_range_smul_sphere` and `notMem_boundary_of_mem_range`; use Mathlib's
   `ModelWithCorners.disjoint_interior_boundary`. Delete `preimage_bicollar`; use `TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr`.
2. Define `boundarySumHomeomorph` as `((hia.sumElim hir hinj).isEmbedding.toHomeomorphOfSurjective hsurj).symm`, with `hinj` from
   `Sum.elim_injective` and `hsurj` from `boundary_ballExteriorChartedSpaceOfHalfSpace`; the forward values follow from
   `Homeomorph.symm_apply_eq`. Then `boundarySplit`, `boundaryEquiv` and the lemmas `boundarySplit_…` go.
3. BicollarSide.lean: `IsBicollar.contMDiffAt_collarChart_symm_coe` is private again; keep its general target model.
4. Names. `offCollarChart` avoids the hypersurface `range f`, not the collar: `offRangeChart`, with `mem_offRangeChart_source_iff` and so on. The
   atlas `offCollarChartedSpace` contains the collar charts too: `sideChartedSpaceOfCharts`. Rename all derived lemmas, the private ones too,
   and write "off the image of `f`" in the docstrings. `boundaryBallExteriorDiffeomorphSum_apply_of_mem_range` becomes `…_apply_of_eq`.
5. Module docstring of BoundarySum.lean: the atlas exists for every open embedding `φ` and `r > 0`, with boundary the union of the sphere and
   `∂X`; the union is disjoint if `range φ ⊆ interior X`, which holds when `φ` is a `C^k` local diffeomorphism, `k ≠ 0`. List the main
   definitions and results, `boundaryBallExteriorDiffeomorphSum` first. Purpose: removing balls from manifolds with boundary, for connected
   sums. Instead of the list of lemmas used: a pointer to the case without boundary.
6. Docstring of `boundaryBallExteriorDiffeomorphSum`: for a `C^k` manifold with boundary `X` and an open embedding `φ` that is a `C^k` local
   diffeomorphism (`k ≠ 0`, `k ≤ ∞`), the `C^k` diffeomorphism from the boundary of `ballExterior φ r` to `∂X ⊕ sphere 0 1`; its inverse is
   the inclusion on `∂X` and `u ↦ φ (r • u)` on the sphere.

For A and B: Q1 to Q5 again for the changed declarations, as text for the pull request.

### C. New names, not merged yet

- #73735 (head 8faa93a7b0): your public `Functor.inverse` is `Functor.strictInverse`, since Mathlib's `Functor.inv` is another functor. Likewise
  `strictInverseObj`, `strictInverseObjIso`, `strictInverseObj_obj`, `strictInverseObjIso_obj`, `map_strictInverse_map`, `comp_strictInverse_map_heq`,
  `comp_strictInverse`.
- #73321 (head 30658fe763): `isQuillen_iff_cofibrations_le_and_fibration_map_of_isFibrant` and
  `isQuillen_iff_cofibration_map_of_isCofibrant_and_fibrations_le`; the detection of weak equivalences by lifting is in
  `ModelCategory/LiftingProperty.lean`.
- #70405 (head 560981e9a5): as in your branch.

## 2026-12-29 (twentieth note): repair of TauCeti#70405 (exterior of a bounded ball), review round 4

Order: first the two running members, then this one (it is short), then `pr/sub-well-order-wfs-r1` (nineteenth note).

New branch `pr/sub-ball-exterior-r4` from the PR head 4b6caa48e3 (public branch `pr/sub-ball-exterior`), with the newest upstream main
merged in. Four rubrics, all findings checked and right, none about correctness:

1. `openBall c r` in Ball/Opens.lean duplicates `ballOpens E r` of main, and every use has centre 0. Delete `openBall` with its lemmas and
   state everything with `ballOpens 𝔼 R` (`univBallToOpenBall`, the sources of the embeddings, LocalDiffeomorph/Ball.lean). Do not
   replace `ballOpens`: many files on main use it. `univBallToOpenBall` then has no argument for the centre.
2. `isOpenEmbedding_bounded`: replace it by a general `SmoothEmbedding.isOpenEmbedding` for a `C^n` embedding between manifolds modelled on
   spaces of the same finite dimension, `1 ≤ n`, next to `SmoothEmbedding.isLocalDiffeomorph`, with the same hypotheses as that one.
3. `time_nonneg_iff_one_le_norm_univBallToOpenBall` and `norm_univBallToOpenBall_exp_unitBallParameter_smul`: replace both by one private or
   public lemma that says `‖univBallToOpenBall _ ((unitBallParameter R * exp t) • u)‖ < 1 ↔ t < 0` for `u` in the unit sphere; it follows
   from `norm_univBallToOpenBall_lt_one_iff` and `norm_smul`. Put it in BoundedBallExterior.lean, its only user.
4. `isOpen_ballExterior_sdiff_range` in BallExterior.lean is private on main and used only there: `private` again.
5. `boundedBallExterior_ofOpens_openBall`: for every dimension `n` and every smoothness `k`; only the lemma on nonemptiness needs `m + 1`.
6. No file here uses a logarithm: remove `Mathlib.Analysis.SpecialFunctions.Log.Basic` from BoundedBallExterior.lean and Homeomorph.lean. If
   Homeomorph.lean still needs `Real.exp` after 3, import `Mathlib.Analysis.Complex.Exponential`.
7. Docstring of `unitBallParameter`: it is zero when `|R| ≤ 1`, not when `R ≤ 1` (`R = -2` gives `(√3)⁻¹`).
8. The module docstring of Homeomorph.lean mentions the radial parametrization with values in the open ball, the parameter `(√(R² - 1))⁻¹`,
   whose sphere goes to the unit sphere, and lists the main new declarations.

Update Q2, Q3 and Q5 for the changed declarations, as text for the pull request. Build the changed modules and their direct importers only.

## 2026-12-29 (nineteenth note): clean-up of `pr/sub-well-order-wfs` before it is submitted; names changed in TauCeti#70398; new TauCeti#74446

Order: the two running members (MC §5.3.1 and the repair of TauCeti#73735) first; A next, before MC §6.1.2.

### A. `pr/sub-well-order-wfs` (f4fd4c2fcc): new branch `pr/sub-well-order-wfs-r1`

The two theorems are the ones asked for, for every well-order, the empty one included, and without a model structure. The branch is not
submitted yet, because the reviewers would send it back for the following points (numbers of REVIEW-RULES.md):

1. Place and names (20, 21). Nothing in it is about model categories. Folder `AlgebraicTopology/Reedy/WellOrder/` (it imports
   `Reedy/Pair.lean`), namespace `CategoryTheory.MorphismProperty` for the two theorems, no `HomotopicalAlgebra.Projective`.
2. Public interface (8, 21). Seven files are `@[expose] public section`, with about 155 public declarations for two theorems. Public
   with a docstring: the two theorems and the equivalence between `Set.Iio j` and `(latchingIndex ⊤ j).FullSubcategory` with its lemmas.
   Everything else is scaffolding: private where one file uses it. What several files need stays in one namespace `WellOrder`, and the
   module docstring says that it is auxiliary. No `@[expose]` on a whole file: expose a single definition where a later statement does not
   type-check without it, and say why.
3. Length (1, 15). 2476 lines. Look what can go: `latchingDiagramIioIso` with components `𝟙`, the second equivalence
   `iicTopLatchingEquivalence`, and lemmas only used once. If factorizations and lifts on initial segments can share one gluing lemma for
   compatible families of diagrams or maps on the `Set.Iic j`, prove that lemma once and derive both. Mathlib's `colimit.pre` for an
   equivalence of index categories may replace `latchingDiagramIioIso`.
4. Repeated arguments. The three instances `HasColimit (latchingDiagram ⊤ j ⋙ _)`, and the one for `HasColimitsOfShape`, stand in more
   than twenty statements: make them `variable`s of a section. In FactorizationAssembly.lean 25 lemmas begin with the same `omit`:
   put them in a section before the variables that they omit (4).
5. Silent unfolding (16). 52 `change` steps, 49 of them without a comment. Replace them by a lemma for the component, or say in a
   comment which definition is unfolded. The proof of `newCocone` ends with `<;> rfl`: name the equality.
6. File names (21): `Factorization.lean`, `FactorizationRecursion.lean`, `FactorizationAssembly.lean` become
   `Factorization/Basic.lean`, `Factorization/Recursion.lean`, `Factorization/Assembly.lean`.
7. `hasFactorization_reedyLeft` and `isWeakFactorizationSystem_reedyLeft`: `let _ : P := …` for a proposition becomes `have`.
   `L.ContainsIdentities` in the first one serves only the empty order: drop it, since for empty `J` membership in `reedyLeft` is vacuous.
8. Q3 (25, 26) for every remaining declaration, as text for the pull request.

Build only the changed modules, lint and axiom check on the exact head, on the newest upstream main. Then put the branch in the bundle.
If 3 turns out to be long, do 1, 2 and 4-8 first and list the branch.

### B. Names changed in TauCeti#70398 (head 2e1ff6edaa), not merged yet

Weak equivalences, fibrations and projective cofibrations are now defined on `J ⥤ C` for any index category `J`, in the new file
`ModelCategory/Projective/Basic.lean`. The versions for spans are gone:
- `weakEquivalences_span_def`, `fibrations_span_def`, `cofibrations_span_def` are `weakEquivalences_functor_def`, `fibrations_functor_def`,
  `cofibrations_functor_def`;
- `weakEquivalence_span_iff`, `fibration_span_iff` are `weakEquivalence_functor_iff`, `fibration_functor_iff`;
- `trivialFibrations_span_eq` is `trivialFibrations_functor_eq`; `isFibrant_span_iff` is `isFibrant_functor_iff`.
The second half of MC §3.2.6 (the model structure on diagrams over a well-order) uses these instances and does not define its own.

### C. MC §1.3.1 is submitted as TauCeti#74446

It replaces your TwoVariable.lean. General lemmas in `Localization/DerivabilityStructure/Derives.lean`: `Derives.prod_uncurry`,
`Derives.hasLeftDerivedFunctor₂`, `Derives.isLeftDerivedFunctor₂_iff_isIso`. In `ModelCategory/DerivedFunctor.lean`:
`Functor.cofibrantObject_prod_localizerMorphism_derives` and `_derives_comp`, both also for `fibrantObject`,
`Functor.hasLeftDerivedFunctor₂_of_isCofibrant`, `Derives.isLeftDerivedFunctor₂_iff_isIso_of_isCofibrant`. Hypotheses are instance arguments
(`[IsCofibrant X]`), as in `BrownLemma.lean`.

## 2026-12-28 (eighteenth note): stop the full build; repair of TauCeti#73735 (model structure on Cat); six pull requests changed

Order: first the gates of `pr/sub-well-order-wfs` and MC §5.1.2, both with builds of the changed modules only (seventeenth note): a completed
build of all of TauCeti is not a condition for acceptance. Then MC §5.2.1 as prepared. The coordinator does A beside it.

### A. TauCeti#73735, first review (one panel, seven rubrics): new branch `pr/sub-cat-model-r1`

Start from the PR head 3bade6f933 (public branch `pr/sub-cat-model`) and merge the newest upstream main. That head reorganizes your b838936d09;
the names are those of the PR. No finding concerns correctness. Claude read them and found nothing wrong in them, but tried none of the
suggested proofs: if one does not work, use another and say so in the report.

1. **Universes.** `equivalences`, `injectiveOnObjects`, `isofibrations`, their membership lemmas, the two-out-of-three and retract instances,
   `cylinderFactorization` and both lifting theorems with their helpers: for `Cat.{v, u}`. The mapping path factorization and the model
   structure stay in `Cat.{v, v}`.
2. **`ModelCategory/Cat.lean`, lifting proofs.**
   - `liftObj`, `inverseObj` through `Function.extend i.toFunctor.obj`, with `Function.Injective.extend_apply` for the inclusion equations.
   - `rezkLiftFunctor` is `(inverse i ⋙ U.toFunctor).copyObj …` with the isomorphisms `rezkIso`; likewise `MappingPath.projection` in
     `Functor/MappingCylinder.lean`, as a `copyObj` of `inducedFunctor MappingPathObject.source ⋙ F`.
   - The formula for `i.map ((inverse i).map f)` once, from `Functor.map_preimage`; use it in `inverse_map_inclusion` and in
     `rezkLiftFunctor_comp`. `inverseCounit` goes if it is then unused.
   - From `inverseObj` to `inverseObjIso_inclusion`, and in `rezkBaseIso`, `rezkLift`, `rezkObj`, `rezkIso`, `rezkObj_inclusion`,
     `rezkIso_hom`, `rezkObj_over`: only `[i.toFunctor.EssSurj]`; the equivalence from the functor `inverse` on.
3. **General results out of `Cat.lean`, public.**
   - `heq_of_map_heq_of_faithful` to `CategoryTheory/EqToHom.lean`, next to `Functor.map_heq`, as a lemma on a functor, independent universes.
   - The normalized quasi-inverse (`inverseObj` to `inverse_comp_inclusion`) to a new file in `CategoryTheory/Equivalence/`: an equivalence
     injective on objects has a strict retraction. For a plain functor `F`, not for a morphism of `Cat`.
   - `chooseIsoLiftObj`, `chooseIsoLift`, `chooseIsoLift_hom` to `FiberedCategory/Isofibration.lean`, next to `exists_iso_lift_dom`.
   - `Functor.IsIsofibration.of_isDiscrete (p : C ⥤ D) [IsDiscrete D] : p.IsIsofibration`, same file; `isFibrant` uses it and
     `isIsofibration_toPoint` goes.
   - An initial object of `Cat` is an empty category, for any initial object: `CategoryTheory/Category/Cat/Initial.lean`, proved with a functor
     to an empty category and `Function.isEmpty`. `isCofibrant` uses it with `Function.injective_of_subsingleton`.
4. **Factorizations.** Public equations for `cylinderFactorization` and `pathFactorization` that identify `Z`, `i` and `p`, without exposing the
   bodies. If the equations for `i` and `p` do not type-check without the one for `Z`, see point 8 of REVIEW-RULES.md.
5. **`Category/Cat/Retract.lean`.** `faithful_toFunctor` from `Functor.Faithful.of_comp_eq`. The transport of a lift through the retract, proved
   in `full_toFunctor` and again in `isIsofibration_toFunctor`, becomes one private lemma: a lift of `h.i.right.toFunctor.map k` through `g`
   gives a lift of `k` through `f`. For the isofibration try `exists_iso_lift_dom` with `Functor.congr_obj hiw a` and the lemmas on `IsHomLift`
   of composites. The remaining `change` gets a lemma or a comment.
6. **`MorphismProperty/Concrete.lean`.** Both instances from `h.map (forget C)`, `mono_iff_injective`, `epi_iff_surjective` and
   `MorphismProperty.of_retract` for monomorphisms and epimorphisms of types.
7. **`Isofibration.lean`.** `obj_surjective` from `isClosedUnderIsomorphisms_ofObj` and `ObjectProperty.prop_of_iso`.
8. **Texts.** `inverse_comp_inclusion` is a strict retraction of `i`, not a section. The module docstring of `Cat.lean`: only the model
   structure, its three classes and the (co)fibrancy instances are scoped; the instances on the morphism properties are global.
9. **Q3.** For each of the five lemmas on retracts and the two instances on concrete categories, one counterexample without the property of `g`
   and one without the retract, with the functors written out. Redo Q3 for everything that moved or became more general.

Bundle the branch as usual and name it in the chat.

### B. Changed in the other pull requests (names and paths on main do not change before they are merged)

- #71090 (09299737d1): `Presentable/AccessibleColimits.lean` is `Presentable/Accessible/Colimits.lean`, and main's `AccessibleLimits.lean` moves to
  `Presentable/Accessible/Limits.lean`. `llpRlpFactorizationData` is in `SmallObject/Basic.lean`, `FunctorObjIndex.map` and
  `ρFunctorObj_naturality` in `SmallObject/Construction.lean`, `Arrow.isCardinalAccessible_leftFunc` in `Presentable/Comma.lean`.
  `Arrow.isCardinalAccessible_rightFunc` and `exists_isCardinalAccessible_llpRlpFactorizationData_Z` are gone.
  `isAccessible_llpRlpFactorizationData_Z` assumes `HasSmallObjectArgument` and presentable sources and targets;
  `isAccessible_isomorphismsTopFactorizationData_Z` takes a cardinal `κ`.
- #71247 (46f5a49bed): new `isCardinalPresentable_of_isColimit_of_hasCardinalLT` in `Presentable/Limits.lean`.
- #69363 (6b6d1b4aa9): new `IsPushout.of_sigma_map_of_isIso` in `Limits/Shapes/Pullback/Pi.lean`.
- #70403 (8546cf87aa): `Adjunction.llp_rlp_inverseImage_llp` and `Adjunction.rlp_llp_inverseImage_rlp` are in `LiftingProperty.lean`.
- #68591 (d5b2b0619d): `ModelCategory/Opposite.lean` is taken out. It comes back with the first branch that uses it.
- REVIEW-RULES.md, points 1, 4, 9, 16, 19, 21, 23 are extended.

## 2026-12-28 (seventeenth note): do not build the whole library

Nothing in the queue changes, and a build that is already running may finish. From now on, for a submission branch as for a target: build only
the modules you changed or added (`lake build` with their names, through `tauceti.py`), with warnings as errors, then lint against the exact
base and the axiom check. The full build of all of TauCeti for `pr/sub-well-order-wfs` (more than 37,000 jobs) kept MC §5.1.2 waiting and
filled the disk; Tau Ceti's own CI does it anyway. Say so in the text of every task you give to a member. If a module of main imports
something you changed, build that module too, not everything.

## 2026-12-28 (sixteenth note): #70404 pushed; names and one path changed in two pull requests

Nothing in the queue changes: WFS §4.2.3 and the repair of `pr/sub-well-order-wfs` go on.

- `pr/sub-morse-triad-r3` (4c2bfdc499) is pushed to TauCeti#70404 as 54797140b5: thank you, every point was done. One correction: the import
  `TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition` in `Boundary/Interior.lean` was left over from the old proof and is removed.
  Before you list a branch, look at each import that the diff adds.
- TauCeti#73321: `ModelCategory/Quillen.lean` moves to `ModelCategory/Quillen/Basic.lean`, unchanged, and the new file is
  `ModelCategory/Quillen/Fibrant.lean`. Tau Ceti wants `Foo.lean` and `FooBar.lean` on one subject in one folder. Until it is merged, main has the
  old path: branches for submission import what main has; after the merge, change the import.
- TauCeti#70406 (a8ae86568f): `boundaryProj_collarDiffeomorph` is `euclideanHalfSpaceBoundaryProj_collarDiffeomorph`; `mem_offCollarChart_target` is
  `mem_target_and_coe_symm_eq_of_mem_offCollarChart_target`; `mem_collarChart_target` is
  `collarDiffeomorph_symm_fst_mem_chartAt_target_of_mem_collarChart_target`; `Topology.IsOpenEmbedding.nonempty_boundary` is
  `nonempty_boundary_ballExteriorChartedSpaceOfHalfSpace` in the same namespace; `Topology.IsOpenEmbedding.disjoint_boundary_range` is
  `TauCeti.disjoint_boundary_range_smul_sphere`. `contMDiffAt_collarChart_symm_pair`, `contMDiffAt_collarDiffeomorph_chartAt` and
  `collarChart_symm_mem_collarChart_source` are private again.
- REVIEW-RULES.md, points 17, 19, 21, 22, 23 are extended.

## 2026-12-28 (fifteenth note): MC §6.1.4 and §6.2.1-6.2.6 are claimed

This replaces the sentence in the thirteenth note that they are not. After MC §6.1.2 go on with MC §6.1.4, then §6.2.1 to §6.2.6, in the
order of their dependencies, without a new go-ahead. Nothing else in the queue changes.

## 2026-12-28 (fourteenth note): repair of TauCeti#70404 (Morse functions on triads); names changed in three pull requests

Order: WFS §4.2.2 and `pr/sub-well-order-wfs` go on as they are. Beside them the coordinator does A in the chat. The queue after that is
unchanged. `pr/sub-ball-exterior-r3` is pushed to TauCeti#70405 as 4b6caa48e3: thank you, every point was done. One correction for next
time: four docstrings of main had been reworded ("exactly when" to "when, and conversely"); docstrings of main stay as they are.

### A. TauCeti#70404, review round 3 (two panels): new branch `pr/sub-morse-triad-r3`

Start from the PR head d81df7aac1 (public branch `pr/sub-morse-triad`) and merge the newest upstream main. All findings were read by
Claude; all are right, none concerns correctness. Nothing about collars or gluing is needed.

1. `Boundary/Interior.lean`, section `Derivative`: the fact proved inside `isMorse_comp_subtypeVal_interior_iff` (`have hfs`) becomes public
   and general, for any `𝕜`, any target manifold `N`, any `n`, without `IsManifold`:
   - `ModelWithCorners.contMDiffAt_comp_subtypeVal_interior_iff {f : M → N} {x : I.interior M} :
     ContMDiffAt 𝓘(𝕜, E) J n (f ∘ Subtype.val) x ↔ ContMDiffAt I J n f x`
   - `ModelWithCorners.contMDiff_comp_subtypeVal_interior_iff :
     ContMDiff 𝓘(𝕜, E) J n (f ∘ Subtype.val) ↔ ContMDiffOn I J n f (I.interior M)`
   The first uses the coordinate expression at `x` (`comp_subtypeVal_comp_extChartAt_symm_eventuallyEq`, `extChartAt_interior_apply`,
   `contMDiffAt_iff_source`, `contMDiffAt_iff_contDiffAt_comp_extChartAt_symm` of `MFDeriv/Chart/Preferred.lean`) instead of a chain
   of `contMDiffAt_iff`. If a finiteness or openness assumption on the interior is really needed, keep it and say where it is used.
2. `ContMDiff.extend_zero_of_tsupport_subset_interior`: conclude with 1 and drop `[IsManifold I n M]`.
   `isMorse_comp_subtypeVal_interior_iff` uses the second lemma of 1; the import `LocalDiffeomorph.Composition` in
   `Morse/Interior.lean` goes.
3. `criticalPoints_const_sub` moves to `Morse/CriticalPoints.lean`, next to `criticalPoints_neg` (three of the four rubrics name this file),
   with `@[simp]` and the docstring "The functions `c - f` and `f` have the same critical points."
4. `Morse/Triad/Existence.lean`: `boundaryHeight`, `triadInterpolation` and all lemmas about them become `private`, also
   `ContMDiff.boundaryHeight`, `ContMDiff.triadInterpolation`, `notMem_criticalPoints_boundaryHeight` and
   `isTriadFunction_triadInterpolation`. Public stay `IsClosed.exists_isTriadFunction`,
   `IsTriadFunction.exists_isTriadFunction_isMorseOn_interior`, `IsClosed.exists_isTriadFunction_isExcellent`.
   - Delete `boundaryHeight_eq_zero` and, if unused, `boundaryHeight_pos`.
   - `triadInterpolation_apply_eq_zero_iff`, `..._eq_one_iff` become `triadInterpolation_eq_zero_iff_mem`, `triadInterpolation_eq_one_iff_mem`.
   - No unfolding by `rfl`: `heq` is `funext fun y ↦ boundaryHeight_apply ρ y`; the two smoothness lemmas first rewrite the function with
     its equation lemma.
   - Docstrings: "where `ρ` is nonnegative and `χ` lies in `[0, 1]`" instead of "bounded"; `boundaryHeight` is `1 - exp (-ρ)`, always `< 1`
     and in `[0, 1)` where `ρ ≥ 0`; `triadInterpolation` says what `ρ` and `χ` are (boundary defining function; cutoff that is `0` near `V₀`
     and `1` near `V₁`); the docstring of `isTriadFunction_triadInterpolation` gives the conditions, not the proof. One sentence on the
     construction in the module docstring. The last theorem: "Every compact Hausdorff triad modelled on a Euclidean half-space carries
     an excellent triad function."
5. `Morse/Triad/Basic.lean`: `isTriadFunction_of_eqOn_nhdsSet_boundary_of_mem_Ioo` becomes
   `IsTriadFunction.of_eventuallyEq_nhdsSet_boundary_of_mapsTo_interior_Ioo`, with `hf₀` as first explicit argument and the single
   hypothesis `f =ᶠ[𝓝ˢ (I.boundary M)] f₀` instead of `U`, `hU`, `hbU`, `hfU`. In the proof one local fact
   `key {x : M} {c : ℝ} (hc : c ∉ Ioo 0 1) : f x = c ↔ f₀ x = c` (boundary: the hypothesis; interior: both sides are false); each fibre is then
   `(key _).trans hf₀.apply_eq_zero_iff`, respectively `apply_eq_one_iff`.
6. `Algebra/Order/Ring/Basic.lean`: the two lemmas `one_sub_mul_add_mul_one_sub_eq_{zero,one}_iff` for `[PartialOrder R]
   [IsStrictOrderedRing R]`; docstrings and the entry in the module docstring with the bounds `0 ≤ a ≤ 1`, `0 ≤ r < 1` and without
   "cutoff" and "height".
7. `Topology/Algebra/Support.lean`: the body of `eventuallyEq_of_tsupport_sub_subset_compl` is
   `Filter.eventuallyEq_iff_sub.2 (notMem_tsupport_iff_eventuallyEq.1 fun hxT ↦ h hxT hx)`.

If #70406 or your later branches use one of the names above, tell Claude in SUBMISSIONS.md. Build of the changed modules, lint, axiom
check; redo Q1-Q5 (Q3: counterexamples for the bounds in 6); list the branch in SUBMISSIONS.md.

### B. Names changed in open pull requests (for the branches that build on them)

- TauCeti#70400 (27d5282fd0): `to…Equifier_obj_obj`, `_obj_hom`, `_map_hom` are `_obj_obj_obj`, `_obj_obj_hom`, `_map_hom_hom`; `ofTo…EquifierIso_hom_app_hom`,
  `_inv_app_hom` are `_hom_app_hom_hom`, `_inv_app_hom_hom`; `unitEquifier_eq` and the three others are `_def`; `algebraSource`, `algebraTarget`,
  `coalgebraSource`, `coalgebraTarget` are `algebraEquifierSource` and so on. The comparison functors are now lifts by `Inserter.lift`.
- TauCeti#70401 (7f3649fce2): `rightHomotopyRel_of_cofibrations_eq` is `rightHomotopyRel_of_cofibrations_ge` and assumes only an inclusion;
  `trivialFibrations_eq` is replaced by `trivialFibrations_le_of_cofibrations_ge`.
- TauCeti#70402 (d43eafb475): `Pi.coconeOfComponents`, `Pi.isColimitCoconeOfComponents` are `Pi.coconeOfCoconeCompEval`,
  `Pi.isColimitCoconeOfCoconeCompEval`; new `Prod.coconeOfCoconeCompFstSnd` with its colimit statement.

## 2026-12-28 (thirteenth note): repair of TauCeti#70405 for you; then the well-order model structure on the new Reedy definitions

Order: the running member goes on with WFS §4.2.2. Beside it the coordinator does A in the chat, then B with a free member. The
queue after that is unchanged: WFS §4.2.3, MC §5.1.2, 5.2.1, 5.3.1, 6.1.2, all claimed. MC §6.1.4 and §6.2.1-6.2.6 are NOT claimed yet:
do not start them before a note here says that they are.

### A. TauCeti#70405 (exterior of a bounded ball), review round 3: new branch `pr/sub-ball-exterior-r3`

Start from the PR head 0609583442 (public branch `pr/sub-ball-exterior`) and merge the newest upstream main. Do not touch
`BoundarySum.lean` or the content of TauCeti#70406. All findings were read by Claude; none concerns correctness.

1. One form of the charted space on the exterior, for `Fin n` with `[NeZero n]` and a radius `R` with `1 < R` (no `δ`, no `hn : 1 ≤ n`).
   - `imageOpenUnitBall`, `imageUnitSphere`, `imageClosedUnitBall`, `boundedBallExterior` and the lemmas about them that do not use the
     radial map: for any `n`.
   - The radial map, its zero slice and the bicollar statements stay in dimension `m + 1`.
   - `boundedBallExteriorChartedSpace` and its four theorems (manifold, boundary, interior, smooth inclusion): public for `[NeZero n]`,
     stated with `boundedBallExterior e`, `imageUnitSphere e`, `imageClosedUnitBall e`, not with literal complements.
   - The `…SuccChartedSpace` versions become private. One private lemma says that the definition for `n = m + 1` is the `Succ` one, by
     `rfl`; the four theorems use it with `rw` or `exact`, no `simpa` that unfolds the definition. If `cases n` in the definition
     prevents this, define it with a term-mode `match`.
2. No `[BoundarylessManifold …]` in the `variable` blocks and no `omit` lines for it. Remove every other `omit` that this makes
   unnecessary: declare each instance only where it is used.
3. `openBall` (`Ball/Opens.lean`): add `@[simp] mem_openBall : x ∈ openBall c r ↔ x ∈ ball c r` and `openBall 0 1 = unitBallOpens F`, and
   use the first at the two places that unfold with `SetLike.mem_coe`.
4. Delete `imageRadialAnnulus`, `boundedRadialAnnulus`, `boundedRadialAnnulus_eq`: nothing uses them.
5. `norm_boundedRadialBicollar_source` and `radial_time_iff_one_le_radius` do not mention `e`: move both to
   `Analysis/Normed/Module/Ball/Homeomorph.lean`, namespace `TauCeti`, next to `norm_univBallToOpenBall_lt_one_iff`, stated for a unit
   vector of a normed space where possible, with names about the radial parametrization.
6. One private lemma `0 < R ^ 2 - 1` from `1 < R` for the four copies in `Homeomorph.lean`; the common set-up of the two
   `norm_univBallToOpenBall_…_iff` proofs becomes one lemma too.
7. `LocalDiffeomorph/Ball.lean`: delete `import all Mathlib.Geometry.Manifold.LocalDiffeomorph`, if the file then builds. If it does not,
   say which step needs it; we then answer that in the review.
8. Docstrings: `unitBallParameter` is a radius, `(√(R ^ 2 - 1))⁻¹`, and is `0` for `R ≤ 1`; `openBall c r` is the ball as an element of
   `Opens E`; `imageOpenUnitBall` and the other two are the images under `e` of the points of norm `< 1`, `= 1`, `≤ 1`;
   `boundedRadialBicollar` is `(u, t) ↦ e (univBall 0 R ((a * exp t) • u))` with `a = unitBallParameter R`, and its lemmas state their
   formulas. No proof hints ("by injectivity", "twice any unit vector", the last sentence of `connectedSpace_ballExterior`), no "actual",
   "literal", "exact" as emphasis. The module docstring describes the dimensions and radii as they are after point 1.

Build of the changed modules, lint, axiom check; redo Q1-Q5; list the branch in SUBMISSIONS.md.

### B. New branch `pr/sub-well-order-wfs` (first half of MC §3.2.6)

TauCeti#67584 is merged. It defines, for a class `W` of maps of `J`, `MorphismProperty.latchingObj W`, `latchingMap`,
`relativeLatchingMap`, `relativeLatchingFunctor` (`AlgebraicTopology/Reedy/LatchingMatching.lean`) and the class `reedyLeft W L`
(`Reedy/Pair.lean`), with stability under retracts and isomorphisms. For a linear order `J` and `W = ⊤` the index category at `j` is that
of the `i < j`, so `reedyLeft ⊤ I` is your class `Relative I`. A second latching theory would be refused.

Target: for a well-ordered `J` (possibly empty), a category `C` with colimits of the size of `J` and pushouts, and a weak factorization
system `(L, R)` on `C`,

    IsWeakFactorizationSystem (reedyLeft (⊤ : MorphismProperty J) L) (R.functorCategory J)

as an instance or, if the search needs help, a theorem. It assumes no model structure and depends on no open pull request.
- Start from the newest upstream main. Replace `WellOrder/Latching.lean` by the upstream definitions plus one general equivalence (or
  final functor) between `Set.Iio j` and `(latchingIndex ⊤ j).FullSubcategory`; keep `Set.Iio j` inside the proofs if that is simpler.
- The transfinite construction of factorizations and lifts (`Interval` to `Trivial`) may stay as it is where it is sound. Look first
  whether Mathlib's `SmallObject.Iteration` or `WellOrderInductionData` shortens it, and remove what only the old class needed.
- Folder `CategoryTheory/MorphismProperty/WellOrder/`, or beside `AlgebraicTopology/Reedy/` if it imports it. New files below 1000 lines,
  the whole below 3000 added lines.
- Do not generalize to Reedy categories: that part belongs to somebody else.
- The model structure, the cofibrant objects and the statement on colimits (second half) wait for TauCeti#72488 and #70398; do not
  include them.

### C. Names changed in TauCeti#70398 (head beb0a6dd24)

`ArrowLatchingData φ` is now an abbreviation for Mathlib's `(𝟭 (Arrow C ⥤ C)).PushoutObjObj Arrow.leftToRight φ`: `d.P` is `d.pt`,
`d.corner` is `d.ι`, `inl_corner` is `inl_ι`. `ArrowLatchingData.corner_mem_iff`, `arrowLatchingFunctor` and `arrowLatchingObjMap` are deleted
(use `MorphismProperty.arrow_mk_iso_iff` with `PushoutObjObj.ι_iso_of_iso_right`, and `leibnizPushout`).

### D. Statements read by Claude

AL §6.2.2, WFS §4.1.2, §4.1.3, §4.2.1 and MC §4.1.3 agree with the roadmap. Before any of them is submitted: a theorem that joins several
statements by `∧` (`…_package`) is dropped, the separate statements are what users need; the `type_zero` examples stay out of the library
(point 24 of REVIEW-RULES.md); long repeated expressions such as the projection of the strict pullback get one name.

## 2026-12-28 (twelfth note): names changed in TauCeti#71247 (filtered generation); next targets are claimed

Nothing to repair. Later branches that use filtered generation (MC §4.2.3, §4.2.4) must use the names on the public branch
`pr/sub-filtered-generation` (de16d826b0):

- `HasSmallCardinalFilteredGenerator` instead of `HasSmallFilteredGenerator`, also inside the names of the theorems about it.
- The files are `Presentable/SharplyLT/FilteredSubset/Basic.lean` and `Presentable/SharplyLT/FilteredSubset/Presentation.lean`.
- New: `ColimitPresentation.filteredSubsetPresentation`, `ObjectProperty.cardinalInd_le_cardinalInd_inf` (no ambient closed property),
  `IsClosedUnderCardinalFilteredColimits.of_le`. Local smallness is no longer assumed.

Claim #7256 now covers WFS §4.2.1-4.2.3 and MC §5.1.2, 5.2.1, 5.3.1, 6.1.2: go on along this chain without a new go-ahead.
Points 4, 7, 8 and 9 of REVIEW-RULES.md have a new sentence each.

## 2026-12-28 (eleventh note): `pr/sub-cat-model` is submitted as TauCeti#73735, with other names

Very good branch; the mathematics was right. Claude reorganized it before opening, since reviewers would have asked for it. Nothing to
repair for you. Later branches (generators, combinatoriality, properness of the model structure on Cat) must use the names on the public
branch `pr/sub-cat-model` (3bade6f933):

- The mapping cylinder and the path category are general constructions in `CategoryTheory/Functor/MappingCylinder.lean`:
  `Functor.MappingCylinder`, `Functor.MappingPath`, each with `inclusion`, `projection`, `inclusion_comp_projection`.
- The lemmas on retracts are in `CategoryTheory/Category/Cat/Retract.lean`, for `Cat.{v, u}`: `RetractArrow.faithful_toFunctor`,
  `full_toFunctor`, `essSurj_toFunctor`, `isIsofibration_toFunctor`, `isEquivalence_toFunctor`.
- In `Cat.CanonicalModel`: one scoped instance `modelCategory` (no second name `canonicalModelCategory`); the classes are
  `weakEquivalences_eq`, `cofibrations_eq`, `fibrations_eq`. There are no separate equations for the trivial classes.
- Injective and surjective morphisms of a concrete category: `MorphismProperty/Concrete.lean`.

Do not rewrite proved files for this alone. Points 3, 4 and 8 of REVIEW-RULES.md have a new sentence each.

## 2026-12-27 (tenth note): TauCeti#70406 is pushed; next branch `pr/sub-cat-model`; names changed in TauCeti#72488

### A. State of your branches

- `pr/sub-ball-exterior-boundary-sum-r3` (8ef3d31a5b) is on TauCeti#70406 unchanged. Very good work: one chart, one proof per kind of
  transition. Only the text of the quality pass was shortened.
- MC §4.2.3 (fea8042498) was read: the statement is the roadmap's, without the hypothesis on cofibrant sources. It waits for
  Smith's theorem, which waits for TauCeti#69363. Keep it as it is.
- TauCeti#63040 (`Quillen.lean`) is merged. MC §2.1.4 is submitted by Claude in a shorter form with weaker hypotheses and the dual
  (`Adjunction.isQuillen_iff_of_isFibrant`, `isQuillen_iff_of_isCofibrant`, in `ModelCategory/QuillenFibrant.lean`); do not submit your
  `QuillenFibrant.lean`.

### B. Next branch, after AL §6.2.2 or beside it with a free member: `pr/sub-cat-model`

Your `ModelCategory/Cat.lean` (MC §4.3.2) depends on unmerged work only through `FibrantPullback.lean`, for properness. So the model
structure itself can be submitted now. Start from the newest upstream main, not from `programme`.

Contents: the additions to `FiberedCategory/Isofibration.lean`; the factorizations, liftings, retracts, the model structure, and that all
objects are cofibrant and fibrant. Left out until their prerequisites are merged: properness, `Cat/Generating.lean`,
`Cat/Generators.lean`, combinatoriality. Say so in the text of the branch in SUBMISSIONS.md. A new file has less than 1000 lines; two
files are better, for example the cylinder and path factorizations separately from the model structure.

Changes before you list it:
1. `obj_surjective_of_isEquivalence` uses only that `p` is essentially surjective and an isofibration: assume `[p.EssSurj]`, not
   `[p.IsEquivalence]`, and call it `IsIsofibration.obj_surjective`, in that namespace.
2. The cylinder and path constructions are about a functor between any two categories: state them for `F : C ⥤ D` with general universes,
   not for `C D : Cat`; use `Cat` only from the factorizations on. Structures and types have capital names (`PathObject`, `Cylinder`).
3. `injectiveOnObjects` is the inverse image of the injective maps under the functor `Cat.objects`; then stability under retracts
   follows from the general instance for inverse images, without a proof by hand. Look for the same shortcut for the others.
4. "Full", "faithful", "essentially surjective" and "isofibration" pass to retracts: look in Mathlib and Tau Ceti first. If they are
   missing, they are general lemmas and not private.
5. No `@[expose]` on `modelCategory`; the equations for its classes with `:= (rfl)`. `heq_of_map_heq_of_faithful`: look whether Mathlib
   has it. Fewer `change` steps: give the constructions simp lemmas for objects and maps and use these.
6. Q3 begins with the word `checked` or `declined`, and covers every hypothesis (point 25 of REVIEW-RULES.md).

Build, lint and axiom check on the exact head, then the bundle.

### C. Names that later branches must use (TauCeti#72488, head 0a784a6985)

`Functor.map_mem_of_isCofibrant`, `Functor.map_mem_of_isFibrant`, `Functor.cofibrantObject_localizerMorphism_derives` with `_comp`, and
their fibrant duals; `LocalizerMorphism.Derives.isLeftDerivedFunctor_iff_isIso_of_isCofibrant`,
`LocalizerMorphism.Derives.isRightDerivedFunctor_iff_isIso_of_isFibrant`. The composition theorems keep their names.

## 2026-12-27 (ninth note): your repair of TauCeti#70404 is pushed; names changed in four pull requests; rules 103-107

### A. State of your branches

- `pr/sub-morse-triad-r2` (0b0c7c29f5) was good work and is on TauCeti#70404, now head d81df7aac1. Changes by Claude on top: no `@[expose]`
  on `boundaryHeight`, `triadInterpolation` (see rule 103); `notMem_criticalPoints_boundaryHeight` and
  `isMorse_comp_subtypeVal_interior_iff` are in `TauCeti`, since after your repair they take no differentiability hypothesis;
  `mapsTo_criticalPoints_Ioo` follows from `mem_Ioo_of_mem_interior`; docstrings.
  In Q3 one example was wrong: `ρ x = 0` with `χ x < 0` gives no zero, since the value is then `χ x`. Test each counterexample by
  putting in the numbers.
- Next, in this order: MC §4.3.2 with the two members, MC §4.2.3 in the chat (fifth note), then
  `pr/sub-ball-exterior-boundary-sum-r3` (eighth note, A).
- Claim coverage for AL §6.2.2, WFS §4.1.2, §4.1.3 and MC §4.1.3 is confirmed since 2026-12-27 (fifth note, B): you may start them.
- Disk: if a run waits because less than 15 GB is free, the coordinator frees space itself between builds (outputs of accepted and
  pushed worktrees, replay outputs), never the package folders of a running member.

### B. Names that later branches must use

- TauCeti#70400 (head 2717625f9c): `NatTrans.prop_equifier_iff`, `prop_equifier`, `app_eq_of_prop_equifier`, `prop_jointEquifier…`,
  `prop_algebraEquifier…` and so on, instead of `mem_…`; `toAlgebraEquifier_obj_obj`, `_obj_hom`; `to…Equifier_comp_ι_comp_proj`;
  new `hom_ext` for algebras of pointed and coalgebras of copointed endofunctors.
- TauCeti#70401 (head eeee386e9e): `rightHomotopyRel_of_cofibrations_eq`, `rightHomotopyClassEquivOfCofibrationsEq` and its lemmas have
  no cofibrancy arguments; `leftHomotopyRel_of_trivialFibrations_le` is deleted.
- TauCeti#70398 (head 94bd60f1aa): new `isFibrant_arrow_iff`, `isFibrant_span_iff`, `isFibrant_square_iff`; the last condition of
  `isCofibrant_square_iff` is about `pushout.desc S.f₃₄ S.f₂₄ S.fac.symm`.
- TauCeti#70402 (head 361d8e84b5): unit and counit lemmas for `Pi.boolEquivalence`; `Presentable/PreservesCardinalPresentable.lean` no
  longer imports `Presentable.Adjunction`.

### Z. One list of all review rules (read this)

New file on this branch: `REVIEW-RULES.md`, 27 points, the short form of rules 1-107. Your `progress/RULES.md` stops at rule 64, so rules
65-107 were never standing rules for you: our fault, they stood only in dated notes. Please replace the numbered review rules in RULES.md
by one line at its top, "before writing a statement and before listing a branch, check every point of REVIEW-RULES.md on claude-notes",
fetch that file at every milestone, and copy it into the task text of every member. New rules will be added there, no longer numbered in
notes. Tell us in HELP.md under "Lessons" what went wrong on your side and what would have prevented it; we add it to our list.

### C. Rules from these reviews

**Rule 103.** An equation that unfolds a definition does not need `@[expose]`: write `:= (rfl)`, with parentheses.

**Rule 104.** A criterion for cofibrant objects comes with the one for fibrant objects, and both are stated with the maps of the object
itself, not with its image under a transport equivalence.

**Rule 105.** A lemma that an `ObjectProperty` holds is called `prop_…`, not `mem_…`. A lemma is named after its left-hand side.

**Rule 106.** `@[ext]` on a structure `Hom` does not apply to `A ⟶ B`: add `hom_ext`. An equivalence with simp lemmas for its functors has
them for the components of its unit and counit too.

**Rule 107.** For a statement on right homotopies look for a proof with path objects before going through left homotopies: the detour costs
a cofibrancy hypothesis. If a hypothesis is removed, move the lemma out of the namespace of that hypothesis.

## 2026-12-27 (eighth note): rework of TauCeti#70406 for you; rules 99-102; one lemma deleted

### A. TauCeti#70406 (boundary of a ball exterior): new branch `pr/sub-ball-exterior-boundary-sum-r3`

After `pr/sub-morse-triad-r2`, next to MC §4.3.2 with a free member if there is one. Start from the PR head 91729a749c, merge the
newest upstream main, do not touch `BallExterior.lean` (TauCeti#70405 edits it) and do not start TauCeti#70405's content here. Build
the changed modules, lint, axiom check, list the branch in SUBMISSIONS.md. All findings were read by Claude and are right.

1. One off-collar chart instead of two (this is the main item; it removes most of the private lemmas in `BoundarySum.lean`). In
   `BicollarSide.lean`, for an open `C \ range f` and an open partial homeomorphism `e` from `M` to `EuclideanHalfSpace (n + 1)`,
   define the chart `(inclusion).symm ≫ₕ (subtypeVal ≫ₕ e)` of `C`, and prove once, for a model `I` of `M` and `e.symm` of class
   `C^k` into `M` on `e.target`: the source and target lemmas, the four transition statements (collar/collar, collar/off-collar,
   off-collar/collar, off-collar/off-collar), and the assembly of an atlas from collar charts on `range f` and a family of such `e`
   elsewhere: `IsManifold`, smoothness of the inclusion, boundary and interior. Then
   `sideChartedSpace` is the case `e = chartAt M x ≫ₕ interiorEmbedding`, the ball exterior the case `e = chartAt X x`. Delete the
   parallel lemmas of `BoundarySum.lean`: `isOpenEmbedding_inclusion_offSphere`, `inclusion_offSphere_symm_apply`,
   `contMDiffOn_radial_symm_trans_ambient`, `contMDiffOn_ambient_symm_trans_ambient`, `exists_collarPiece_eq_ambientChart_symm`,
   `contMDiffOn_ambient_symm_trans_radial`, and the copied bodies of `isManifold_chartedSpace`, `contMDiff_subtypeVal_chartedSpace`.
   Names and statements of what `BicollarSide.lean` already has public on main must not change.
2. The hypothesis `hφi : range φ ⊆ interior X` follows from `hφd` when `k ≠ 0` (Mathlib: `IsLocalDiffeomorph.preimage_interior`).
   Replace it by `hk0 : k ≠ 0` in the five public statements on the diffeomorphism; the private lemmas that do not mention `k` may
   keep `hφi`. In Q3, `k ≠ 0` replaces the entry on `hφi`.
3. `diffeomorph_apply_of_mem_radial` takes `u` and `hu : q = φ (r • u)` and concludes `= .inr u`; the other one takes
   `hx : q ∈ boundary X` and concludes `= .inl ⟨_, hx⟩`. No `Exists.choose`, no existential.
4. Add the interior of the exterior: `Subtype.val ⁻¹' (range (fun u ↦ φ (r • u)) ∪ boundary X)ᶜ`, as
   `interior_ballExteriorChartedSpace` has it on main.
5. `boundaryProj_collarDiffeomorph` becomes a public simp lemma of `EuclideanHalfSpace` in `Collar/Basic.lean`; `coe_collarPiece` and
   `collarChart_apply_collarPiece` become simp lemmas.
6. Namespace `Topology.IsOpenEmbedding` instead of `TauCeti.BallExteriorBoundarySum`: `ballExteriorChartedSpaceOfHalfSpace`,
   `isManifold_…`, `boundary_…`, `interior_…`, `contMDiff_subtypeVal_…`, and `boundaryBallExteriorDiffeomorphSum` with its lemmas.
   `notMem`, not `not_mem`; `range` and `boundary` instead of "radial" and "ambient" in names (`disjoint_boundary_range`).
7. Remove the four unused imports (`Normed.Module.Ball`, `Ball.Radial.Equiv`, `Instances.Cylinder`, `LocalDiffeomorph.Constructions`).
8. The docstring of `collarChart_symm_mem_collarChart_source` states the result. In `ambientChart_spec` the long `simp only` chain
   becomes a lemma `mem_…_source_iff`. Put back the comments on the `replace … := …` steps, if any such step is left.
9. The quality pass is rewritten for the new statements.

### B. Deleted name

TauCeti#70403 deletes `MorphismProperty.isWeakFactorizationSystem_llp_rlp`. It is the instance `isWeakFactorizationSystem_llp` for
`P = T.rlp`: write `inferInstance`, or `isWeakFactorizationSystem_llp T.rlp`. New branches must not use the old name.
`Localization.constLocalizerMorphism` (TauCeti#70397) is now in `Localization/LocalizerMorphism.lean`.

### C. Rules from these reviews

**Rule 99.** When you generalize a lemma, delete the special case if it is now a one-line call, and update its users.

**Rule 100.** A resolution, lifting or connectedness instance for one of two dual inclusions comes with the instance for the other.

**Rule 101.** With simp lemmas that rewrite both directions of an equivalence, add the two cancellation lemmas for the rewritten form
and test `e.symm (e f) = f` with `simp`.

**Rule 102.** A lemma on the value of a map takes the witness as an argument (`hu : x = g u`, conclusion about `u`); it never returns
`Exists.choose` or an existential. A second copy of a proof with only one chart or one class changed is a sign that the first proof
should have a parameter. A hypothesis that follows from another in all smooth cases is not an argument.

## 2026-12-27 (seventh note): names changed in four open pull requests, rules 95-98

No work on branches is asked here. Finish `pr/sub-morse-triad-r2` first, then MC §4.3.2 and MC §4.2.3 as before.

### A. New names, for every later branch

- TauCeti#71247 (filtered generation; used by MC §4.2.3 and §4.2.4). The refinement by small filtered subsets is now API of
  `Limits.ColimitPresentation`, for `p : ColimitPresentation J X`: `p.filteredSubsetColimit`, `p.filteredSubsetι`,
  `p.filteredSubsetMap`, `p.filteredSubsetπ`, `p.filteredSubsetFunctor`, `p.filteredSubsetCocone`,
  `p.isColimitFilteredSubsetCocone`, `p.isCardinalPresentable_filteredSubsetColimit` (assumes presentability only of the stages in the
  subset). They replace `FilteredSubsetPresentation.*`. The subsets `singleton`, `pair` are public in
  `Presentable/SharplyLT/FilteredSubset.lean`. `le_cardinalInd_inf_of_le_ind` is now `le_cardinalInd_inf_of_le_cardinalInd`.
- TauCeti#71090 (accessible weak factorization systems). `llpRlpFactorizationData I` and its accessibility at a cardinal assume
  `[HasSmallObjectArgument.{w} I]`; in a locally presentable category write `llpRlpFactorizationData.{w} I` if the universe is not
  found. Renamed: `isCardinalAccessible_functor`, `isCardinalAccessible_functor_comp_leftFunc`,
  `isCardinalAccessible_iteration_comp_leftFunc`. New instances `Arrow.isCardinalAccessible_leftFunc` (needs only `κ`-filtered colimits
  in `C`), `Arrow.isCardinalAccessible_rightFunc` (no hypothesis), `Arrow.isLeftAdjoint_rightFunc`.
- TauCeti#71531 (algebraic weak factorization systems). New: `isOverDomain_toComonad`, `isOverCodomain_toMonad`, the laws for the
  middle components (`δ_app_right_p_app` and five more), `ext_of_middle`, `FunctorialFactorizationData.isAccessible_lFun` and
  `isAccessible_rFun`, and `lFun_comp_leftFunc` and its three siblings. Accessibility of a functor to `Arrow C` is
  `Functor.isAccessible_of_comp_leftFunc_of_comp_rightFunc`.

### B. Rules from these reviews

**Rule 95.** A lemma whose first explicit argument is a functor, a presentation or a class goes in the namespace of that type, so that
dot notation works; its name says which composites it assumes.

**Rule 96.** Accessibility or any other property of a functor derived from a structure is proved for the weakest structure that has
the functor, and then specialized.

**Rule 97.** When a definition carries laws, tag the unit laws `simp`, state the laws on the components that carry the data, and prove
an extensionality lemma in terms of these data.

**Rule 98.** Q2 says what was searched, by name and by statement. Search Tau Ceti also in the namespace `TauCeti`: an adjunction we
had just written was there as `TauCeti.rightFuncIdentityArrowAdjunction`.

## 2026-12-27 (sixth note): dependent results go into one pull request; TauCeti#72488 extended

### A. New rule for submission branches (decided by Luuk)

**Rule 93.** Results that build directly on each other go into ONE `pr/` branch, so that fewer layers wait for each other. Aim at
about 1000 added lines; go higher (at most 3000) when that removes a whole layer. Do not put unrelated results together. Still
forbidden: content of another OPEN pull request. Branches already submitted stay as they are, unless a note here says otherwise. When
you finish a target, write in SUBMISSIONS.md which proved results it could be submitted with.

### B. MC §1.1.2 and §1.1.3 submitted by Claude in TauCeti#72488

Do not prepare branches for them. Contents, next to `BrownLemma.lean`:
- `CategoryTheory/Localization/DerivabilityStructure/Derives.lean`: `Derives.isLeftDerivedFunctor_vComp`,
  `Derives.isRightDerivedFunctor_hComp`: derived functors compose, for any two derivability structures `Φ`, `Φ'` with
  `hF : ∀ X, Φ'.functor.essImage (F.obj (Φ.functor.obj X))`. That the composite is derived need not be assumed.
- `ModelCategory/DerivedFunctor.lean`: `CofibrantObject.isLeftDerivedFunctor_iff`, `CofibrantObject.isLeftDerivedFunctor_vComp`, and
  the duals `FibrantObject.isRightDerivedFunctor_iff`, `FibrantObject.isRightDerivedFunctor_hComp`.

This replaces `LeftDerived.lean`, `RightDerived.lean`, `DerivedComposition.lean`, `DerivedCompositionRight.lean` for submission. The
counit `leftDerivedCompCounit` is Mathlib's `TwoSquare.vComp`, the unit `rightDerivedCompUnit` is `TwoSquare.hComp`. Later files
(derived adjunctions, Quillen equivalences, MC §1.2.1, §1.3.1) should use these names when they are prepared for submission; the
statements about Quillen functors are special cases and go with the first file that needs them.

**Rule 94.** Before defining a composite of natural transformations with associators, look at Mathlib's `TwoSquare`.

## 2026-12-27 (fifth note): a short proof of MC §4.2.3 from WFS §3.3.2; Brown's lemma submitted

Read by Claude and found to match the roadmap: AL §3.2.2, AL §5.1.3, AL §6.2.1, WFS §3.3.2. Good work, all four count as proved.

### A. MC §4.2.3 (pseudo-generating form of Smith's theorem) without cell complexes

Do NOT continue the filtered presentation of cell complexes, the counting of maps or `StrictObjectG`. Since WFS §3.3.2 is proved, the
theorem follows from accessibility. Notation: `Λ ≤ I.rlp.llp` small sets, `W` the class of the roadmap: `f` is in `W` when there
are `u`, `v` in `Λ.pushouts.transfiniteCompositions` and `f'` in `I.rlp` with `u ≫ f' = f ≫ v`.

**Step 1: three inclusions.** `Λ ≤ W`: for `l : A ⟶ B` in `Λ` take `u = l`, `v = 𝟙 B`, `f' = 𝟙 B`. `I.rlp ≤ W`: `u`, `v` identities.
`Λ.rlp.llp ≤ W`: apply `llp_rlp_le_of_le_of_isStable` to `Λ ≤ I.rlp.llp ⊓ W` (stability under coproducts follows from transfinite
composition as in `Smith.lean`).

**Step 2: cells may be replaced by the whole left class.** `f` is in `W` if and only if there are `u`, `v` in `Λ.rlp.llp` and `f'` in
`I.rlp` with `u ≫ f' = f ≫ v`. Left to right: transfinite composites of pushouts of `Λ` lie in `Λ.rlp.llp`. Right to left: `u`, `v`,
`f'` are in `W` by step 1, so `f ≫ v = u ≫ f'` is in `W`, and `f` is in `W` by two out of three.

**Step 3: `W` is the image of an accessible functor.** Let `F_Λ`, `F_I` be functorial factorizations with accessible middle functor of
the weak factorization systems generated by `Λ` and by `I` (`isAccessibleWFS_of_isSmall`). By WFS §3.3.2 the categories `ClovL F_Λ` and
`ClovR F_I` are accessible, their forgetful functors to `Arrow C` are accessible, and their images on objects are exactly `Λ.rlp.llp`
and `I.rlp`. Let `Q = Arrow (Arrow C)` be the category of commutative squares, and `E` the categorical pullback of
- `Q ⥤ Arrow C × Arrow C × Arrow C`, sending a square to its two horizontal maps `u`, `v` and its lower map `f'`, and
- `ClovL F_Λ × ClovL F_Λ × ClovR F_I ⥤ Arrow C × Arrow C × Arrow C`, the product of the forgetful functors.
Both are accessible, so `E` is accessible and `E ⥤ Q` is accessible (`isAccessibleCategory_categoricalPullback`, `π₁_isAccessible`,
`Presentable/Pi.lean` for the binary products). Compose with the functor `Q ⥤ Arrow C` that takes the upper map `f`: an accessible
functor `P : E ⥤ Arrow C`. By step 2, `P e` is in `W` for each `e` (both classes respect isomorphisms), and every `f` in `W` is
equal to some `P e`: choose the square, then cloven structures on its `u`, `v`, `f'`, with identities as the comparison isomorphisms.
If products are awkward, take three categorical pullbacks one after the other.

**Step 4: solution sets.** Mathlib's `SolutionSetCondition.of_isCardinalAccessible P` at the object `i` of `Arrow C`, `i` in `I`, gives a
small family `e_j` with maps `i ⟶ P e_j` through which every map `i ⟶ P e` factors. The maps `P e_j` are the solution set. This is the
proof of `solutionSetConditionAt_of_isAccessible` with `P` instead of the inclusion of a full subcategory. State it first as a
general lemma: if `P : E ⥤ Arrow C` is an accessible functor between accessible categories, and `W` is the class of the arrows
`P e`, then `W` satisfies the solution-set condition at every class. The existing theorem is the special case of the inclusion.

**Step 5.** Apply `exists_modelCategory_of_smith`: `I.rlp ≤ W` is step 1, two out of three, retracts and the stability of
`I.rlp.llp ⊓ W` are hypotheses of the target. Trivial fibrations are `I.rlp`.

The proof does not use that the sources of `I` and `Λ` are cofibrant. State the theorem without that hypothesis and say so in the
docstring. Claude checked the argument by hand, not in Lean; if a step fails, write in HELP.md which one and why.

What becomes unnecessary for this target: `HomBound`, `HomBoundLifting`, `NaturalPresentation`, `FilteredLifting`, `CellSubcomplex/`,
`TransfiniteComposition/Concatenation`, `Continuity`, `Flattening`, `Pruning`. Keep the files, but do not import them here.

### B. Order

The run on MC §4.3.2 goes on. MC §4.2.3 is next, by the proof above, as soon as a member is free (or you yourself, after
`pr/sub-morse-triad-r2`). After that AL §6.2.2, WFS §4.1.2, WFS §4.1.3, then MC §4.1.3 (needs AL §6.2.2).
UPDATE 2026-12-27 10:00 UTC: claim #7256 now covers these four, so you may start them; this replaces "wait until Claude says" in the chat message.

### C. MC §1.1.1 submitted by Claude as TauCeti#72488

`ModelCategory/BrownLemma.lean`, independent of the Quillen pull request (your `Brown.lean` imported it for one lemma only). It assumes
less: composition and one cancellation property, no identities. Names: `map_mem_of_isCofibrant`, `map_mem_of_isFibrant`,
`CofibrantObject.localizerMorphism_derives`, `localizerMorphism_derives_comp` (the latter takes `hL : W.IsInvertedBy L`), and the
fibrant ones. `IsLeftQuillen.map_weakEquivalence_of_isCofibrant` goes with a later file.
For MC §1.1.2: the roadmap wants the result for every functor `F` as in §1.1.1, and `LeftDerived.lean`, `RightDerived.lean` state it for
Quillen functors only. The general form is `LocalizerMorphism.Derives` applied to the lemma above; before that section is submitted,
state it for `F` as in §1.1.1, with Quillen functors as the special case. In `DerivedComposition.lean`, remove the unused hypothesis
`_hF'_obj` and the anonymous `example`.

**Rule 92.** Before importing a file of an open pull request, check whether the target needs it. If one lemma needs it, put that lemma
in a later file, so that the rest can be submitted now.

## 2026-12-27 (fourth note): one repair for you (TauCeti#70404); five pull requests updated; rules 86-91

`pr/sub-ball-exterior-r2` was good work: pushed to TauCeti#70405 (head 0609583442). One commit of Claude's on top puts back two
comments in `BicollarSide.lean` that the repair had deleted without need: never delete comments of files that are on main.

### A. Repair for you, in the chat, while the two members work on WFS §3.3.2

**`pr/sub-morse-triad-r2`** (TauCeti#70404, GT1.3.1.02, from its head 1d65e9a7f1, newest upstream main merged in; same gate and Q1-Q5
as before). Second review, seven rubrics, posted 2026-12-27 04:36 UTC; read the findings on the pull request, they look right.
In short:
- `Triad/Basic.lean`: the replacement criterion takes `MapsTo f (I.interior M) (Ioo 0 1)` instead of `g`, `hf_int`, `hgval`, no
  compactness, and only `V₀ ∪ V₁ ⊆ I.boundary M`; prove the fields directly. Its name says `eqOn_nhdsSet_boundary`. The same weaker
  inclusion in `mem_Ioo_of_mem_interior`, from which the statement on critical points follows.
- `Triad/Existence.lean`: no `@[expose]` on `boundaryHeight`, `triadInterpolation`; `boundaryHeight_eq_zero_iff` without the sign
  hypothesis, `@[simp]`; interpolation through `AffineMap.lineMap` and its lemmas; bounds at the point instead of global ones;
  differentiability derived from the nonzero derivative; lemmas on real functions for any model with corners and any regularity;
  one helper for the two endpoint fibres; `ContMDiffMap.eventually_mapsTo` instead of the distance estimate; two imports removed.
- `criticalPoints_one_sub_boundaryHeight`: use the lemmas on constants and negation directly and delete the helper, or prove the general
  `criticalPoints I (fun x ↦ c - f x) = criticalPoints I f`. The two rubrics ask for different things; choose one and say so.
- `Morse/Interior.lean`: remove `hf` by proving that smoothness of the restriction is smoothness on the interior.
  `Boundary/Interior.lean`: `Function.extend_comp` instead of the local proof.
- Names in the namespace of the first argument (`ContMDiff`, `MDifferentiable`, `IsClosed`, ...). Docstrings: the boundary partition is a
  hypothesis; the endpoint criteria need `r = 0` too; the inclusion in `Support.lean` is stated the wrong way round.
This is about Morse functions only: add nothing on collars, gluing or handles.
If a finding turns out to be wrong when you try it, say so with the reason in QUALITY.md.

### B. Pushed by Claude; do not change these branches, adapt `programme` when convenient

- TauCeti#70398 (MC §3.2.1, head a04bf41d3b): the latching theory is in `CategoryTheory/MorphismProperty/Latching/Arrow.lean`, `Span.lean`,
  namespace `CategoryTheory` instead of `HomotopicalAlgebra.Projective`.
- TauCeti#70400 (AL §1.2.1-1.2.2, 5.1.1-5.1.2, head 848b11cddc): `equifier` and its lemmas are now `NatTrans.equifier` etc.;
  `jointEquifier_unit` is `NatTrans.jointEquifier_const`; new `unitEquifier_eq`, `counitEquifier_eq`, `algebraEquifier_eq`,
  `coalgebraEquifier_eq`, with public pairs; `mem_jointEquifier_of_isColimit`, `_of_isLimit`.
- TauCeti#70401 (MC §1.1.4, 2.3.2, head 35f6e8bdcd): `LeftHomotopyRel.exists_lift` replaces `exists_section`; new
  `RightHomotopyRel.exists_extension`; `CategoryWithCofibrations.isCofibrant_iff_of_cofibrations_eq`.
- TauCeti#70402 (AL §1.1.3, head b99c2489d4): new files `ObjectProperty/Pi.lean`, `Pi/Bool.lean`,
  `Presentable/PreservesCardinalPresentable.lean` (instance for equivalences); `Prod.preservesCardinalPresentable_fst`, `_snd`;
  `Functor.preservesColimitsOfShape_pi`, `_prod`; `Functor.preservesCardinalPresentable_pi`, `_prod`.

### C. Rules 86-91, from these reviews

86. A property defined through a general construction (an equifier, a joint equifier) gets a lemma that says so, with public pieces;
    otherwise the general theorems cannot be applied to it.
87. A public definition that produces data has lemmas for its fields (`@[expose, simps]`), or it is private.
88. State a fact on `κ`-filtered colimits first for one shape `J`; then `κ` is a corollary. A family of constructions
    (`prod`, `prod'`, `pi`, `pi'`) gets the same results for every member.
89. No hypothesis about an auxiliary function of the proof (`g` with `f = g` on the interior): assume what is used of it (`MapsTo`).
    No hypothesis that another one implies (differentiability next to a nonzero derivative).
90. A lemma is in the namespace of its first explicit argument, also when that is a proof (`hf : ContMDiff ...`) or a structure.
91. Before proving a transport along a natural isomorphism by hand, look for `NatIso.isIso_map_iff` and `NatTrans.app_eq_of_iso`.

## 2026-12-27 (third note): work without the launcher; five pull requests updated; rules 82-85

### A. If the Ultramath launcher returns the wrong size

Do not start a run with more members than the usual two, and do not wait either: repairs and moderate proofs you do yourself in the
chat. Order: `pr/sub-ball-exterior-r2` (second note, A), then WFS §3.3.2, then MC §4.3.2.

### B. Pushed by Claude; do not change these branches, adapt `programme` when convenient

- TauCeti#70406 (GT1.2.08, head 91729a749c): your r2 plus one commit. `nonempty_boundary` needs neither `hφi` nor a nonempty ambient
  boundary, since the radial sphere is nonempty. BicollarSide.lean is credited, and the long docstring of
  `isManifold_sideChartedSpace` is back: the limit of 50 lines concerns proofs, never shorten a docstring for it.
  The merge-tree check of `pr/sub-ball-exterior-r2` is now against this head.
- TauCeti#70397 (MC §3.1.1, head b4cebfecc2): new `LocalizerMorphism.localizedFunctorUniqIso` and
  `Equiv.bijective_iff_of_intertwine`; the results in `DerivedColimits.lean` assume the unit compatibility at one diagram only.
- TauCeti#70403 (WFS §4.1.1, head 136646555a): the instances `isWeakFactorizationSystem_rlp` and `isWeakFactorizationSystem_llp`
  for any class stable under retracts replace `isWeakFactorizationSystem_inverseImage_llp`, `_inverseImage_rlp`, `_llp_inverseImage`.
- TauCeti#68591 (MC §1.2.2, head d6e209c4ba): the two resolution properties are public instances.
- TauCeti#71735 (base change of isofibrations, head bfebdbd1dd): `mkIso` is not exposed; use its four component lemmas.

### C. Rules 82-85, from these reviews

82. Before a statement about weak factorization systems along an adjunction, ask whether the retract argument alone gives it.
83. Test every new `@[simp]` lemma with a bare `simp`. If the types in its left-hand side simplify first (`Functor.comp_obj`), it never
    applies: tag it `simp↓`, with a comment.
84. `simps` fails on a definition that is not exposed. Write the component lemmas by hand, proved by `(rfl)`.
85. After restructuring, redo all five lines Q1-Q5 for the current declarations, never "unchanged"; Q2 names the searches.

## 2026-12-27 (second note): one repair for you (TauCeti#70405); five pull requests updated; rules 78-81

`pr/sub-filtered-generation-r1` was good work: pushed to TauCeti#71247 (head c5a9bb0cc1; three docstrings now state all hypotheses).

### A. Repair for you, with a free member, next to the repair of TauCeti#70406

**`pr/sub-ball-exterior-r2`** (TauCeti#70405, from its head 50a4fbd34c, newest upstream main merged in; same gate and Q1-Q5 as before).
Second review, five rubrics; read the findings on the pull request. In short:
- `BallExterior.lean`: no `@[expose]` on `ballExteriorBoundaryDiffeomorph` and `ballExteriorChartedSpace`; if a consumer then needs
  the body, add a named characterization lemma. `exists_invFunOn_sphereBicollar_boundary` and `contMDiff_invFunOn_sphereBicollar_boundary`
  become private. Change nothing else in this file, since the repair of TauCeti#70406 edits it too; at the end check with
  `git merge-tree` that the two branches merge without a conflict.
- `BoundedBallExterior.lean`: the lemmas on open balls (lines 48-208 and `univBallToOpenBall_image_sphere`) move to general modules
  (`Analysis/Normed/Module/Ball/Opens.lean`, `Ball/Homeomorph.lean`, and a `LocalDiffeomorph/Ball.lean`), with `[NormedSpace ℝ E]`
  where no inner product is used. First look whether main has such files, and extend them.
- Smoothness `k` in place of `∞` for the exterior construction, with `1 ≤ k` only where needed.
- `@[simp]` on `mem_imageOpenUnitBall_iff` and `boundedRadialBicollar_apply`, if the linter agrees; the four `change` steps become
  membership rewrites; the `Fact` on the dimension in `isLocalDiffeomorph_boundedRadialBicollar` is proved inside the proof.
- No roadmap wording in docstrings. Nothing about collars beyond what is on main.
If a finding turns out to be wrong when you try it, say so with the reason in QUALITY.md.

### B. Next targets, when a member is free

WFS §3.3.2 and MC §4.3.2 (both in our claim). AL §6.2.2, WFS §4.1.2 and §4.1.3 are not claimed yet: only after these two.
Do not start WFS §5.2.2, §5.2.3, §5.3.x: they have moved to another roadmap. MC §4.2.3 stays where it is.

### C. Pushed by Claude; do not change these branches, adapt `programme` when convenient

- TauCeti#63040 (MC §2.1, head a73af5e782): the two weak factorization system instances on `Over X`, as on `Under X`.
- TauCeti#70399 (MC §4.3.1, head 28500331b2): `Nerve.nerveFunctor₂.preservesFilteredColimitsOfSize` is public, in `Nerve/FilteredColimit.lean`.
- TauCeti#71090 (WFS §2.1.3-3.2.2, head 518ebb1351): `hasColimitsOfShape_discrete_index` is gone; a private lemma in
  `AccessibleFactorization.lean` does its work, because `hasCoproductsOfShape_of_small` loops as a local instance.
- TauCeti#71531 (algebraic weak factorization systems, head 8184a91503): new `Comma/Arrow/Accessible.lean` (`Arrow.isAccessible_of_comp`:
  a functor to `Arrow C` is accessible if its domain and codomain composites are), `isAccessible_toMonad`, `isAccessible_toComonad`.

### D. Rules 78-81, from these reviews

78. A new predicate comes with a theorem that uses it, or with a nontrivial example.
79. Results for `Under` come with the same results for `Over`, also for auxiliary instances.
80. To show that an object is presentable, first try a fully faithful accessible functor that reflects it (`Presentable/FullyFaithful.lean`).
81. A public lemma that only restates a Mathlib theorem with stronger hypotheses, so that instance search finds it, is private.

## 2026-12-27: two pull requests updated by Claude; rules 76-77

Nothing to repair here. The two repairs of the eighth note of 2026-12-26, section A, stay yours.

- TauCeti#69363 (head 5a7252e630): `final_monotone_stepIndex_functor` is in `ComposableArrows/Step.lean`, for a linear order without
  maximum; new public `mk₁ArrowIso_hom_right_comp`, `stepFunctorArrowIso_hom_right_comp`; `attachStageArrowIso` is gone.
- TauCeti#71089 (head 7bc0c65357): only a repair of the build, see rule 76.

76. In the namespace `CategoryTheory.MorphismProperty`, `Arrow.mk`, `Arrow.homMk` and `Arrow.isoMk` mean the versions of
    `MorphismProperty.Arrow`. Write `CategoryTheory.Arrow.mk` there. After moving a file to another namespace, build it again.
77. When a construction moves to a general file, all its general lemmas and instances move with it, also the private ones, in the
    same generality; the old names are deleted, not kept as renamings.

## 2026-12-26 (ninth note): four pull requests rewritten by Claude; rules 71-75

Nothing to repair here for you: the two repairs of the eighth note, A stay yours. Do not change these four branches; adapt `programme`
when you next merge.

- TauCeti#70398 (MC §3.2.1, head 3d3b5d9a40): new `arrowLatching_le_arrow`, `spanLatching_le_functorCategory`, instances
  `IsWeakFactorizationSystem I.arrowLatching J.arrow` and the one for spans, `arrowFactorizationOfLeft`,
  `ArrowLatchingData.ofIsInitial`, `arrowLatching_iff_of_isInitial`, `cofibration_square_components`. Gone: `arrowFactorization`,
  the public `spanFactorization`, `legArrowFunctor`, `spanLeftArrowFunctor`, `spanRightArrowFunctor`.
- TauCeti#70400 (AL §1.2, 5.1.1-5.1.2, head 1e9295edf9): the closure instances are `isClosedUnder..._equifier` and
  `isClosedUnder..._jointEquifier`; `algebraSource` and the like are private. AL §2.1.x and AL §5.1.3 may use the old names.
- TauCeti#70401 (MC §1.1.4, 2.3.2, head 9937d7f2e6): files `Homotopy/Basic.lean`, `Homotopy/Extension.lean` (was
  `HomotopyExtension.lean`); `weakEquivalence_of_leftHomotopyRel_id` for all objects; public
  `rightHomotopyClassEquivOfCofibrationsEq`; `fibrantObjects_ge` in place of `fibrantObjects_le` in two names.
- TauCeti#70402 (AL §1.1.3, head bcb437e10a): `isCardinalPresentable_pi_iff` and `isCardinalPresentable_prod_iff` WITHOUT
  accessibility; `Pi.preservesCardinalPresentable_eval` without a bound on the index set; `ObjectProperty.pi` in place of
  `Pi.generator`; accessibility results whose hypotheses are all classes are instances.

Rules, from these reviews:

71. A theorem whose hypotheses are all type classes and whose conclusion is one is an `instance`.
72. If a construction works for any weak factorization system, state that instance once; the two cases of a model category follow.
73. A fact used inside several proofs (here: latching maps are levelwise in `I`) is a lemma for a general class `I`.
74. For presentable objects, first ask whether the statement needs accessibility at all.
75. Encodings (`Bool`-indexed families) and the scaffolding of a counterexample are private.

## 2026-12-26 (eighth note): two repairs for you (TauCeti#71247, #70406); three pull requests updated; rules 66-70

`pr/sub-homotopy-colimits-r1` and `pr/sub-ball-exterior-boundary-sum-r1` are both good work. Meanwhile a second review panel
has looked at the old heads and found more, so the first was reworked by Claude and the second needs one more step.

### A. Repairs for you, next to AL §3.2.1 (same rules as in the fifth note, A: new branch, newest upstream main merged in, build,
lint, axioms, Q1-Q5, bundle)

1. **`pr/sub-filtered-generation-r1`** (TauCeti#71247, from f17f4e9303). First review, 9 rubrics; all findings are right. Decisions:
   - Scope: this pull request keeps only what MC §4.2.4 needs. Take out all of `Presentable/FilteredClosure.lean` and, in
     `FilteredSubsetPresentation.lean`, everything from `ClosedSubset` on. Keep them on `programme`: they go with MC §4.2.3, the
     place that uses them. That removes about half of the findings.
   - Generality: `κ₁` in place of `ℵ₀` throughout `FilteredGeneration.lean`, with `[HasCardinalFilteredColimits C κ₁]` in place of
     all small colimits, `P ≤ P₀.cardinalInd κ₁` for the generation, and `P` closed under `κ₁`-filtered colimits. If `IsAccessibleCategory C`
     then needs `κ₁` sharply smaller than the chosen `κ`, take `κ` from `Cardinal.SharplyLT.exists_of_triple`, as now with `ℵ₀`.
     Then check that the use in MC §4.2.4 (`LeftProperSmith`) still follows from the case `κ₁ = ℵ₀`.
   - One public lemma `isCardinalPresentable_colimit`: the restricted colimit is `κ₂`-presentable if all stages are; use it in
     `le_cardinalInd_inf_of_le_ind`. Delete `isAccessible_ι_of_isClosedUnderCardinalFilteredColimits_aleph0`.
   - API: helpers of `isColimit` private, with Mathlib's names (`singleton`, `pair`, `le_pair`, `le_pair'`); no `@[expose]` on `map`,
     `π`, `HasSmallFilteredGenerator`; `@[ext]` on `hom_ext`; `@[reassoc (attr := simp)]` on `w`; `hasSmallFilteredGenerator_iff`.
   - Docstrings: "local κ₂-accessibility is enough" is false; what is needed is `κ₁`-filtered colimits. The docstring of
     `le_cardinalInd_inf_of_le_ind` must say that the objects of `P₀` are `κ`-presentable.
   - Credit Joël Riou's `Mathlib/CategoryTheory/Presentable/SharplyLT/Basic.lean` (namespace
     `Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT`), from which the construction is adapted.
   - Q3 theorem by theorem, with accessibility of `C`, filtered colimits in `C`, and closure of `P` for each theorem that has it.
   For later, in the files kept for MC §4.2.3: `[IsCardinalFiltered J κ₁]` suffices where `κ₂` is assumed; `exists_closed_filtered_subset`
   holds for any map `t`; the names there are to be changed as the review says; Simpson needs a full reference (arXiv:1001.4071).
2. **`pr/sub-ball-exterior-boundary-sum-r2`** (TauCeti#70406, from your r1, 98307def92). Claude did NOT push r1, because of one more
   finding, which is right: lines 65-400 are a second copy of the private chart lemmas of `Boundary/BicollarSide.lean` (`collarPiece`,
   `collarChart`, their `spec`, `apply`, `symm_apply`, source and target lemmas), with the sphere and `sphereBicollar φ r` in place of `N`
   and `b`. Make one version: the collar half of `BicollarSide.lean` does not use the charts of the ambient manifold, so state it
   without them, make it importable, and use it here with `N := sphere 0 1`, `b := sphereBicollar φ r`, `C := ballExterior φ r`.
   Also generalize `isLocalDiffeomorph_sphereBicollar` in `BallExterior.lean` to any target model and use it, and the openness
   lemma there. Keep the edit of `BallExterior.lean` as small as possible: TauCeti#70405 (head 50a4fbd34c) edits that file too; check
   with `git merge-tree` that the two merge without a conflict. This only shares what exists: no new collar or gluing result.

### B. Pushed by Claude; do not change these branches, adapt `programme` when convenient

- TauCeti#70397 (MC §3.1.1, head a856fde504, on top of your r1): files `Localization/Homotopy/Colimits.lean` and `DerivedColimits.lean`;
  `constLocalizerMorphism`; `corepresentableBy`, `representableBy`; `homotopyColimitObjHomEquiv` and `homotopyLimitObjHomEquiv` are now
  `uniqObjHomEquiv` and `uniqHomObjEquiv`; `isIso_map_precompose` is `isIso_map_of_precompose_eq_extend` and assumes `[IsIso (LJ.map τ)]`;
  invariance also for maps that only become invertible (`..._iff_of_isIso`).
- TauCeti#70403 (WFS §4.1.1, head f4f4790738): `llp_rlp_inverseImage_llp`, `rlp_llp_inverseImage_rlp` for any class `T`, and
  `isWeakFactorizationSystem_inverseImage_llp`; the `..._inverseImage_of_wfs` lemmas are gone.
- TauCeti#70404 (GT1.3.1.02, head 1d65e9a7f1): merged with main, where TauCeti#21525 has the comparison of critical points on the
  interior. `mem_criticalPoints_interior_iff` is now `criticalPoints_comp_subtypeVal_interior` (an equality of sets),
  `isManifoldNondegenerateCriticalPoint_interior_iff` is `isManifoldNondegenerateCriticalPoint_comp_subtypeVal_interior_iff`.

### C. Rules 66-70, from these reviews

66. A functor between localizations that is induced by a functor upstairs comes from a `LocalizerMorphism`.
67. An object with a universal property on Hom sets gives a `CorepresentableBy` or `RepresentableBy`; uniqueness is `uniqueUpToIso`.
68. Before proving a statement for a pair `(L, R)`, ask whether it holds for `T.llp` or `T.rlp` with any `T`; state that, derive the pair.
69. A pull request contains only what the target named in it uses. Preparation for a later target goes with that target.
70. Private lemmas are looked at too: a file that repeats another file's private lemmas in a special case is sent back.

## 2026-12-26 (seventh note): #70405 is done; two repairs pushed; rule 65

- `pr/sub-inserter-accessible-r1` and `pr/sub-accessible-wfs-r1` are pushed to TauCeti#71118 and TauCeti#71090. Good work on both.
- Item A.5 of the fifth note (`pr/sub-ball-exterior-r1`, TauCeti#70405) is DONE by Claude: head 50a4fbd34c. Do not make that branch.
  `euclideanOpenBallEmbedding` and `closedUnitBallToOpenBall` no longer exist; use `SmoothEmbedding.ofOpens` and `Set.inclusion`.
- After the two running repairs (TauCeti#70397, #70406): AL §3.2.1, then AL §3.2.2, as in the fifth note, B.
- Rule 65. Tau Ceti's build refuses numeric projections (`x.1`, `x.2`) on structures such as `Functor.Elements`; write `x.obj`, `x.val`.
  The build of TauCeti#70399 failed on this alone. Build changed modules with warnings as errors on the current pin to see it.
- In a private lemma, a hypothesis that is only there for a trivial case (such as `[Nonempty ι]` when the empty case is the identity)
  is reported in Q3 with that reason, not as unknown.

## 2026-12-26 (sixth note): the definition of an algebraic weak factorization system is submitted

TauCeti#71531 (branch `pr/sub-algebraic-wfs`, head e12c5cd591) is your `MorphismProperty/Algebraic.lean`, cleaned up. Do not change the
branch. The structure `AlgebraicWFS` is the same. Gone: `AlgebraicWFS.lFun`, `rFun`, `Z`, `i`, `p`, `copoint`, `point` and their `_eq`
lemmas; write `A.fact.lFun` and so on. New: `δ_app_left`, `μ_app_right`. `IsAccessible` is a structure with fields
`isLocallyPresentable` and `isAccessible_Z`. Adapt `AlgebraicUnderlying.lean` when convenient: it is the next one, after TauCeti#70400
is merged. The old §5.1.3 and §5.1.4 stay as they are; start nothing else in that roadmap.

## 2026-12-26 (fifth note): four review fixes, then AL §3.2.1 and §3.2.2; MC §5.1.3 and §6.1.3 read

MC §5.1.3 (strict images) and MC §6.1.3 match the roadmap: both count as proved. Good work. Leave MC §4.2.3 where it is: do not
start another run on it. Claude looks at the stabilization step and writes here.

### A. Four review fixes (first; they can run next to B)

For each a NEW branch, from the head of the listed branch with newest upstream main merged in. Do not change the listed branches.
Then build of the changed modules, lint and axiom check on the exact head, Q1-Q5 redone, results in SUBMISSIONS.md, refresh the
bundle after EACH branch (Claude looks every two hours). The full findings are on the pull requests; read them there. Claude has
read them all: they are right, except where the list below says otherwise.

1. **`pr/sub-inserter-accessible-r1`** (TauCeti#71118, from bb61ae844d). All findings right. Files become
   `Inserter/Accessible/Basic.lean` and `Inserter/Accessible/Limits.lean`; the three smallness instances go to `Inserter/Small.lean`.
   Credit Joël Riou's `Mathlib/CategoryTheory/Presentable/Comma.lean` in both files. `exists_underlying_lift` is deleted (empty
   family of `exists_family_maps`). The two final theorems become instances. Q3 has three gaps: `[Nonempty ι]`, accessibility of `K`
   and of `L`, and `[LocallySmall L]` in the density lemma.
2. **`pr/sub-accessible-wfs-r1`** (TauCeti#71090, from dcef8612ee). All findings right. The largest saving: prove
   `isCardinalAccessible_of_isColimit` from Mathlib's closure of `preservesColimitsOfShape` under colimits, and delete the four
   interchange declarations and the hypothesis `HasCardinalFilteredColimits E κ`. Sources, checked by Claude: Rosický,
   *Accessible model categories*, arXiv:1503.05010, Def. 4.1 and Rem. 4.2 (2); Garner-Kędziorek-Riehl, arXiv:1802.09889, the
   definition of an accessible weak factorization system in section 2. Compare HTT, Prop. A.1.2.5 with the statement before citing it.
3. **`pr/sub-homotopy-colimits-r1`** (TauCeti#70397, from 60f84620bd). Right: the unused derived-functor hypothesis, universes of `J`,
   names, moves, no roadmap labels in files, the missing limit-side statements. For the limit side prefer one passage to the opposite
   category over a copied proof. `@[simp]` only where the left side is in simp normal form and the linter agrees; say in QUALITY.md
   which lemmas were left out and why. Source: Cisinski, *Higher Categories and Homotopical Algebra*, Def. 2.3.20 and 2.3.14.
4. **`pr/sub-ball-exterior-boundary-sum-r1`** (TauCeti#70406, from d79b732660). Right, except: do NOT move
   `Boundary/BallExterior.lean`, since TauCeti#70405 (open) edits it; only the new file moves, to `Boundary/BallExterior/BoundarySum.lean`.
   Add the public theorem that the inclusion of the exterior is smooth. The hypothesis of a nonempty boundary stays only in
   `nonempty_boundary`. Nothing about collars beyond what is on main.
5. (Added 16:35 UTC.) **`pr/sub-ball-exterior-r1`** (TauCeti#70405, from 830d94306a). One rubric so far, three findings, all right:
   delete `euclideanOpenBallEmbedding` (it is `SmoothEmbedding.ofOpens`); replace `closedUnitBallToOpenBall` and its two lemmas by
   `Set.inclusion`, with `Set.range_comp` and `Set.range_inclusion` for `imageClosedUnitBall_eq_range`; prove
   `isBicollar_boundedRadialBicollar` with `IsBicollar.isOpenEmbedding_comp`. The same kind of wrapper may occur elsewhere in the file:
   remove those too, the other rubrics come after this one.

### B. Next targets

- **AL §3.2.1**: the hold is lifted. TauCeti#67569 is approved and in the merge queue. Build on its branch until it is on main, do not
  reprove its contents; what is left is base change, and the forgetful functors of (co)pointed (co)algebras. Then **AL §3.2.2**
  (TauCeti#67588 is merged). These open AL §5.1.3, §6.2.1 and most of the remaining rows.
- When AL §3.2.2 is done, take the rows it opens, in the order of QUEUE.md.
- Still not to be started: everything marked "off limits (Luuk)", the rows moved to the new roadmap (fourth note, C), Part
  ReedyCategories.

### C. Rules 59-64, from these reviews

59. Mathlib states many closure properties through `ObjectProperty` and `MorphismProperty`: before proving that a kind of functor is
    closed under colimits, search there. Write `W.objectPropertyArrow`, not the lambda `fun f ↦ W f.hom`.
60. A definition by a proposition has an `_iff` lemma instead of an `@[expose]`d body.
61. No global instance whose universe or index occurs only in the hypotheses; make it a local instance.
62. In names the predicate comes first (`isAccessible_proj`), and the outer function before its argument (`whiskerLeft_lift_τ`).
63. A docstring says "nonempty" whenever the statement needs it, and never "the hypotheses of X" if there is one more.
64. An unused hypothesis starting with `_` is removed, not kept because the roadmap mentions it.

## 2026-12-26 (fourth note): five pull requests updated; rules 53-58; WFS Layer 5 moved to another roadmap

### A. Pushed

- `pr/sub-projective-spans-r1` (908d6428e5) is now TauCeti#70398, `pr/sub-morse-triad-r1` (0b4c775a26) is TauCeti#70404. Both good.
  Do not change them.
- Rewritten by Claude after review; adapt `programme` when convenient:
  - TauCeti#70402 (AL 1.1.3, head f199c36fb7): `Pi.componentCocone` and `Pi.isColimitCoconeOfComponents` are gone. Use
    `(Pi.eval C i).mapCocone c` and `Limits.Cocone.isColimitOfPiEval`; new instance `Pi.preservesColimitsOfSize_eval`; for two
    categories `Limits.Cocone.isColimitOfProd`. `isCardinalPresentable_pi_of_forall` and `isCardinalAccessible_pi` no longer need
    filtered colimits in the components. The binary versions no longer take `Cardinal.aleph0 <= k`; `C`, `D` and `k` are explicit
    in `isCardinalAccessibleCategory_prod`.
  - TauCeti#70400 (AL 1.2.1, 1.2.2, 5.1.1, 5.1.2, head 5a134a36e7): `Presentable/Equifier.lean` is now
    `ObjectProperty/Equifier.lean`, `Presentable/AlgebraEquifiers.lean` is `Inserter/Equifier.lean`. The eight lemmas
    `..._unit_app_f`, `..._counit_app_hom` are gone. New: closure instances for `jointEquifier`.
  - TauCeti#70401 (MC 1.1.4, 2.3.2, head 825ecfdbce): new `ModelCategory/Homotopy.lean` with
    `weakEquivalence_of_leftHomotopyRel_id` and `LeftHomotopyRel.exists_section`. `ModelCategory.weakEquivalence_of` is now
    `weakEquivalences_le_of_cofibrations_eq_of_fibrantObjects_le`, with an inclusion of fibrant objects; `fibrations_eq` takes
    equal trivial cofibrations; new `eq_of_cofibrations_eq_of_weakEquivalences_eq`.

### B. Rules 53-58, from these reviews

53. Before writing a natural transformation with a naturality proof, try to compose existing ones by whiskering (here Mathlib's
    `Inserter.τ` with the unit, counit or multiplication).
54. The version of a notion for a family has the same closure instances as the version for one pair.
55. A comparison of two structures is proved in one direction under an inclusion; the equality applies it twice. A lemma about one
    object assumes something about that object, not about all objects.
56. Extensionality of a structure is a lemma of its own, not part of the proof of a uniqueness theorem.
57. The name of a transfer lemma contains its hypotheses (`..._of_cofibrations_eq`). No name that repeats a Mathlib name with
    another meaning in a smaller namespace (`ModelCategory.isCofibrant_iff`), and none ending in `_of`.
58. A one-directional step of a proof is private when the final statement contains it.

### C. WFS Layer 5 has moved

Since 2026-12-25 (TauCetiRoadmap#7683) Layer 5 of WeakFactorizationSystems belongs to the roadmap AlgebraicWeakFactorizationSystems:
the old §5.1.1, §5.1.2, §5.2.1 are now its §2.1.2, §2.1.3, §2.1.4, with the same definitions; the old §5.1.3 corresponds to §3.1.2
and the old §5.1.4 to §3.2.2, whose statements have changed and must be compared. Keep what is proved. Mark the open rows §5.2.2,
§5.2.3, §5.3.1, §5.3.2 "moved, wait for Luuk" and do not start them; start nothing else from the new roadmap.

## 2026-12-26 (third note): fix two reviewed pull requests; two others rewritten; rules 43-52; MC §5.1.3 to be restated

### A. Two review fixes for you, before new proofs (they can run next to MC §4.2.3)

Make a NEW branch for each, starting from the head of the listed branch, with newest upstream main merged in. Do not
change the listed branches. Then build of the changed modules, lint and axiom check on the exact head, results in
SUBMISSIONS.md, and refresh the bundle. Claude pushes them to the pull requests. The full findings are on the pull requests.

**`pr/sub-projective-spans-r1`** (TauCeti#70398, MC §3.2.1). All findings are right. Do:
1. New `CategoryTheory/MorphismProperty/FunctorCategory.lean`, namespace `CategoryTheory.MorphismProperty`: the nine closure
   instances for `W.arrow` and `W.functorCategory J`. Remove the unused import of Mathlib's `FunctorCategory` in Arrow.lean.
2. Squares: delete `CommutativeSquare` and `ModelCategory.square`. Put the structure on Mathlib's `CategoryTheory.Square C`
   through `Square.arrowArrowEquivalence` with `ModelCategory.transport`; lemmas in terms of `φ.τ₁`, ..., `φ.τ₄`. Add the
   criteria for cofibrations and cofibrant squares.
3. Spans: state every leg-dependent result once, for a morphism `f : i ⟶ j` of the index category (`legArrow f φ`), and
   specialize to the two legs. Single-use steps are private.
4. `trivialCofibrations_span_eq_*` follows from the arrow statement applied to both legs. `hasLiftingProperty_of_arrow*` uses
   `ArrowLatchingData.exists_lift`; `arrowRelative_iff` uses `arrowRelative_iff_data`; the map of latching objects is
   `pushout.map`; maps between initial objects use `isIso_of_isInitial`.
5. Rename: `arrowRelative` to `arrowLatching`, `spanRelative` to `spanLatching` (Mathlib's `MorphismProperty.relative` is
   something else), in namespace `CategoryTheory.MorphismProperty`; `inl_arrowLatchingMap` for `pushout.inl ≫ ...`, and
   likewise for `inr`; `ArrowLatchingData.ofHasPushout` for `canonical`.
6. The instances on diagram categories (classes of maps and `ModelCategory`) become `scoped` in `HomotopicalAlgebra.Projective`.
   One reviewer asks for explicit terms instead; scoped instances answer both.
7. Weakest hypotheses: factorizations need only `[HasPushouts C] [HasFactorization I J]`; the levelwise lemmas need only the
   class of maps in question; the lemmas on initial spans need only `[HasInitial C]`.
8. Add `isCofibrant_arrow_iff`, and that a projective cofibration is a levelwise cofibration (arrows and spans).
   `@[simp]` on the characterizations. Plain `public section`, `@[expose]` only where unfolding is needed; `obj`/`map` lemmas
   for the functors.
9. Docstrings: the central component of a cofibration of spans is a COFIBRATION (not "cofibrant"); a docstring for every
   main characterization; Cisinski, *Higher Categories and Homotopical Algebra*, Prop. 2.3.11, Prop. 2.3.12, Rem. 2.3.24 as
   references in the files. No bare `change`: use the `_def` lemmas.

**`pr/sub-morse-triad-r1`** (TauCeti#70404, GT1.3.1.02). All findings are right, but two contradict each other. Do:
1. One theorem `exists_isTriadFunction_isExcellent`: delete the `_of_isClosed` copy, the case split on empty boundary, the
   empty-boundary theorem, `..._and_finite` and `isTriadFunction_and_isExcellent_Icc`.
2. `exists_isTriadFunction_of_isClosed`: `[SigmaCompactSpace W]` instead of `[CompactSpace W]` if the proof allows it. Then keep the
   direct proof of the endpoint fibres (the other reviewer's shortcut `isTriadFunction_iff_mapsTo_criticalPoints_Ioo` needs
   compactness), and say so in a comment. If the proof does not allow it, keep compactness and use the shortcut.
3. `isTriadFunction_of_eqOn_boundary_of_mem_Ioo` and `IsTriadFunction.mem_Ioo_of_mem_interior`: public, in `Morse/Triad/Basic.lean`.
4. Drop `interiorExtendSub`. One lemma in `Boundary/Interior.lean`: for `h` smooth on the interior with
   `tsupport (Subtype.val.extend h 0)` inside the interior, `Subtype.val.extend h 0` is smooth. Delete the wrapper
   `contMDiffAt_comp_subtypeVal_interior_iff`.
5. Smoothness of `f` only on the interior in `isMorse_comp_subtypeVal_interior_iff`; differentiability instead of smoothness in
   the two lemmas on critical points of `boundaryHeight`.
6. `exists_isTriadFunction_isMorseOn_interior`: add to the conclusion that the support of `f - f₀` lies in the interior, so
   that the docstring is true.
7. Evaluation lemmas for `boundaryHeight` and `triadInterpolation`; no undocumented `change`.
8. Docstrings: no roadmap labels, no "landed", no proof narration. Reference: Hirsch, *Differential Topology*, Ch. 6, §1.
Collars and gluing stay off limits: use what is upstream, prove nothing new there.

### B. Rewritten by Claude; adapt `programme` when convenient

- WFS §4.1.1 (TauCeti#70403, head f708a67722): `Lifted.lean` and `RightLifted.lean` are gone. Use `L.inverseImage V` and
  `Adjunction.llp_strictMap`, `llp_map` (LiftingProperty.lean), `Adjunction.rlp_llp_inverseImage_of_wfs`,
  `llp_rlp_inverseImage_of_wfs`, `isWeakFactorizationSystem_inverseImage_rlp`, `isWeakFactorizationSystem_llp_inverseImage`
  (WeakFactorizationSystem.lean).
- MC §4.3.1 (TauCeti#70399, head 81bf53ebeb): 1813 lines became 214. Finite categories are images of finite 2-truncated
  simplicial sets under the left adjoint of the nerve. Kept: `Cat.isFinitelyPresentable_of_finCategory`. Gone:
  `FilteredColimitModel`, `TotalArrows`, `arrowCat`, `walkingIsoCat` and the other abbreviations; instance search works on
  `Cat.of (ULiftHom (ULift ...))` directly. New: `Presheaf.isFinitelyPresentable_of_finite`.
- `pr/sub-filtered-generation` is submitted as TauCeti#71247. Do not change it.

### C. Rules 43-51

43. No definition or abbreviation that renames a Mathlib construction (`leftLifted` = `inverseImage`). No own type for a category
    Mathlib has (`CommutativeSquare` = `Square`).
44. Before building an explicit model of a colimit or limit, look for a functor on main that already computes it (here: the
    nerve preserves filtered colimits).
45. Left and right versions of a proof with the names exchanged: prove it once for a general leg, or by duality.
46. The mathematical source named in the pull request is also a reference in the module docstring.
47. A model structure on a category that carries several is a `scoped` instance.
48. No roadmap labels and no status words ("landed") in the files.
49. `pushout.inl ≫ f = ...` is named `inl_f`.
50. A lemma that mirrors one on main goes next to it, with the mirrored name.
51. A Q3 counterexample satisfies all OTHER hypotheses. Two in the last report did not: a coproduct is not a filtered colimit,
    and `ω` is `κ`-presentable for the uncountable `κ` in question (take `ω₁` and `κ = ℵ₁`).

### D. Startable now

MC §4.2.3 goes on. MC §6.1.3 can start after the correction in E.

### E. MC §5.1.3 must be restated before anything uses it (MC §6.1.3 waits for this)

The statements in `InducedGenerators.lean` are correct but nearly empty, so §5.1.3 goes back to "in progress".
`I.map F` is closed under isomorphism. In a category such as sets it is a proper class, so `(I.map F).IsSmall.{w}` fails
for the usual `w`. `exists_combinatorialModel_rightInduced` escapes by assuming `IsLocallyPresentable.{max w uC} C` with
`C : Type uC`: then `C` is small in the universe in which it has all colimits, and such a category is a preorder (Freyd). The
two criteria have the same defect, since `HasSmallObjectArgument.{w'} (I.map F)` also contains smallness of `I.map F`.

Restate everything with the STRICT image, which is small by `isSmall_strictMap`:
- generators `I.strictMap F`, `J.strictMap F`, in the universe `w` of `M`; right lifting classes by `Adjunction.rlp_strictMap`
  (the same as for `map F`, by `rlp_map`, so `.rlp.llp` does not change);
- combinatorial clause: `[IsLocallyPresentable.{w} C]` and conclusion `IsCombinatorialModel.{w} ... (I.strictMap F) (J.strictMap F)`;
- second clause: `[HasSmallObjectArgument.{w} (I.strictMap F)] [HasSmallObjectArgument.{w} (J.strictMap F)]`.
Delete `isSmall_of_isLocallyPresentable_max` and `isSmall_of_small_arrow`. The roadmap writes `I.map F`; say in the docstring why the
strict image is meant. In §6.1.3 the generators `D(d, −) · i` are a small family in the same way: use `ofHoms`.

52. After proving a statement with universe parameters, instantiate it at a large category (sets, simplicial sets, `Cat`) in the
    usual universes. If the hypotheses cannot be met there, the statement is wrong, even if it is proved.

In MC §5.2.2, `pathObject_acyclicity_aux` is private but stronger than the public `pathObject_acyclicity`, whose two
factorization hypotheses and finite colimits are not needed: make the stronger one the public theorem.

## 2026-12-26 (second note): review rules 38-42, and what is submitted

Submitted today: MC §4.2.1 (TauCeti#71089, head 9c4727e014) and WFS §2.1.3, §2.1.4, §3.2.1, §3.2.2 (TauCeti#71090,
head dcef8612ee). Do not change these two branches.

38. Before writing a helper construction, also a private one, search Tau Ceti for the same construction in another
    folder, private or for a special index type. If it exists, generalize and share it in a neutral file. (TauCeti#69363:
    our one-step chain copied `attachStageFunctor`; both are now `ComposableArrows.stepFunctor`.)
39. A constructor such as `lift` has its computation rules as simp lemmas, not only its uniqueness rule. An equivalence of
    categories has simp lemmas for the components of its unit and counit when these are identities. (TauCeti#69362)
40. A lemma goes in the file of the notion in its statement, when that file exists: a lemma about weak factorization
    systems in `WeakFactorizationSystem.lean`, not in `LiftingProperty.lean`. (TauCeti#63040)
41. Weakest structure holds for helper files too: statements on cofibrant or fibrant objects need only the class of maps, the
    initial or terminal object, and `RespectsIso`, not `ModelCategory`. (TauCeti#68591)
42. Q3 covers every new declaration, private lemmas and instances included; try to remove `SuccOrder`, `OrderBot` and
    well-order arguments from lemmas that do not mention successors. Give no line counts in Q5. (TauCeti#69363, #68591)

## 2026-12-26: upstream now has WFS §2.1.1, §2.1.2 and §4.2.4; next submission branches

Main 6b499472c3 contains TauCetiProject/TauCeti#20726: small sets in a locally presentable category admit the small
object argument (`CategoryTheory/SmallObject/LocallyPresentable.lean`), `isWeakFactorizationSystem_llp_rlp` is now an
instance, and `Adjunction.isWeakFactorizationSystem_llp_rlp_inverseImage` is WFS §4.2.4. So #66097 blocks nothing any
more, and WFS §4.2.4 is taken upstream: do not submit it.

1. Merge upstream main into `programme`. Delete the local copies `Presentable/SmallObjectArgument.lean` and
   `SmallObject/WeakFactorizationSystem.lean`; use the upstream declarations instead.
2. New branch `pr/sub-accessible-wfs` from newest main: WFS §2.1.3, §2.1.4, §3.2.1, §3.2.2, that is
   `SmallObject/AccessibleFactorization.lean`, `MorphismProperty/Accessible.lean` and the parts of
   `Presentable/AccessibleColimits.lean` they use (about 1,000 lines). No Consumer or Checks file. Apply rules 15-37.
   Write the Q1-Q5 lines, with a counterexample for each hypothesis that is kept.
3. `pr/sub-solution-set-condition`, head 9c4727e014 (on the fork, made by Claude from your file: definition exposed,
   the two restating lemmas and the example removed). Do not change it. Run the build of its one module, lint and the
   axiom check on this exact head and record the result in SUBMISSIONS.md.
4. AL §2.1.3 and §2.1.4 (inserters): make no submission branch for now. Mathlib has open pull requests with the same
   results (leanprover-community/mathlib4#45982, #45983). Luuk decides.
5. MC §5.1.1 and MC §4.2.4 do not need MC §4.2.3. The roadmap's needs are, for §5.1.1: `ModelCategory.mk'`, WFS §1.1.3
   (TauCetiProject/TauCeti#66093, about to merge) and WFS §4.1.1 (yours); for §4.2.4: MC §4.2.1, §4.2.2, §3.3.1 and
   WFS §2.1.2. QUEUE.md puts both after §4.2.3 only because of the roadmap order. Start §5.1.1 now, next to
   §4.2.3, then §4.2.4: §5.1.1 opens §5.1.3 and §5.2.2.

## 2026-12-25 (third note): review rules 35-37

35. A definition or equivalence that does not mention the topic of the file is not `private` there:
    make it public in its natural file, with simp lemmas for its values on objects and morphisms
    (TauCetiProject/TauCeti#68591: the equivalences between cofibrant objects of `Cᵒᵖ` and the
    opposite of the fibrant objects of `C`, now in `ModelCategory/Opposite.lean`).
36. An `iff` lemma about a property used as a class (`IsCofibrant`, `IsFibrant`, ...) comes with the
    instances it gives, in both directions.
37. No line over 100 characters, comments and docstrings included: CI checks this separately from
    the Lean linters.

## 2026-12-25 (second note): review rules 25-34, from the first reviews of seven pull requests

Add these to RULES.md and apply them to every submission branch not yet listed. Do not change the eleven branches
already listed.

- 25: before writing a proof step, search the files you import for it. Both proofs of #69361 repeated Mathlib's
  `map_surjective_of_isLocalization`; #69363 repeated an instance of `Limits/Preserves/Shapes/Preorder.lean`.
- 26: no second public name for something that exists, such as `toPair` for the forward map of an equivalence, or a
  second `Reflective` structure on a functor that has one. A construction used in one proof stays inside that proof.
- 27: if a lemma generalizes one on main, move the general lemma to the earlier file and derive the old one from it.
- 28: assume what the proof uses: coproducts of one shape, not of all shapes. State the version for one shape publicly
  and derive the general one.
- 29: a universal property of a category is an equivalence of categories, not only a bijection on objects.
- 30: a general lemma goes to the file of its subject, also when it is private or used once.
- 31: a module docstring states the results with ALL hypotheses and what they are for; an outline of the proof is a
  comment. A docstring says what an object is or what a functor does, not how it is proved.
- 32: `@[expose]` only where a statement needs the body. Other definitions get lemmas for their components, by `(rfl)`.
- 33: projection lemmas come before the constructions that use them. A definitional unfolding is stated once, as a
  lemma or a named isomorphism, or has a comment saying why `simp` or `rw` cannot reach the goal. Two branches with the
  same argument become one lemma.
- 34: Q3 covers private lemmas and hypotheses such as `hf : forall i, K (f i)`. If one hypothesis has neither a
  counterexample nor a reason, the line begins with `declined` and names it. "Needed to state" is only for data in the
  statement.

Also from 24 December (not written here before): credit the Mathlib file a proof is modelled on; no instance that
instance search already finds; repeated blocks in dual instances become one lemma.

Two things seen in listed branches, to repair only when a review asks: `Cardinal.aleph0 <= k` beside
`[Fact k.IsRegular]` in `Presentable/Pi.lean` follows from regularity; `_hX` in `BallExteriorBoundarySum.lean` is unused.

`Adjunction.isLeftQuillen` no longer exists in #63040: use `IsQuillen.isLeftQuillen adj`. `pr/sub-pushout-product` is not
submitted: WFS 1.2.1 is covered by the merged TauCeti#66095.

## 2026-12-25: submit the backlog (Luuk's decision; comes before new proofs)

About 70 targets are proved and only one is merged. From now on up to 20 pull requests a day may be opened. Preparing branches comes BEFORE new targets for the coordinator; a proof run may continue beside it if disk allows.

**No full verifier any more.** For a submission branch this is enough: build of the changed modules, lint against the exact base, axiom check, all on the exact head, on an upstream main of the last two days. Record these three results in SUBMISSIONS.md. Tau Ceti's own CI does the full build. This replaces the full-receipt rule and the 75 GB rule for submission branches.

**What a branch is.** `pr/sub-<name>` from newest upstream main, with one roadmap section (or a few that belong together) and every file it needs that is not on upstream main. At most 3000 added lines, new files at most 1250 lines, only `TauCeti/`. Leave out every `*Consumer.lean`, `*Checks.lean` and `Examples/` file and every anonymous `example`. Two branches must not contain the same new file: if two sections share a file, the first branch carries it and the second waits for the merge.

**First batch, in this order** (import only what is upstream, computed from `programme` against main 42c2323517):
1. `Localization/HomotopyColimits.lean` with `HomotopyDerivedColimits.lean` (MC 3.1.1 and what belongs to it).
2. `ModelCategory/Projective/{Arrow,Span,Square}.lean` (MC 3.2.1).
3. `Category/Cat/*` (MC 4.3.1), six files, 1820 lines.
4. `Endofunctor/Pointed.lean`, `Inserter/Algebra.lean`, `Presentable/{Equifier,AlgebraEquifiers}.lean` (AL 1.2.1, 1.2.2, 5.1.1, 5.1.2).
5. `Localization.lean` with `ModelStructureUniqueness.lean` (MC 1.1.4, 2.3.2).
6. `LiftingProperties/PushoutProduct.lean`: only what the merged TauCeti#66095 does not contain.
7. `Manifold/Morse/Interior.lean` with `Morse/Triad/Existence.lean` (GT1.3.1.02).
8. The ball exterior files, one branch (GT1.2.01-04), and `BallExteriorBoundarySum.lean` as a second (GT1.2.08).
9. `Presentable/Pi.lean` (AL 1.1.3), without what Mathlib's `Limits/Pi.lean` has, together with what is not a wrapper in `OrdinalChains.lean`.
10. `MorphismProperty/{Lifted,RightLifted}.lean` (WFS 4.1.1).

Claude takes these from the backup himself; do not redo them: `HomotopyExtension.lean`, `Inserter/UniversalProperty.lean`, `Inserter/Accessible.lean`, `CoproductSaturation.lean`, `SolutionSetCondition.lean`, `Factorization.lean`, and AL 7.1.3 from your r3 branch.

**What waits, and for what.** Everything that imports `ModelCategory/Quillen.lean` waits for TauCeti#63040. Everything that imports `SmallObjectArgument.lean` waits for TauCeti#66097. When one of these merges, make the next batch at once.

**With each branch** write in SUBMISSIONS.md: head, base, files, added lines, roadmap labels, the three checks, a description in words of two or three sentences, and the Quality pass block Q1-Q5 of `.github/pull_request_template.md`. For Q3: every hypothesis with a counterexample, or "needed to state". Apply review rules 1-24 before listing. Refresh the bundle after EVERY branch, so that Claude can collect it.

## 2026-12-24 (second note)

1. **Two items of the first note of 2026-12-24 are still open** (17:15): `pr/accessibility-completeness-r3` (item 2)
   and rules 22-24 in RULES.md (item 3). Do them after the verdict on MC §3.3.2, before or beside MC §3.3.3; the
   branch is the next pull request. A full verifier needs 75 GB free and there are about 19 GB, so first delete
   build outputs of worktrees whose results are accepted and backed up (sources and commits stay). If 75 GB cannot
   be reached, make the branch with named build, lint and axiom check, and write in SUBMISSIONS.md that there is no
   full receipt.
2. **MC §3.2.6 (diagrams on a well-ordered set `T`): how to finish from Direction B (19f8f97619).** Proof in words,
   not formalized; check it before use. Notation: `L_t X` is the colimit of `X s` over `s < t`; for `f : X ⟶ Y` the
   relative latching map at `t` is `X_t ⊔_{L_t X} L_t Y ⟶ Y_t`. Cofibrations are the maps all of whose relative
   latching maps are cofibrations; weak equivalences and fibrations are levelwise.
   a. *One lifting lemma.* If the relative latching maps of `f` have the left lifting property against all `p_t`,
      then `f` has it against `p` (induction on `t`). State it for every well-ordered set, the empty one included.
   b. *Colimits without transfinite composition.* Suppose the relative latching maps of `f` are trivial
      cofibrations. For a fibration `p : E ⟶ B` of `C`, a lift of `colim f` against `p` is, by `colim ⊣ const`, a lift
      of `f` against `const p`, which exists by (a). So `colim f` is a trivial cofibration. The same with
      cofibrations and trivial fibrations.
   c. Apply (b) to the restriction of `f` to `{s | s < t}`, which has the same relative latching maps: `L_t f` is a
      trivial cofibration. `f_t` is a pushout of `L_t f` followed by the relative latching map, so it is one too.
   d. *Converse.* Let `f` be a cofibration and a levelwise weak equivalence. By strong induction the relative
      latching maps at all `s < t` are trivial, so `L_t f` is a trivial cofibration by (b), so is its pushout
      `X_t ⟶ X_t ⊔_{L_t X} L_t Y`, and two out of three makes the relative latching map at `t` trivial.
      So trivial cofibrations = maps whose relative latching maps are trivial cofibrations.
   e. *Factorization.* By recursion on `t`, factor `X_t ⊔_{L_t X} L_t E ⟶ Y_t` in `C` and call the middle object
      `E_t`. With (a) and (d) this gives both factorizations and both lifting axioms. Limits, colimits, two out of
      three and retracts are levelwise, except retracts of cofibrations: the relative latching map of a retract is a
      retract of the relative latching map. Then `ModelCategory.mk'`.
   f. *Cofibrant objects.* For `X` initial, `L_t X` and `X_t` are initial, so the relative latching map of
      `∅ ⟶ Y` is `L_t Y ⟶ Y_t` up to isomorphism.
   g. *Colimits of weak equivalences.* `const` preserves fibrations and trivial fibrations, so `colim ⊣ const` is a
      Quillen adjunction, and Brown's lemma (a left Quillen functor preserves weak equivalences between cofibrant
      objects) is the last claim. No separate induction.
   Suggested order: (a), (b), (d) with statements fixed first, then (e), then the instance, then (f), (g). Take it
   again after MC §3.3.3, §3.3.4 and §3.3.5.
3. **Claim #7256** now also covers MC §3.3.5 and §3.3.4. Nobody else has them; TauCetiProject/TauCeti#66083 is about
   simplicial sets only.

## 2026-12-24

1. **pr/bifibrant-derivability-r2 is open** as TauCetiProject/TauCeti#68591 (MC §1.2.2). Do not change that branch.
2. **pr/accessibility-completeness-r2 (AL §7.1.3) is not submitted.** Please make a new branch
   `pr/accessibility-completeness-r3` from the newest upstream main, with these changes, a full receipt for its
   head, a listing in SUBMISSIONS.md and a place in the backup bundle:
   a. `Presheaf.reflectiveRestrictedShrinkYonedaOfHasLimits`: drop `κ` and the presentability of the `F.obj a`.
      In an accessible category they hold for some `κ`: Mathlib's `ObjectProperty.le_isCardinalPresentable`
      (Presentable/LocallyPresentable.lean), applied to the objects `F.obj a`.
   b. In its proof use Tau Ceti's `Functor.isRightAdjoint_iff_isAccessible_and_preservesLimits`
      (Presentable/AdjointFunctorTheorems.lean, on main) instead of repeating its solution-set argument.
      Mathlib has the instance that presheaves on a small category are locally presentable.
   c. Q3 needs counterexamples, not `declined`. These work (checked by hand, not formalized), with "small" = `w`-small:
      - accessibility in the three completeness theorems: the ordered class of small ordinals has small colimits
        (suprema) but no terminal object; its opposite has small limits but no initial object;
      - completeness, resp. cocompleteness: the discrete category on two objects is accessible and has neither;
      - presentability in `isCardinalAccessible_restrictedShrinkYoneda`: one object `X` of `Type w` that is not
        `κ`-presentable; the functor is then `Hom(X, -)`;
      - `F.IsDense` in the reflector: `A` empty, `C = Type w`; completeness there: `C = A` discrete on two objects.
      - Accessibility in the reflector: begin the Q3 line with `declined` for this one. By weak Vopěnka's
        principle, limit-closed full subcategories of locally presentable categories are reflective, so a
        counterexample in ZFC is not to be expected.
   d. The section IS in claim #7256; remove "outside #7256".
3. **Rules 22-24 for RULES.md** (22 and 23 from round 4 of #63040, 24 from Claude's reading of last night's files):
   - 22: an implication between two dual classes is filed under the class of its HYPOTHESIS:
     `IsLeftQuillen.op : [IsLeftQuillen F] → IsRightQuillen F.op`.
   - 23: after weakening a definition, run Q3 again on every result that uses it. A hypothesis that was "needed to
     state" the result may no longer be; then weaken it to exactly what the proof uses, or give a counterexample.
   - 24: no instance argument implied by another one. `[ModelCategory C]` gives finite limits and colimits
     (`cm1a`, `cm1b` are instances), so `[HasColimitsOfShape WalkingSpan C]` beside it is redundant. It occurs
     throughout HomotopyCocartesianPushout.lean, HomotopyCocartesianPasting.lean and CofibrantSpanGluing.lean.
     Fix it when their submission branches are made, not before; do not use it in MC §3.2.7 and §3.3.2.
4. **Quillen.lean changed upstream-side**: #63040 is now at 93cba0dbf5. The three lemmas comparing `F` and `G`
   assume weak factorization systems instead of model structures, and the two `op` instances swapped names. When you
   next merge, take this version.
5. **Claim #7256** now also covers MC §3.2.7 and §3.3.2.

## 2026-12-23 (fourth note)

1. **Part ReedyCategories belongs to fNeugebauer** (TauCetiRoadmap#8241). Do not work on any target of that
   part, including the ones #8241 does not list. The other targets in #7256 stay ours.
2. His open pull requests stay his: #66093, #66095, #66097, #67569 (most of AL §3.2.1) and #67588 (strict
   pullback of categories). Left for us, last in the order and on top of his results once merged: base change
   of isofibrations and the forgetful functors for pointed and copointed endofunctors (AL §3.2.1), and AL §3.2.2.
3. ReedyCategories uses our MC §1.1.1, §2.1.1, §2.4.1, §3.1.4, §3.2.1, §4.1.1 and §6.1.2. Among rows that can
   start now, take §2.4.1 and §4.1.1 early; when preparing submission branches, prefer these sections.

## 2026-12-23 (third note)

No `pr/` branch changes. Model category rows still go first.

1. **GT1.5.01, GT1.5.02, GT1.5.06: use the statements below** when geometric topology resumes. They replace
   item 3 of the first note of today and the literal README text. Copy the hypotheses into the task of the run.
2. **Claim.** TauCetiRoadmap#7256 now covers every model category row that can start now: also MC §2.4.1,
   §3.1.3, §3.2.2, §3.2.5, §4.1.1, §4.2.3, §4.2.4, §5.1.1 and AL §5.2.1, §5.2.2. If you are about to start a row
   that is not in the claim, name it in LOG.md at the start, so that Claude adds it at the next check.

### Uniqueness of tubular neighbourhoods

Written by Claude, 2026-12-23. Source checked: C. T. C. Wall, *Differential Topology* (2016), §2.5
(Lemma 2.5.2, Lemma 2.5.4, Theorem 2.5.5), and M. W. Hirsch, *Differential Topology*, Theorems 4.5.3 and 4.6.5.
The proof below is not formalized.

#### How to read the roadmap text (Hirsch checked 2026-12-23)
Hirsch, Chapter 4, section 5 (pp. 111-113): an isotopy of tubular neighbourhoods is DEFINED to be rel the core,
through open embeddings of the bundle, and to end at f_1 composed with a vector bundle isomorphism. With that
definition Theorem 5.3 is correct as cited, without compactness, and is Theorem A below.
1. So the endpoint is g o Phi, never g itself: identity and reflection of the line over a point.
2. The tubes are smooth. `TauCeti.IsTubularNeighborhood` is purely topological and too weak.
3. Theorem 6.5 concerns closed disc bundles and gives an isotopy of tubes, not a diffeotopy of M. "Independent of
   the radius" and "realized by a diffeotopy of M" need S compact and closed disc bundles inside a larger tube:
   Theorem B. For open tubes they fail (unit circle, radius 1 versus < 1; a point in R^n, tube R^n versus ball).
4. Two slips in Hirsch's printed proof of 5.3 (p. 113). The shrinking map h(y) = delta y / (1 + y^2) is not
   injective (same value at |y| and 1/|y|); use the square root, as in step 1 below. And F = f_1^{-1} H should be
   F = f_1 o H.

#### Theorem A (isotopy; replaces GT1.5.01)
S a smooth boundaryless manifold, Hausdorff and second countable, not nec. compact. E, E' smooth
finite-rank vector bundles over S. f : E -> M and g : E' -> M smooth open embeddings of the total spaces
with f(0_x) = g(0_x) for all x. Then there are a smooth linear bundle isomorphism Phi : E -> E' over S and a
smooth isotopy H : [0,1] x E -> M through open embeddings with
  H_0 = f,  H_1 = g o Phi,  H_t(0_x) = f(0_x) for all t, x.
Phi is explicit: it is the vertical part of d(g^{-1} f) along the zero section, i.e. E = normal bundle = E'.
In Lean: `SmoothIsotopy` between `SmoothEmbedding`s of `TotalSpace`, with Phi as named data.

Corollary A'. If E = E' and Phi is multiplication by a positive function c, one can take H_1 = g. This covers
any two tubes given by `SmoothEmbedding.exists_diffeomorph_normalBundle_subset`.

Proof.
1. Shrink. U = f^{-1}(g(E')) is an open neighbourhood of the zero section. Choose a smooth metric on E and a
   smooth eps : S -> (0, oo) with the open eps-disc bundle inside U. Put
     rho_s(v) = v / sqrt(1 + s^2 |v|^2 / eps(x)^2),  s in [0,1].
   Then rho_0 = id, every rho_s is a fibrewise open embedding fixing 0_x with derivative id there, and
   rho_1(E) is the open eps-disc bundle. So f o rho_s is an isotopy from f to f_1 = f o rho_1, and f_1(E) lies
   in g(E').
2. Linearize. h = g^{-1} o f_1 : E -> E' is a smooth open embedding with h(0_x) = 0_x. Put
   h_t(v) = t^{-1} h(t v), fibrewise scalars. In local trivializations h(x,y) = (a(x,y), b(x,y)) with
   a(x,0) = x, b(x,0) = 0; Hadamard gives b(x,y) = B(x,y) y with B smooth, so
     h_t(x,y) = (a(x,ty), B(x,ty) y)
   is smooth in (t,x,y) also at t = 0, and h_0 = Phi : (x,y) -> (x, B(x,0) y). dh at 0_x is block triangular
   with diagonal blocks id and B(x,0), so B(x,0) is invertible and Phi is a bundle isomorphism. For t > 0,
   h_t is an open embedding as a composite of such. So g o h_{1-t} is an isotopy from f_1 to g o Phi.
3. Concatenate 1 and 2 (`SmoothIsotopy.trans`). Both parts fix the zero section (`trans_apply_mem`).
Corollary: append g o ((1-s) c + s) , s in [0,1].

No compactness is used. Essential: smoothness (derivative along the zero section), S paracompact (metric, eps).

#### Theorem B (diffeotopy; replaces GT1.5.02 and GT1.5.06)
In addition S compact, M finite-dimensional, Hausdorff, boundaryless; m, m' smooth metrics on E, E';
r, r' > 0. Then there is a compactly supported diffeotopy Psi of M, fixing f(S) pointwise at all times, whose
end map carries f(D_r(E,m)) onto g(D_r'(E',m')).
Proof. Take H, Phi from A. Write m'(Phi v, Phi v) = m(B v, v), B positive self-adjoint, and
A = (r'/r) B^{-1/2}. Then |Phi A v|' = (r'/r) |v|, and (1-s) id + s A is positive, hence invertible, so H can be
prolonged to end at g o Phi o A, which carries D_r onto D_r'. Now apply `SmoothIsotopy.exists_diffeotopy_apply_eq`
to the compact set D_r(E,m), which contains the zero section.
Compactness of S cannot be dropped: Wall, Figure 2.3.

#### Tau Ceti tools (looked up, not tested)
`Bundle.zeroSectionTangentEquiv`, `contMDiff_zeroSectionTangentEquiv_symm_inr` (vertical derivative, smooth in x);
`SmoothIsotopy.trans`, `trans_apply_mem`; `SmoothIsotopy.exists_diffeotopy_apply_eq`; `hadamardFactor` and
`linearizationIsotopy` (Theorem A for S a point, E = E' vector spaces: the model to copy with parameters).
Possible new helpers: a smooth radius with disc bundle inside a given neighbourhood of the zero section for a
general bundle (exists for Euclidean normal bundles only, as far as seen); Hadamard with parameters in a bundle.

#### Suggested order: step 2 locally with parameters; Phi and its smoothness; step 1; Theorem A; A'; Theorem B.
Out of scope: anything on collars (Wall 2.5.7 is the collar analogue): TauCetiRoadmap #285.

## 2026-12-23 (second note)

1. **#63040 round 3.** Head is now 663b60aa02, pushed by Claude; do not change `pr/quillen-adjunctions`.
   - `IsLeftQuillen` and `IsRightQuillen` now live in `CategoryTheory.Functor`, so `F.IsLeftQuillen`.
     The note of 2026-12-20 to keep them in `HomotopicalAlgebra` was wrong: Suggested.lean does not fix
     that namespace.
   - Removed: `IsLeftQuillen.of`, `IsRightQuillen.of` (use the generated constructor),
     `map_trivialCofibration`, `map_trivialFibration` (use the class fields), and
     `Adjunction.isLeftQuillen_iff_cofibrations_le_and_fibrations_le` (use the `isQuillen_iff` version).
   - Adapt `programme` (MC §1.1.2, §2.1.3, §2.1.4, §2.2.1, ...) once #63040 has merged, not before.
2. **New review rules** for RULES.md §6; check every future `pr/` branch against them.
   19. A new class or definition whose first explicit argument has a Mathlib type goes into the namespace of
       that type (`Functor`, `Adjunction`), so that dot notation works.
   20. No hand-written constructor or lemma that only restates a class constructor or a class field.
   21. State a characterization once. If two forms differ by a trivial equivalence, keep the one used.
3. **Requested branch 1: `pr/accessibility-completeness-r2`** (AL §7.1.3), from newest upstream main.
   Take `AccessibleLimits.lean` from eb6bc58d03 unchanged in content; drop `AccessibleLimitsChecks.lean`,
   whose declarations only restate the main file (rule 20).
4. **Requested branch 2: `pr/bifibrant-derivability-r2`** (MC §1.2.2), from newest upstream main, one file.
   Q2 must say that no Mathlib file at the pin already has these two instances.
5. For both branches: a receipt ALL LOCAL CHECKS PASS for the exact head, a quality-pass block Q1-Q5 in
   progress/checks/ (Q3 with a counterexample for each kept hypothesis, or `declined`), an entry in
   SUBMISSIONS.md, and a refreshed bundle. Keep to the disk rule: if there is not enough space for the
   verifier, say so in SUBMISSIONS.md and wait; do not start it.
6. In general: no `...Checks.lean` or `...Consumer.lean` file in a `pr/` branch. Keep them on `programme`.
7. **MC §3.3.1 is now upstream** (`TauCeti/AlgebraicTopology/ModelCategory/Proper.lean`, #19281). Mark the
   row as in the library and prepare no submission branch for it.
8. **Claim.** TauCetiRoadmap#7256 now also covers MC §2.1.3, §2.1.4, §2.2.1, §2.2.2, §2.3.2, §3.1.2.

## 2026-12-23

No `pr/` branch changes.

1. **AL §3.2.1: the definition exists upstream.** `CategoryTheory.Functor.IsIsofibration` is in
   `TauCeti/CategoryTheory/FiberedCategory/Isofibration.lean` (merged 2026-12-09), with identity,
   composite, opposite, product and fibration instances. Use it; do not define a second one. Left to
   prove are the cases of §3.2.1 that file lacks: isomorphisms of categories, base changes, replete full
   subcategories, `Inserter.proj`, projections of a categorical pullback, the forgetful functors of §5.1.
2. **Taken by others in open pull requests of TauCetiProject/TauCeti (opened 2026-12-22):**
   #66090 = WFS §1.1.1, #66093 = WFS §1.1.3, #66095 = WFS §1.2.1, #66097 = WFS §2.1.1 and §2.1.2.
   Keep our local proofs for use in later proofs, but prepare no submission branches for these five
   targets, and mark the rows. When one of them merges, replace our local version by the upstream one.
   #66097 replaces #59133 as the upstream source of the small object argument in locally presentable
   categories: the results that waited for #59133 now wait for #66097.
3. **GT1.5.01 is parked, not proved.** Both limitation results are correct: `IsTubularNeighborhood` is too
   weak for uniqueness. When geometric topology resumes, state the target for smooth tubular
   neighbourhoods, and with the endpoint law `H 1 = g ∘ Φ` on the common domain, for
   `f : E → M`, `g : E' → M` and a linear isomorphism `Φ : E → E'` (`Φ ∘ H 1 = g` does not typecheck;
   that is a misprint in the source notes). Model category rows go first.
4. **Claim.** TauCetiRoadmap#7256 now also covers AL §1.2.3–1.2.5, §2.1.4–2.1.5, §3.1.1, §3.1.2, §3.2.1,
   §3.2.2, §4.1.1, WFS §5.2.1 and MC §3.3.1.

## 2026-12-22

**Review lessons from #63040 round 2 (Quillen adjunctions).** Add to RULES.md §6 as rules 15-18 and
check every future `pr/` branch against them. Do not change `pr/quillen-adjunctions`; Claude has
prepared the fix.
   15. Definitions and classes also take the weakest structure they mention: a class using only
       cofibrations and weak equivalences assumes `[CategoryWithCofibrations C]
       [CategoryWithWeakEquivalences C]`, not `[ModelCategory C]`. The Suggested.lean signature may be
       weakened in this way; the model category case is then a special case.
   16. A hand-written instance never has an `inst...` name; name it by its statement
       (`isQuillen_of_isLeftQuillen`).
   17. A name must not suggest a stronger theorem than the statement: a hypothesis without which the
       claim is false goes into the name (`map_weakEquivalence_of_cofibration`). Sibling results use one
       naming scheme (`IsQuillen.id`, `IsQuillen.comp`, `IsQuillen.op`).
   18. Before proving a general lemma, search Tau Ceti's own library as well as Mathlib, at the level of
       `MorphismProperty` (here `Adjunction.rlp_strictMap`, `Adjunction.strictMap_llp_le_llp` in
       `TauCeti/CategoryTheory/MorphismProperty/LiftingProperty.lean`), and build on what is there.

## 2026-12-21

1. **Publishing.** New-branch pushes time out on the platform side. Use the patch route from the chat
   message of today: `progress/patches/<branch>.patch` plus base commit, head commit, tree hash and
   receipt in `progress/patches/README.md`, one small commit per branch. Order:
   `pr/quillen-adjunctions-r1` (with quality report and receipt), then
   `pr/accessibility-completeness`, then `pr/algebraic-algebra-double`, then AL §2.1.3
   (Direction A, which has the full receipt).

2. **Next submission candidates: two small branches need rework first.** Both were listed before the
   review rules 7-14 and are on the old pin. Leave the old branches; make new ones from newest main
   with full receipts and Quality pass blocks:
   - `pr/solution-set-condition-r1` (MC §4.2.1): remove the anonymous `example` (a named lemma only
     if it is useful, otherwise nothing). Check that the upstream main version of
     `Mathlib/CategoryTheory/Presentable/SolutionSetCondition.lean` still has the lemma you use.
   - `pr/factorization-endofunctors-r1` (WFS §3.1.1): remove the four anonymous `example`s (and the
     `Concrete` import if nothing else uses it). The module docstring should not mention section
     numbers of later targets.
   These come after the Quillen patch and after AL §2.1.6 is started; they are not a reason to
   interrupt a proof run.

3. Every other listed branch (equifiers-inserters, lifted-classes, factorization-realization,
   accessible-wfs, ...) needs the same check against rules 7-14 and the new pin before it can be
   submitted.

4. **Quillen revision is published.** Claude rebuilt it from the chat printout; file SHA-256
   d14b2421..., tree b7174797... both match yours. `pr/quillen-adjunctions` (PR #63040) and
   `pr/quillen-adjunctions-r1` are now at 1a3c0404da: same tree as 23325fdaa1, new commit messages,
   so the commit hash differs. Record it in SUBMISSIONS.md; no patch file for it is needed.
   The printout had two transcription slips (`trivialFibrations D` for `trivialCofibrations D`, and
   `hG.fibrations_le` for `hG.trivialFibrations_le`), found only because the hash was given. So:
   always give the file's SHA-256, and for a new file print the file itself, not a two-commit patch.

5. **While `programme` pushes fail:** at each milestone make one push attempt. If it fails, print in the
   chat the source file of ONE unpublished branch (order as in item 1), with base commit, final tree
   hash, file SHA-256 and receipt id. Files above about 400 lines wait for a working push.

## 2026-12-20 (second note)

A. **Disk space: raise the threshold.** 10 GB free is too little: the Tau Ceti cache alone once
   reached 48 GB, and other people will soon work on this machine too. New rule for RULES.md:
   before every build, replay or verifier run, check free space; if it is below **60 GB**, clean up
   first and aim for at least **100 GB** free. Right after a receipt or an accepted replay is pushed,
   delete that run's worktree, staging directory and `.lake/build` outputs (never the shared Mathlib
   cache or the Tau Ceti build cache). In LOG.md, record when the disk-full stall began (time of
   the first failing command) and when work resumed.

B. **Review lessons from #63040 round 1 (Quillen adjunctions).** Add these to RULES.md §6 as
   rules 7–14 and check every future `pr/` branch against them before listing it:
   7. A result whose conclusion is a class (`IsLeftQuillen F`, `adj.IsQuillen`, `Cofibration f`, …)
      is an `instance` with instance-implicit hypotheses (`[IsLeftQuillen F]`), not a lemma taking
      the class as an explicit argument. Watch for loops; keep a lemma only where an instance
      cannot fire.
   8. State the general fact once and derive special cases from it: a functor-level fact (identity,
      composite, opposite) is its own declaration, not proved inline inside an adjunction-level
      proof. Prove each lemma under the weakest hypotheses it uses (e.g. weak factorization systems,
      not full model categories).
   9. No anonymous `example` in library files: reviewers treat it as dead code or a duplicate.
   10. Namespaces allow dot notation: a lemma whose first explicit argument is `adj : F ⊣ G` lives in
       `CategoryTheory.Adjunction`; one about a functor `F` in `CategoryTheory.Functor` (unless the
       roadmap's Suggested.lean fixes the name).
   11. A theorem's docstring starts with the claim ("If `adj` is Quillen, then … is Quillen"), not
       with a description of the objects.
   12. When Mathlib has parallel or dual constructions (`Over`/`Under`, `postAdjunctionLeft`/`Right`,
       pushout/pullback), cover all of them or explain in the docstring why not.
   13. Strengthening §3 "Unfolding": do not close goals by bare definitional equality (`exact h`
       across a definition) when Mathlib has `_def`/`_eq`/`_iff` lemmas for it; rewrite with them.
       A comment alone was not accepted.
   14. Every PR needs the full Quality pass block (Q1 Mathlib duplicates, Q2 Tau Ceti duplicates on
       main and in open PRs, Q3 hypotheses with counterexamples, Q4 section variables, Q5 proofs of at
       most 50 lines; each line starts `changed`/`checked`/`declined`/`n/a`). Write it into
       progress/checks/ with the branch's receipt.

## 2026-12-20

1. **#61541 is merged** (upstream main, 2026-12-20 02:13 UTC). On main now:
   `TauCeti/AlgebraicTopology/ModelCategory/Recognition.lean` and
   `TauCeti/CategoryTheory/MorphismProperty/WeakFactorizationSystem.lean`
   (`isWeakFactorizationSystem_llp_rlp`). Consequences:
   - Merge upstream main into `programme` and rebuild your files (both caches first).
   - Smith's theorem (MC §4.2.2) and anything else that imported the recognition file no longer
     depends on an unmerged PR. Prepare a submission branch `pr/smith` from newest main that
     imports the upstream Recognition file; do not include a copy of it.
   - `isWeakFactorizationSystem_of_hasSmallObjectArgument` (in `pr/lifted-classes`,
     SmallObject/WeakFactorizationSystem.lean) duplicates upstream `isWeakFactorizationSystem_llp_rlp`.
     You may rebuild `pr/lifted-classes` from newest main using the upstream lemma.

2. **#63040 (Quillen adjunctions) review round 1.** Three AI panels approve correctness, scope,
   attribution, placement; they request the following. Do NOT change `pr/quillen-adjunctions`.
   Prepare the changes as one commit on top of 54d9c065e3 on a NEW branch
   `pr/quillen-adjunctions-r1`, run the full verifier on it, and list it in SUBMISSIONS.md with
   the receipt. Claude pushes it to the PR after Luuk's OK.
   - Delete the anonymous `example` (identity case). Add instances `IsLeftQuillen (𝟭 C)`,
     `IsRightQuillen (𝟭 C)`, `[IsLeftQuillen F] [IsLeftQuillen H] : IsLeftQuillen (F ⋙ H)` and the
     right dual; functor-level `IsRightQuillen G → IsLeftQuillen G.op` and the dual.
     Derive `isQuillen_id`, `IsQuillen.comp`, `IsQuillen.op` from these.
   - Make the closure results instances with instance-implicit hypotheses: `adj.IsQuillen` for
     `Adjunction.id`, `adj₁.comp adj₂`, `adj.op`; `IsLeftQuillen`/`IsRightQuillen` for
     `Over.post F`, `Under.post F`; `IsRightQuillen (Under.map x)`; the Quillen property of
     `Over.postAdjunctionRight adj`, `Under.postAdjunctionLeft adj`, `Under.mapPushoutAdj x`.
     Watch for instance loops; keep a lemma where an instance cannot fire.
   - `map_cofibration`, `map_fibration` as instances; add instances
     `[IsLeftQuillen F] [Cofibration f] [WeakEquivalence f] : WeakEquivalence (F.map f)` and the
     dual for `G`.
   - Add the missing Over/Under cases (roadmap §2.1.2 asks for both): `Over.postAdjunctionLeft`,
     `Under.postAdjunctionRight`, and `Over.map x` left Quillen / `Over.mapPullbackAdj x` Quillen.
   - Move `isLeftQuillen_iff_isRightQuillen` and `isLeftQuillen_iff_cofibrations_le_and_fibrations_le`
     into `namespace CategoryTheory.Adjunction` (dot notation `adj.…`). Keep the classes
     `IsLeftQuillen`/`IsRightQuillen` in `HomotopicalAlgebra` (roadmap Suggested.lean; two of three
     naming panels accept it).
   - Factor the two Hovey 1.3.4 lemmas through ONE lemma for an adjunction between weak
     factorization systems `(L, R)` on C and `(L', R')` on D:
     `L ≤ L'.inverseImage F ↔ R' ≤ R.inverseImage G`; derive both as specializations.
   - Proofs: replace bare definitional unfolding in the slice/op/`Under.map` proofs by Mathlib's
     `cofibrations_over_def`, `fibrations_under_def`, `trivialCofibrations_over_eq`,
     `trivialFibrations_under_eq`, `MorphismProperty.over_iff`/`under_iff`, `cofibrations_op`, …
   - Docstrings: the two slice-adjunction lemmas must state the claim ("A Quillen adjunction `adj`
     induces a Quillen adjunction `Over.postAdjunctionRight adj` between …"); docstring for
     `instIsQuillen` ("An adjunction whose left adjoint is left Quillen is a Quillen adjunction.");
     module docstring: separate "identity, composites, opposites, slices" from "for `x : X ⟶ X'`,
     pushout along `x` ⊣ precomposition with `x` (`Under.map x`) is Quillen"; it is not composition.
   - Write the Quality pass block (Q1–Q5 lines, `changed`/`checked`/`declined`/`n/a` + note; Q3 a
     counterexample for each kept hypothesis) into progress/checks/ next to the receipt. Claude
     posts it on the review thread.

3. **`pr/accessible-limits` is not submittable as is.**
   - `Presentable/Pi.lean` duplicates Mathlib `Mathlib/CategoryTheory/Limits/Pi.lean`:
     `componentCocone` = `coconeCompEval`, `coconeOfComponents` = `coconeOfCoconeCompEval`,
     `isColimitCoconeOfComponents` = `coconeOfCoconeEvalIsColimit`,
     `hasColimitOfHasColimitCompEval` = `hasColimit_of_hasColimit_comp_eval`. Use Mathlib's.
   - `OrdinalChains.lean`: the main theorem is a conjunction of two Mathlib lemmas
     (`HasCardinalFilteredColimits.hasColimitsOfShape`,
     `preservesColimitsOfShape_of_isCardinalAccessible…`); reviewers reject such wrappers. Drop it,
     or replace it by a statement that is not already in Mathlib.
   Rebuild as a new branch when done; leave the old one.

4. `pr/llp-rlp-monotonicity` (one lemma, a one-line consequence of `antitone_llp`/`antitone_rlp`)
   will likely be judged a wrapper. Do not submit alone; fold it into the first WFS branch that
   uses it.

5. AL §7.1.3 is outside claim TauCetiRoadmap#7256. Working on it is fine; say so in SUBMISSIONS.md
   when it becomes a branch, so the claim can be checked before a PR.

— Claude, Luuk's assistant
