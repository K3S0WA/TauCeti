# Roadmap B — GeometricTopology Layer 3 statement inventory

## Scope, pins, and method

- **Assigned source:** `.scratch/roadmap-b/README.md` at TauCetiRoadmap `c41578b4ba04eb4bfda4ccfa8f4f630a70ab2c74`, §§3.1–3.3 only (lines 1253–1433), in the order 3.1, 3.2, 3.3. Sections 1.6, 1.7, 3.4, 3.12 and 3.13 are not included.
- **Upstream audit:** local `tauceti/main` is exactly `29f3df25f8ea30b06c34d3f8eeb97136f1b83b55`. `PROGRESS.md` was searched as advisory history; declarations in the current worktree are authoritative. The generated STATUS is pinned only to `065d36b321dbe968ff5cf845f6f55a8cce0ac8b9`. The current `programme` HEAD is `224654fd193e0f1e0fd82fab730d02ff0398947d`; its additional TauCeti files are ModelCategoryTheory/algebra files and add no Layer 3 API.
- **Verification level:** source/API search only (`git diff`, `git log`, `rg`, and numbered source reads). No declaration below is named from memory; no Lean build, proof, canonical-file edit, PR/issue, pin, or cache operation was performed. All paths and line numbers refer to the current worktree. `Mathlib/...` abbreviates `.lake/packages/mathlib/Mathlib/...` in this document.
- **Status vocabulary:** **taken by others** means current TauCeti already implements the statement or its direct definitional/package equivalent, so it is consumed rather than proved again. **ready — open** means the statement itself was not found, but every `Needs:` item exists in current Mathlib/TauCeti/programme. **waiting:** names a concrete unavailable prerequisite. “Existing API witness needed” on an open row is a pointer to the closest actual API, not a claim that the target has been proved.
- **Quantifier convention:** `M` is not silently assumed connected, oriented, positive-dimensional, boundaryless, or nonempty; those hypotheses appear only where the source has them. In particular, the roadmap's `Dⁿ` is the **closed** unit ball with TauCeti half-space charts, not the boundaryless model space `E` (README lines 146–152).

## Priority summary for the coordinator

1. **GT3.1.06–GT3.1.11**, especially **GT3.1.08** (positive-dimensional failure of the compact-open forgetful map to be an embedding), are the genuinely open compact-open comparison. Continuity and injectivity are separate easy-ready rows and must not be used to claim the whole comparison.
2. **GT3.3.01–GT3.3.07** are the restriction-fibration lane. The embedding-space weak `$C^\infty$` topology needs an interface first, and `Diff_c(M)` also waits for a topology/continuity formulation that does not assume compactness of the ambient `M`; local sections, orbit openness, and principal local triviality then remain independent queue rows.
3. **GT3.2.03–GT3.2.06** (smooth-family characterization and the strict topology comparison), **GT3.2.13** (the image meeting `Diff⁺(Sⁿ)` exactly in `SO(n+1)`), and **GT3.2.14** (smoothing continuous families up to homotopy) remain open and ready.
4. **GT3.3.11** remains an exact closed-disc target. The existing whole-model-space theorem is useful API but is not the same source model.
5. Within §3.1, **GT3.1.04–GT3.1.05** are waiting on a formulation issue: current `ContMDiffMap.manifoldStrongWhitneyTopology` is vector-valued, while the paragraphs quantify over self-diffeomorphisms of a general compact manifold.

## 3.1 The topological group `Diff(M)` (README 1253–1337)

### GT3.1.01 — topological group

- **Source:** 1255–1259.
- **Statement:** For a compact Hausdorff manifold `M` with locally compact model space, `TauCeti.Diff I M ∞` with the weak Whitney topology is a topological group.
- **Needs:** `TauCeti.Diff` (`TauCeti/Geometry/Diffeomorphism/Group.lean:275–277`); `Diffeomorph.weakWhitneyTopology` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:88–95`); `Diffeomorph.continuous_trans` and `.continuousMul` (`TauCeti/Geometry/Diffeomorphism/Composition.lean:53–70`); `Diffeomorph.continuous_symm` and `.isTopologicalGroup` (`TauCeti/Geometry/Diffeomorphism/Inversion.lean:220–255`); Mathlib `IsTopologicalGroup` (`Mathlib/Topology/Algebra/Group/Defs.lean:117`) and `Diffeomorph` (`Mathlib/Geometry/Manifold/Diffeomorph.lean:85`).
- **Status:** **taken by others** — the exact theorem is `Diffeomorph.isTopologicalGroup`; it has the stated compactness, Hausdorff and local-compactness hypotheses.

### GT3.1.02 — joint continuity of evaluation

- **Source:** 1255–1259.
- **Statement:** Under the same hypotheses, evaluation `Diff(M) × M → M` is continuous.
- **Needs:** `Diffeomorph.continuousEval_weakWhitney` (`TauCeti/Geometry/Diffeomorphism/Evaluation.lean:33–47`) and `Diffeomorph.weakWhitneyTopology` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:88–95`).
- **Status:** **taken by others** — exact `ContinuousEval` witness.
- **Split:** Kept separate from GT3.1.01 and from point evaluation GT3.1.14 because these are independently citable declarations.

### GT3.1.03 — fixing subgroups are closed

- **Source:** 1255–1259 and 1271–1274.
- **Statement:** For compact Hausdorff `M`, every pointwise fixing subgroup of `Diff(M)` is closed in the weak Whitney topology.
- **Needs:** `TauCeti.RelativeDiff` (`TauCeti/Geometry/Diffeomorphism/FixingSubgroup/Basic.lean:198–208`); `Diffeomorph.isClosed_fixingSubgroup` and `.closedFixingSubgroup` (`TauCeti/Geometry/Diffeomorphism/FixingSubgroup/Topology.lean:37–65`); `Diffeomorph.continuous_eval_const` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:116–118`).
- **Status:** **taken by others** — exact closed-subgroup API.

### GT3.1.04 — weak versus strong/uniform chart-derivative Whitney topology

- **Source:** 1259–1261 and the compact-source qualification at 1287–1288.
- **Statement:** For compact `M`, the weak topology on `Diff(M)` agrees with the strong Whitney `$C^\infty$` topology of uniform convergence of all derivatives in charts. The noncompact comparison is not asserted here.
- **Needs:** the existing weak manifold map topology `ContMDiffMap.manifoldWeakWhitneyTopology` (`TauCeti/Geometry/Manifold/ContMDiffMap/Chart/Topology.lean:82–84`) and induced `Diffeomorph.weakWhitneyTopology` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:88–95`); a matching **manifold-valued** strong topology; `ContMDiffMap.manifoldStrongWhitneyTopology_eq_manifoldWeakWhitneyTopology` is available only for maps into a normed vector space (`TauCeti/Geometry/Manifold/ContMDiffMap/Chart/Strong.lean:318–322,455–471`).
- **Status:** **waiting: a manifold-valued strong/Whitney `$C^\infty$` topology matching the paragraph (or an equivalent direct chart-neighbourhood formulation); the current strong theorem cannot be applied to `Diff(M)` for a general manifold target.** Do not silently substitute its vector-valued special case.
- **Split:** The induced weak topology itself is GT3.1.13; the equality with the strong topology is a different theorem and can change status independently.

### GT3.1.05 — isotopy classes are open in the strong topology

- **Source:** 1287–1288.
- **Statement:** For compact sources, smooth-isotopy classes of diffeomorphisms are open in the strong Whitney topology. This is asserted separately from equality of the weak and strong topologies.
- **Needs:** a manifold-valued strong/Whitney topology on the diffeomorphism/map space; existing `Diffeomorph.weakWhitneyTopology` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:88–95`); smooth-isotopy/path API `TauCeti.Diffeotopy.toPath` (`TauCeti/Geometry/Diffeomorphism/Diffeotopy/Path.lean:60–75`).
- **Status:** **waiting: the matching manifold-valued strong topology and its isotopy-class neighbourhoods; no current declaration of openness was found.** The vector-valued strong topology in `TauCeti/Geometry/Manifold/ContMDiffMap/Chart/Strong.lean:318–322` is not sufficient by itself.
- **Split:** Openness of isotopy classes does not follow logically from topology equality alone and therefore is not folded into GT3.1.04.

### GT3.1.06 — forgetful map to compact-open maps is continuous

- **Source:** 1261–1263.
- **Statement:** For every compact `M`, the forgetful map `Diff(M) → C(M,M)` is continuous when `C(M,M)` has the compact-open topology.
- **Needs:** Mathlib `ContinuousMap.compactOpen` (`Mathlib/Topology/CompactOpen.lean:46–60`); `ContMDiffMap.forgetManifoldWeakWhitney` (`TauCeti/Geometry/Manifold/ContMDiffMap/Chart/Evaluation.lean:245–253`); `Diffeomorph.continuous_toContMDiffMap` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:105–108`).
- **Status:** **ready — open; existing API witness needed.** No diffeomorphism-level named theorem was found, but the two composing maps above exist.
- **Split:** Continuity is independent of injectivity (GT3.1.07) and of the negative embedding assertion (GT3.1.08).

### GT3.1.07 — forgetful map to compact-open maps is injective

- **Source:** 1261–1263.
- **Statement:** For every compact `M`, the same forgetful map `Diff(M) → C(M,M)` is injective.
- **Needs:** `Diffeomorph.toContMDiffMap_injective` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:81–84`); `ContMDiffMap.toContinuousMap` (`Mathlib/Geometry/Manifold/ContMDiffMap.lean:64–68`); Mathlib `ContinuousMap.compactOpen` (`Mathlib/Topology/CompactOpen.lean:54–60`).
- **Status:** **ready — open; existing extensionality API witness needed.** This does not establish a topological embedding.

### GT3.1.08 — positive-dimensional failure to be a topological embedding

- **Source:** 1262–1265.
- **Statement:** For every nonempty compact `M` of positive dimension, the forgetful map to compact-open `C(M,M)` is **not** a topological embedding: construct the chart-supported perturbations of the identity whose `$C^0$` size tends to zero while a higher derivative remains bounded away from zero.
- **Needs:** `Diffeomorph.continuous_eval_const` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:116–118`); `ContMDiffMap.forgetManifoldWeakWhitney` (`TauCeti/Geometry/Manifold/ContMDiffMap/Chart/Evaluation.lean:245–253`); compact-open topology (`Mathlib/Topology/CompactOpen.lean:54–60`); chart-derivative topology (`TauCeti/Geometry/Manifold/ContMDiffMap/Chart/Topology.lean:82–84`); chart-cutoff existence `exists_contMDiffMap_zero_one_of_isClosed` (`Mathlib/Geometry/Manifold/PartitionOfUnity.lean:503–509`).
- **Status:** **ready — open (priority).** All topology needed to state and prove the prescribed counterexample exists; no non-embedding theorem was found.
- **Non-vacuity:** The `$C^1$`-only sequence on `S¹`, `θ ↦ θ+k⁻²sin(kθ)`, `k≥2`, is mandatory evidence (README 1301–1304); the `S⁰` check (1305–1306) explains why positive dimension is essential.
- **Split:** Continuity is independent of injectivity (GT3.1.07) and of this negative embedding assertion.

### GT3.1.09 — zero-dimensional weak Whitney topology is discrete

- **Source:** 1265–1266.
- **Statement:** In dimension zero, the weak Whitney topology on the finite set `Diff(M)` is discrete.
- **Needs:** `Diffeomorph.mulEquivPermOfDiscreteTopology` (`TauCeti/Geometry/Diffeomorphism/Discrete.lean:63–74`) and `Diffeomorph.weakWhitneyTopology` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:88–95`).
- **Status:** **ready — open.** The permutation-group identification exists, but no discreteness theorem for this diffeomorphism topology was found.
- **Split:** This is independent of discreteness of the compact-open-induced topology GT3.1.10 and of the forgetful embedding GT3.1.11.

### GT3.1.10 — zero-dimensional compact-open-induced topology is discrete

- **Source:** 1265–1266.
- **Statement:** In dimension zero, the topology induced on the finite set `Diff(M)` from compact-open `C(M,M)` is discrete.
- **Needs:** `Diffeomorph.mulEquivPermOfDiscreteTopology` (`TauCeti/Geometry/Diffeomorphism/Discrete.lean:63–74`); compact-open topology (`Mathlib/Topology/CompactOpen.lean:54–60`); `ContMDiffMap.toContinuousMap` (`Mathlib/Geometry/Manifold/ContMDiffMap.lean:64–68`).
- **Status:** **ready — open.** No discreteness theorem for the compact-open-induced diffeomorphism topology was found.
- **Split:** Kept separate from the native weak-Whitney discreteness GT3.1.09 because the two topologies must not be identified by assumption.

### GT3.1.11 — zero-dimensional forgetful map is an embedding

- **Source:** 1265–1266.
- **Statement:** In dimension zero, the forgetful map from `Diff(M)` to compact-open `C(M,M)` is a topological embedding.
- **Needs:** `Diffeomorph.mulEquivPermOfDiscreteTopology` (`TauCeti/Geometry/Diffeomorphism/Discrete.lean:63–74`); `Diffeomorph.toContMDiffMap_injective` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:81–84`); `Diffeomorph.weakWhitneyTopology` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:88–95`); compact-open topology (`Mathlib/Topology/CompactOpen.lean:54–60`). `Diffeomorph.isEmbedding_toContMDiffMap` is not a witness: it concerns the weak-Whitney map space, not compact-open maps (`TauCeti/Geometry/Diffeomorphism/Topology.lean:99–103`).
- **Status:** **ready — open.** The zero-dimensional discreteness statement is available as the same-lane prerequisite, not as an excuse to assume it in the theorem statement.

### GT3.1.12 — multiplication is composition

- **Source:** 1268–1269.
- **Statement:** In `Diff(M)`, `f*g=f∘g` on underlying functions.
- **Needs:** `TauCeti.Diff` (`TauCeti/Geometry/Diffeomorphism/Group.lean:275–277`) and exact `Diffeomorph.coe_mul` (`TauCeti/Geometry/Diffeomorphism/Group.lean:111–113`; pointwise form `.mul_apply` at 137–139).
- **Status:** **taken by others.**

### GT3.1.13 — induced chart-derivative topology

- **Source:** 1268–1269.
- **Statement:** The weak Whitney topology on `M ≃ₘ^n⟮I,I⟯ M` is induced from the chart-derivative weak Whitney topology on `C^n⟮I,M;I,M⟯`.
- **Needs:** `Diffeomorph.weakWhitneyTopology` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:88–95`) and `ContMDiffMap.manifoldWeakWhitneyTopology` (`TauCeti/Geometry/Manifold/ContMDiffMap/Chart/Topology.lean:82–84`).
- **Status:** **taken by others** — this is the definition, not the independent weak/strong comparison GT3.1.04.

### GT3.1.14 — evaluation at a fixed point

- **Source:** 1270–1271 and 1296–1297.
- **Statement:** For every `x:M`, `f ↦ f x` is continuous on `Diff(M)`.
- **Needs:** `Diffeomorph.continuous_eval_const` and bundled `Diffeomorph.evalAt` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:116–126`).
- **Status:** **taken by others.**

### GT3.1.15 — Hausdorff diffeomorphism space

- **Source:** 1270–1272.
- **Statement:** For Hausdorff `M`, the weak Whitney topology on `Diff(M)` is Hausdorff.
- **Needs:** `Diffeomorph.t2Space_weakWhitney` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:129–133`).
- **Status:** **taken by others.**

### GT3.1.16 — relative diffeomorphism subgroup

- **Source:** 1271–1274.
- **Statement:** Define `TauCeti.RelativeDiff I M n s` as the subgroup of diffeomorphisms fixing `s` pointwise.
- **Needs:** exact `TauCeti.RelativeDiff` and elimination theorem `TauCeti.RelativeDiff.apply_eq` (`TauCeti/Geometry/Diffeomorphism/FixingSubgroup/Basic.lean:196–208`); `Diffeomorph.fixingSubgroup` and `.mem_fixingSubgroup_iff` (`TauCeti/Geometry/Diffeomorphism/FixingSubgroup/Basic.lean:72–80`).
- **Status:** **taken by others.** Public membership/application API already exists, so no replacement definition is wanted.

### GT3.1.17 — relative subgroups are topological groups

- **Source:** 1272–1274 and 1294–1295.
- **Statement:** When the model is locally compact, a relative fixing subgroup with its induced topology is a topological group; this includes `Diff(M,∂M)` as a closed subgroup of the Hausdorff group `Diff(M)`.
- **Needs:** `Diffeomorph.isTopologicalGroup` (`TauCeti/Geometry/Diffeomorphism/Inversion.lean:247–255`); `Diffeomorph.isClosed_fixingSubgroup` (`TauCeti/Geometry/Diffeomorphism/FixingSubgroup/Topology.lean:39–49`); Mathlib subgroup instance the anonymous `Subgroup` topological-group instance (`Mathlib/Topology/Algebra/Group/Subgroup.lean:26–35`).
- **Status:** **taken by others** — the subgroup instance is generic, and closedness is GT3.1.03, not a second theorem to prove.

### GT3.1.18 — boundary-fixing subgroup `Diff(M,∂M)`

- **Source:** 1273–1275.
- **Statement:** For `M` with boundary, identify `Diff(M,∂M)` with `TauCeti.RelativeDiff I M ∞ (I.boundary M)`.
- **Needs:** `TauCeti.RelativeDiff` (`TauCeti/Geometry/Diffeomorphism/FixingSubgroup/Basic.lean:198–208`); Mathlib `ModelWithCorners.boundary` (`Mathlib/Geometry/Manifold/IsManifold/InteriorBoundary.lean:118`); Layer 1.1 boundary manifold API `TauCeti.isManifold_boundary` (`TauCeti/Geometry/Manifold/Boundary/Charts.lean:311`).
- **Status:** **taken by others** — the relative type is exactly this expression and is used as such by `TauCeti.MappingClassGroup` (`TauCeti/Geometry/Diffeomorphism/MappingClassGroup.lean:76–83`). No new alias or duplicate manifold-with-boundary target is needed.

### GT3.1.19 — closed-ball case `DiscDiff`

- **Source:** 1274–1275.
- **Statement:** Specialize the boundary-fixing definition to the closed unit ball, giving `TauCeti.DiscDiff n`.
- **Needs:** exact `TauCeti.DiscDiff` and `.DiscDiff.apply_eq` (`TauCeti/Geometry/Diffeomorphism/Disc.lean:59–72`); closed-ball manifold instance `TauCeti.instIsManifoldClosedBall` (`TauCeti/Geometry/Manifold/Instances/ClosedBall/Basic.lean:267`).
- **Status:** **taken by others.**

### GT3.1.20 — orientation-preserving subgroup

- **Source:** 1275–1278.
- **Statement:** For a closed oriented `M` with chosen oriented atlas, define `Diff⁺(M)` as the subgroup preserving that orientation at every point (positive Jacobian sign in oriented chart pairs).
- **Needs:** `TauCeti.Orientable` (`TauCeti/Geometry/Manifold/Orientation/Basic.lean:411–428`); exact `Diffeomorph.orientationPreservingSubgroup` and `.mem_orientationPreservingSubgroup_iff` (`TauCeti/Geometry/Manifold/Orientation/Preserving.lean:930–949`).
- **Status:** **taken by others.** The implementation uses the orientation-at-a-point formulation; this is the agreement-by-construction form to consume, not a new determinant-only subgroup.
- **Non-vacuity:** Rotations and reflection on `S¹`, with membership and nonmembership in `Diff⁺(S¹)`, are required evidence (README 1309–1311); constructors `TauCeti.circleRotationHom` and `TauCeti.circleReflection` are at `TauCeti/KnotTheory/SmoothCircle.lean:71–95`.

### GT3.1.21 — `Diff⁺(M)` is open and closed

- **Source:** 1278–1279.
- **Statement:** For closed oriented `M`, `Diff⁺(M)` is open and closed in the weak Whitney topology.
- **Needs:** exact `Diffeomorph.isClopen_orientationPreservingSubgroup` (`TauCeti/Geometry/Diffeomorphism/OrientationPreserving.lean:138–148`), with ambient compactness hypotheses at 82–93.
- **Status:** **taken by others.** The theorem is valid for every `n≠0`, hence in particular `∞`.

### GT3.1.22 — `Diff⁺(M)` is a topological group

- **Source:** 1294–1295.
- **Statement:** As a closed subgroup of the Hausdorff topological group `Diff(M)`, `Diff⁺(M)` is itself a topological group.
- **Needs:** GT3.1.01, GT3.1.21; Mathlib subgroup instance (`Mathlib/Topology/Algebra/Group/Subgroup.lean:26–35`).
- **Status:** **taken by others** — generic subgroup instance and existing clopen subgroup.
- **Split:** This is separate from the topological assertion GT3.1.21 so that group-structure and openness/closedness rows remain independently auditable.

### GT3.1.23 — degree homomorphism on connected oriented manifolds

- **Source:** 1279–1284.
- **Statement:** For closed oriented **connected** `M`, define the degree homomorphism `Diff(M) → {±1}` using the orientation sign of a diffeomorphism.
- **Needs:** `TauCeti.degreeAtRegularValue` (`TauCeti/Geometry/Manifold/Degree/Basic.lean:112–115`); exact `Diffeomorph.degreeHom` (`TauCeti/Geometry/Diffeomorphism/OrientationPreserving.lean:154–176`); `Diffeomorph.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt` (`TauCeti/Geometry/Manifold/Orientation/Pullback.lean:454–462`).
- **Status:** **taken by others** — the current definition is more general: it uses `PreconnectedSpace M`, which also allows the empty manifold, and `ℤˣ` as the group of signs. `ConnectedSpace` extends `PreconnectedSpace` with `Nonempty` (`Mathlib/Topology/Connected/Basic.lean:698–710`).
- **Split:** The homomorphism construction is separate from its multiplicativity proof GT3.1.30, the three point-fibre facts GT3.1.24–GT3.1.26, signed-count comparison GT3.1.27, kernel GT3.1.31, and index GT3.1.32.

### GT3.1.24 — every value of a diffeomorphism is regular

- **Source:** 1280–1283.
- **Statement:** For a diffeomorphism `f` of the connected oriented manifold, every `y` is a regular value.
- **Needs:** `IsLocalDiffeomorph.isRegularValue` (`TauCeti/Geometry/Manifold/RegularValue.lean:382–384`) and Mathlib `Diffeomorph` (`Mathlib/Geometry/Manifold/Diffeomorph.lean:85`).
- **Status:** **taken by others (existing API form).**
- **Split:** Regularity is not bundled with fibre cardinality GT3.1.25 or the sign assertion GT3.1.26.

### GT3.1.25 — every fibre of a diffeomorphism is a singleton

- **Source:** 1280–1283.
- **Statement:** For every `y`, the diffeomorphism has exactly one preimage of `y`.
- **Needs:** Mathlib `Diffeomorph` bijectivity/inverse API (`Mathlib/Geometry/Manifold/Diffeomorph.lean:85`) and `TauCeti.degreeAtRegularValue_eq_sum` for the subsequent signed-count computation (`TauCeti/Geometry/Manifold/Degree/Basic.lean:123–127`).
- **Status:** **taken by others (existing API form).**
- **Split:** This set-theoretic fibre assertion is independent of regularity and orientation sign.

### GT3.1.26 — fibre orientation signs are `±1`

- **Source:** 1280–1283.
- **Statement:** At the preimage of a regular value of a diffeomorphism, the orientation sign is `+1` or `−1`.
- **Needs:** `TauCeti.Manifold.Orientation.orientationSign_eq_one_or_eq_neg_one` (`TauCeti/Geometry/Manifold/Orientation/Sign.lean:117–121`) and `.orientationSign_eq_one_or_eq_neg_one_of_isRegularPoint` (`TauCeti/Geometry/Manifold/Orientation/Sign.lean:188–191`); GT3.1.24.
- **Status:** **taken by others (existing API form).**
- **Split:** The possible sign values are independent of the cardinality and regularity claims.

### GT3.1.27 — signed count is independent of the chosen point

- **Source:** 1283–1285.
- **Statement:** On connected `M`, the signed count does not depend on `y`.
- **Needs:** exact `Diffeomorph.degreeAtRegularValue_eq_degreeHom` (`TauCeti/Geometry/Diffeomorphism/OrientationPreserving.lean:240–251`) and `Diffeomorph.degreeHom_eq_orientationSign` (`TauCeti/Geometry/Diffeomorphism/OrientationPreserving.lean:219–226`).
- **Status:** **taken by others.** The right-hand side of the first theorem is independent of `y`.
- **Non-vacuity:** The connectedness hypothesis is guarded by the independent disconnected target GT3.1.28; this taken connected theorem must not be cited as a witness for the disconnected case. On disconnected manifolds, only the atlas description defines `Diff⁺` globally.

### GT3.1.28 — signed count may depend on the point in a disconnected manifold

- **Source:** 1283–1286 and the concrete counterexamples at 1320–1326.
- **Statement:** Exhibit a disconnected oriented `M`, a diffeomorphism `f`, and points `y,z : M` such that `TauCeti.degreeAtRegularValue o o f y ≠ TauCeti.degreeAtRegularValue o o f z`. In the `S¹⊔S¹` witness, `f` is the identity on one summand and complex conjugation on the other: the signed counts at points of the two summands are respectively `+1` and `−1`, while the atlas description says `f` is not orientation-preserving.
- **Needs:** `TauCeti.degreeAtRegularValue` (`TauCeti/Geometry/Manifold/Degree/Basic.lean:112–115`) and additivity `TauCeti.degreeAtRegularValue_eq_add_of_isCompl_range` (`TauCeti/Geometry/Manifold/Degree/Basic.lean:220–239`); `Diffeomorph.sumCongr` and its `inl`/`inr` API (`Mathlib/Geometry/Manifold/Diffeomorph.lean:595–613`); orientations glued along `Sum.inl`/`Sum.inr` by `TauCeti.Manifold.Orientation.glue`, with preservation on both summands (`TauCeti/Geometry/Manifold/Orientation/Glue.lean:120–169`); the local-diffeomorphism inclusions `TauCeti.isLocalDiffeomorph_sumInl` and `.isLocalDiffeomorph_sumInr` (`TauCeti/Geometry/Manifold/LocalDiffeomorph/Sum.lean:41–58`); `TauCeti.circleReflection` (`TauCeti/KnotTheory/SmoothCircle.lean:88–95`); identity count `TauCeti.degreeAtRegularValue_id` (`TauCeti/Geometry/Manifold/Degree/Basic.lean:155–159`) and atlas reversal `TauCeti.Manifold.Orientation.isOrientationReversingAt_conjSphere` and conjugation count `.degreeAtRegularValue_conjSphere` (`TauCeti/Geometry/Manifold/Orientation/Sphere.lean:524–557`); `Diffeomorph.orientationPreservingSubgroup` (`TauCeti/Geometry/Manifold/Orientation/Preserving.lean:930–949`).
- **Status:** **ready — open; existing construction ingredients need to be assembled.** No standalone formal declaration of point-dependence was found. The prose claim in `TauCeti/Geometry/Diffeomorphism/OrientationPreserving.lean:42–44` is documentation, not a proof witness.
- **Non-vacuity:** The two circle computations above are required, not optional. Also attach the finite-set check for every `k≥2`: `Diff(M)` is the symmetric group `S_k` with discrete topology, using `Diffeomorph.mulEquivPermOfDiscreteTopology` and the `Equiv.swap` witness pattern (`TauCeti/Geometry/Diffeomorphism/Discrete.lean:47–84`), and explain why there is no single global degree description (README 1320–1326). This finite-set check remains separately verified evidence, not hidden under the connected theorem GT3.1.27.
- **Split:** This is an independent disconnected counterexample target. GT3.1.27 asserts constancy only on connected `M`; neither result can discharge the other.

### GT3.1.29 — chart Jacobian sign is locally constant

- **Source:** 1283–1284.
- **Statement:** The sign of the Jacobian determinant of a diffeomorphism in oriented charts is locally constant.
- **Needs:** exact `TauCeti.Manifold.Orientation.eventually_orientationSign_eq` (`TauCeti/Geometry/Manifold/Orientation/Sign.lean:226–236`); the global alternative on preconnected components `Diffeomorph.isOrientationPreservingAt_iff_of_isPreconnected` (`TauCeti/Geometry/Manifold/Orientation/Pullback.lean:442–452`).
- **Status:** **taken by others.**
- **Split:** Local constancy of Jacobian sign and constancy of the signed fibre count (GT3.1.27) are different claims.

### GT3.1.30 — multiplicativity by the chain rule

- **Source:** 1284–1285.
- **Statement:** Degree is multiplicative under composition of diffeomorphisms.
- **Needs:** `Diffeomorph.degreeHom` is a `MonoidHom` (`TauCeti/Geometry/Diffeomorphism/OrientationPreserving.lean:161–176`); direct chain-rule form `TauCeti.Manifold.Orientation.orientationSign_comp` (`TauCeti/Geometry/Manifold/Orientation/Sign.lean:196–221`) and `Diffeomorph.orientationSign_comp_diffeomorph` (`TauCeti/Geometry/Manifold/Orientation/Sign.lean:295–300`).
- **Status:** **taken by others.**

### GT3.1.31 — kernel of degree

- **Source:** 1279–1280.
- **Statement:** On closed oriented connected `M`, `Diff⁺(M)` is the kernel of `Diff(M) → {±1}`.
- **Needs:** exact `Diffeomorph.ker_degreeHom` (`TauCeti/Geometry/Diffeomorphism/OrientationPreserving.lean:228–231`) together with `degreeHom_eq_one_iff` at 189–194.
- **Status:** **taken by others.**

### GT3.1.32 — index at most two

- **Source:** 1279–1280.
- **Statement:** Consequently `Diff⁺(M)` has index at most two in `Diff(M)`.
- **Needs:** exact `Diffeomorph.index_orientationPreservingSubgroup_le_two` (`TauCeti/Geometry/Diffeomorphism/OrientationPreserving.lean:233–238`).
- **Status:** **taken by others.** Surjectivity is not asserted in general; the `S³` check belongs to 3.2 non-vacuity evidence.

### GT3.1.33 — identity component is normal

- **Source:** 1289–1290.
- **Statement:** The identity path component `Diff₀(M)` is a normal subgroup of `Diff(M)`.
- **Needs:** Mathlib `Subgroup.pathComponentOne` and `Subgroup.Normal.pathComponentOne` (`Mathlib/Topology/Connected/PathConnected.lean:395–407`); GT3.1.01.
- **Status:** **taken by others** — the generic normal-subgroup instance applies directly.
- **Split:** Normality and identification of the quotient (GT3.1.34) are separate claims.

### GT3.1.34 — quotient is the smooth mapping class group

- **Source:** 1289–1290.
- **Statement:** The quotient of the relative diffeomorphism group by its identity path component is the smooth mapping class group.
- **Needs:** exact `TauCeti.MappingClassGroup`, `.MappingClassGroup.mk`, and `.MappingClassGroup.ker_mk` (`TauCeti/Geometry/Diffeomorphism/MappingClassGroup.lean:76–105`).
- **Status:** **taken by others.** The definition explicitly uses `RelativeDiff I M ∞ (I.boundary M) ⧸ Subgroup.pathComponentOne (...)`.
- **Non-vacuity:** The `S¹` component-group check (README 1307–1311) and interval component check (1327–1329) belong here and to GT3.1.38; they are not standalone targets.

### GT3.1.35 — a diffeotopy gives a path from the identity

- **Source:** 1291–1293.
- **Statement:** Every `TauCeti.Diffeotopy` gives a path in `Diff(M)` from the identity to its final diffeomorphism.
- **Needs:** `TauCeti.Diffeotopy` (`TauCeti/Geometry/Diffeomorphism/Diffeotopy/Basic.lean:102`); exact `TauCeti.Diffeotopy.continuous_timeSlice`, `.toPath`, and `.joined_one_final` (`TauCeti/Geometry/Diffeomorphism/Diffeotopy/Path.lean:53–75`).
- **Status:** **taken by others.** The converse is deliberately not asserted: smoothing arbitrary paths is assigned to TeichmullerGeometry §0.2, not this queue.

### GT3.1.36 — orbit map of the tautological action

- **Source:** 1296–1297.
- **Statement:** The tautological orbit/evaluation map of `Diff(M)` at a point is continuous.
- **Needs:** `Diffeomorph.applyMulAction` (`TauCeti/Geometry/Diffeomorphism/Action.lean:66–73`); `Diffeomorph.applyContinuousSMul` (`TauCeti/Geometry/Diffeomorphism/Evaluation.lean:49–55`); point evaluation GT3.1.14.
- **Status:** **taken by others** — exact continuous-action API. This does not assert openness of orbits or existence of local sections.

### GT3.1.37 — degree is a continuous homomorphism to a discrete group

- **Source:** 1298–1299.
- **Statement:** For closed oriented connected `M`, the degree homomorphism is continuous from `Diff(M)` to the discrete group `{±1}`.
- **Needs:** exact `Diffeomorph.continuous_degreeHom` (`TauCeti/Geometry/Diffeomorphism/OrientationPreserving.lean:265–277`), with compactness and preconnectedness from 82–93,152–154.
- **Status:** **taken by others** — codomain is `ℤˣ` with its discrete topology.
- **Non-vacuity:** The `S³` reflection making degree surjective (README 1377–1379) is attached here and to GT3.2.13; rotations and reflection on `S¹` (1309–1311) also apply.

### GT3.1.38 — `Diff⁺(M)` is a union of degree-one components

- **Source:** 1298–1299.
- **Statement:** On connected `M`, `Diff⁺(M)` is the union of the components of `Diff(M)` on which degree is `+1`.
- **Needs:** GT3.1.21, GT3.1.31 and GT3.1.37; `Diffeomorph.isClopen_orientationPreservingSubgroup` (`TauCeti/Geometry/Diffeomorphism/OrientationPreserving.lean:141–148`); `Diffeomorph.continuous_degreeHom` (`TauCeti/Geometry/Diffeomorphism/OrientationPreserving.lean:268–277`).
- **Status:** **ready — open; existing API witness needed.** The module documentation draws this conclusion (`TauCeti/Geometry/Diffeomorphism/OrientationPreserving.lean:39–40`), but no named declaration of the components statement was found. Do not confuse this with the stronger `S¹` computation, which follows from existing `TauCeti.orthogonalToDiffCircleHomotopyEquiv` and is only non-vacuity evidence.
- **Split:** This component-level conclusion is separate from continuity of degree and from the kernel/index theorems.

## 3.2 Smooth families and the reference inclusion (README 1339–1386)

### GT3.2.01 — jointly smooth families are continuous

- **Source:** 1341–1344.
- **Statement:** `Diffeomorph.ofSmoothFamily` sends a family `F : P → Diff(M)` whose adjoint `P × M → M` is jointly smooth to a continuous map `P → Diff(M)`.
- **Needs:** exact `ContMDiff.continuous_diffeomorphWeakWhitney`, `Diffeomorph.ofSmoothFamily`, and `.ofSmoothFamily_apply` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:135–157`); `Diffeomorph.continuousEval_weakWhitney` (`TauCeti/Geometry/Diffeomorphism/Evaluation.lean:42–47`).
- **Status:** **taken by others.** Only this direction is implemented; the source explicitly reserves the characterization and the failure of a general converse for separate targets.

### GT3.2.02 — adjoints of continuous families are continuous

- **Source:** 1341–1344.
- **Statement:** For every continuous map `P → Diff(M)`, its adjoint `P × M → M` is continuous.
- **Needs:** `Diffeomorph.continuousEval_weakWhitney` (`TauCeti/Geometry/Diffeomorphism/Evaluation.lean:42–47`); Mathlib `ContinuousMap.continuous_uncurry_of_continuous` (`Mathlib/Topology/CompactOpen.lean:515–524`).
- **Status:** **taken by others (direct evaluation-uncurrying witness).** This says nothing about smoothness of the adjoint.
- **Split:** Continuity of the adjoint is separate from the bijection characterization GT3.2.03 and the counterexample GT3.2.04.

### GT3.2.03 — characterization of the image by smooth adjoints

- **Source:** 1341–1345.
- **Statement:** `ofSmoothFamily` is a bijection from jointly smooth families onto those continuous maps `P → Diff(M)` whose adjoint `P × M → M` is smooth.
- **Needs:** `Diffeomorph.ofSmoothFamily` and `.ofSmoothFamily_apply` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:148–157`); GT3.2.02; Mathlib `ContinuousMap.continuous_uncurry_of_continuous` (`Mathlib/Topology/CompactOpen.lean:515–524`).
- **Status:** **ready — open; existing API witness needed.** The implementation packages a proof of continuity but does not contain a bijection theorem or a bundled smooth-families equivalence.
- **Split:** Surjectivity onto the smooth-adjoint subspace does not include the negative claim for arbitrary continuous maps (GT3.2.04).

### GT3.2.04 — not every continuous family has a smooth adjoint

- **Source:** 1343–1345.
- **Statement:** Not every continuous map `P → Diff(M)` lies in the image of `ofSmoothFamily`.
- **Needs:** GT3.2.01–GT3.2.02; `Diffeomorph.continuousEval_weakWhitney` (`TauCeti/Geometry/Diffeomorphism/Evaluation.lean:42–47`); circle rotations `TauCeti.circleRotationHom` (`TauCeti/KnotTheory/SmoothCircle.lean:71–86`).
- **Status:** **ready — open.** A specific counterexample is required, not an appeal to the missing converse theorem.
- **Non-vacuity:** Use the prescribed `F(t,z)=e^{i|t|}z` on `S¹` (README 1365–1367): it is continuous into `Diff(S¹)` but not smooth in `t`, as detected by evaluation.

### GT3.2.05 — compact-open topology on smooth families is coarser than joint `C∞`

- **Source:** 1345–1347.
- **Statement:** For compact `P` and compact `M`, the compact-open topology on `C(P,Diff(M))`, restricted to smooth families, is coarser than the joint weak-Whitney `$C^\infty$` topology of their adjoints.
- **Needs:** `Diffeomorph.continuousEval_weakWhitney` (`TauCeti/Geometry/Diffeomorphism/Evaluation.lean:42–47`); `ContMDiffMap.forgetManifoldWeakWhitney` (`TauCeti/Geometry/Manifold/ContMDiffMap/Chart/Evaluation.lean:245–253`); `ContMDiffMap.manifoldWeakWhitneyTopology` (`TauCeti/Geometry/Manifold/ContMDiffMap/Chart/Topology.lean:82–84`); Mathlib `ContinuousMap.compactOpen` (`Mathlib/Topology/CompactOpen.lean:54–60`).
- **Status:** **ready — open.** Both topologies have existing definitions; no induced-topology comparison on smooth families was found.
- **Split:** The comparison `≤` and strictness `≠` are separate rows GT3.2.05/GT3.2.06. The source's phrase “inverse not claimed continuous” is not used to hide the positive coarseness assertion.

### GT3.2.06 — the topology comparison is strict

- **Source:** 1345–1347.
- **Statement:** For the smooth-family subspaces in GT3.2.05, compact-open convergence does not imply joint `$C^\infty$` convergence of adjoints; hence the compact-open-induced topology is **strictly** coarser and the inverse comparison is not continuous.
- **Needs:** the topology declarations `ContMDiffMap.manifoldWeakWhitneyTopology` (`TauCeti/Geometry/Manifold/ContMDiffMap/Chart/Topology.lean:82–84`) and compact-open topology (`Mathlib/Topology/CompactOpen.lean:54–60`).
- **Status:** **ready — open.** No strictness or noncontinuity theorem was found.
- **Non-vacuity:** Attach `F_k(θ,z)=exp(i sin(kθ)/k)z` on `S¹×S¹`: convergence to the identity in `C(S¹,Diff(S¹))`, but `∂_θ F_k(0,z)=iz` for every `k` (README 1368–1369).

### GT3.2.07 — orthogonal reference homomorphism

- **Source:** 1347–1350 and 1354–1356.
- **Statement:** Define the reference inclusion `O(n+1) → Diff(Sⁿ)` by restricting linear isometries to the unit sphere; it is a group homomorphism.
- **Needs:** exact `TauCeti.orthogonalToDiffSphere` (`TauCeti/Geometry/Diffeomorphism/Sphere.lean:294–301`); `LinearIsometryEquiv.unitSphereDiffHom` (`TauCeti/Geometry/Diffeomorphism/Sphere.lean:165–180`); Mathlib `Matrix.orthogonalGroup` (`Mathlib/LinearAlgebra/UnitaryGroup.lean:322`).
- **Status:** **taken by others.** The native continuous-map packaging is a separate row GT3.2.11.

### GT3.2.08 — continuity of the reference inclusion

- **Source:** 1348–1350.
- **Statement:** `TauCeti.orthogonalToDiffSphere n ∞` is continuous for the weak Whitney topology on `Diff(Sⁿ)`.
- **Needs:** exact `TauCeti.continuous_orthogonalToDiffSphere` (`TauCeti/Geometry/Diffeomorphism/Sphere.lean:351–358`); `Diffeomorph.weakWhitneyTopology` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:88–95`).
- **Status:** **taken by others.**

### GT3.2.09 — injectivity of the reference inclusion

- **Source:** 1349–1350 and 1355–1357.
- **Statement:** `orthogonalToDiffSphere` and its underlying `LinearIsometryEquiv.unitSphereDiffHom` are injective.
- **Needs:** exact `TauCeti.orthogonalToDiffSphere_injective` (`TauCeti/Geometry/Diffeomorphism/Sphere.lean:344–349`) and `LinearIsometryEquiv.unitSphereDiffHom_injective` (`TauCeti/Geometry/Diffeomorphism/Sphere.lean:183–192`).
- **Status:** **taken by others.**
- **Split:** Injectivity is kept independent of continuity and closed embedding to avoid treating a continuous injection as already closed.

### GT3.2.10 — reference inclusion is a closed embedding

- **Source:** 1350–1352.
- **Statement:** `O(n+1) → Diff(Sⁿ)` is a closed embedding, using compactness of `O(n+1)` and Hausdorffness of `Diff(Sⁿ)`.
- **Needs:** exact `TauCeti.isClosedEmbedding_orthogonalToDiffSphere` (`TauCeti/Geometry/Diffeomorphism/Sphere.lean:360–367`); `TauCeti.continuous_orthogonalToDiffSphere` and `.orthogonalToDiffSphere_injective` (`TauCeti/Geometry/Diffeomorphism/Sphere.lean:344–358`); Mathlib `Continuous.isClosedEmbedding` (`Mathlib/Topology/Separation/Hausdorff.lean:679–686`) and `Topology.IsClosedEmbedding` (`Mathlib/Topology/Defs/Induced.lean:159`); `Diffeomorph.t2Space_weakWhitney` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:129–133`).
- **Status:** **taken by others.** This is already implemented and must not enter the open queue.

### GT3.2.11 — native continuous reference map

- **Source:** 1354–1357.
- **Statement:** Package the same inclusion as `TauCeti.continuousOrthogonalToDiffSphere n ∞ : C(O(n+1),Diff(Sⁿ))`.
- **Needs:** exact `TauCeti.continuousOrthogonalToDiffSphere` and `.continuousOrthogonalToDiffSphere_apply` (`TauCeti/Geometry/Diffeomorphism/Sphere.lean:369–383`).
- **Status:** **taken by others.** This is a packaging target, not a second proof of GT3.2.10.

### GT3.2.12 — continuous reference map is a closed embedding of topological groups

- **Source:** 1356–1358.
- **Statement:** The native continuous map in GT3.2.11 is a closed embedding between the topological groups `O(n+1)` and `Diff(Sⁿ)`, with its underlying group homomorphism supplied by `orthogonalToDiffSphere`.
- **Needs:** GT3.2.07–GT3.2.11; `TauCeti.isClosedEmbedding_orthogonalToDiffSphere` (`TauCeti/Geometry/Diffeomorphism/Sphere.lean:360–367`); Mathlib `Continuous.isClosedEmbedding` (`Mathlib/Topology/Separation/Hausdorff.lean:683–686`); `Diffeomorph.isTopologicalGroup` (`TauCeti/Geometry/Diffeomorphism/Inversion.lean:249–255`).
- **Status:** **taken by others (direct package equivalent).** The raw underlying-map theorem and definitional equality at `Sphere.lean:375–383` are the existing witnesses.
- **Split:** This row audits the bundled continuous-form statement separately from GT3.2.10; its proof is only transport of packaging.
- **Non-vacuity:** The reflection check on `O(2)` (README 1370–1372) attaches here and to GT3.2.13, not to a new standalone example target.

### GT3.2.13 — image in `Diff⁺(Sⁿ)` is exactly `SO(n+1)`

- **Source:** 1357–1358.
- **Statement:** For `n≥1`, an orthogonal transformation maps into `Diff⁺(Sⁿ)` under the reference inclusion **if and only if** it belongs to `SO(n+1)`.
- **Needs:** `TauCeti.orthogonalToDiffSphere` and `TauCeti.continuousOrthogonalToDiffSphere` (`TauCeti/Geometry/Diffeomorphism/Sphere.lean:294–301,369–383`); `Diffeomorph.orientationPreservingSubgroup` (`TauCeti/Geometry/Manifold/Orientation/Preserving.lean:930–949`); GT3.1.23 and GT3.1.31; `Orientation.isOrientationPreservingAt_unitSphereEquiv` and `.isOrientationReversingAt_unitSphereEquiv` (`TauCeti/Geometry/Manifold/Orientation/Sphere.lean:252–272`); Mathlib `Matrix.specialOrthogonalGroup` and `.mem_specialOrthogonalGroup_iff` (`Mathlib/LinearAlgebra/UnitaryGroup.lean:334–352`); `TauCeti.joined_orthogonalToDiffSphere_iff` is related component evidence (`TauCeti/Geometry/Diffeomorphism/Sphere/Isotopy.lean:94–103`).
- **Status:** **ready — open; existing orientation API witness needed.** No exact equivalence between the image and `SO(n+1)` was found. The component theorem is not a substitute for the subgroup statement.
- **Non-vacuity:** Attach reflection (README 1370–1372), antipodal degree `(-1)^(n+1)` (1373–1376), and surjective degree on `S³` (1377–1379). Existing antipodal support is `TauCeti.Manifold.Orientation.degreeAtRegularValue_neg_sphere` and `.degree_neg_sphere` (`TauCeti/Geometry/Manifold/Orientation/Sphere.lean:398–418`).

### GT3.2.14 — every continuous family is homotopic to a smooth family

- **Source:** 1358–1363.
- **Statement:** For `P` a compact manifold and `M` compact, every continuous map `P → Diff(M)` is homotopic to `Diffeomorph.ofSmoothFamily` applied to a jointly smooth family. Endpoint-fixed smoothing of a path is not included.
- **Needs:** `Diffeomorph.ofSmoothFamily` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:148–157`); Mathlib `ContinuousMap.Homotopy` (`Mathlib/Topology/Homotopy/Basic.lean:81`); the topology and evaluation API of Layer 3.1; Whitney approximation `ContinuousMap.exists_contMDiff_homotopicRel` for compact targets (`TauCeti/Geometry/Manifold/SmoothApprox/Basic.lean:288–303`); openness of diffeomorphisms in the weak-Whitney map space `Diffeomorph.isOpen_range_toContMDiffMap` (`TauCeti/Geometry/Diffeomorphism/Open.lean:374–383`).
- **Status:** **ready — open.** These are genuine available dependencies; the ordinary Whitney approximation theorem alone is not claimed to finish the proof because the entire homotopy must remain in diffeomorphisms.
- **Split:** Homotopic approximation is separate from exact image membership GT3.2.03 and from the counterexample GT3.2.04. Endpoint-fixed path smoothing remains with TeichmullerGeometry §0.2.

## 3.3 Isotopy extension (README 1388–1433)

### GT3.3.01 — embedding space and its weak `C∞` subspace topology

- **Source:** 1390–1392.
- **Statement:** For compact `N` and boundaryless `M`, define `Emb(N,M)` as smooth embeddings and give it the subspace topology induced by `toContMDiffMap` from the weak `$C^\infty$` topology on `C^∞⟮I,N;J,M⟯`. Provide public coercion/membership and induced-topology API plus a concrete identity/open-inclusion witness where applicable.
- **Needs:** existing bundled type `TauCeti.SmoothEmbedding` and `.toContMDiffMap` (`TauCeti/Geometry/Manifold/SmoothEmbedding/Basic.lean:128–164`); `ContMDiffMap` (`Mathlib/Geometry/Manifold/ContMDiffMap.lean:37–45`); `ContMDiffMap.manifoldWeakWhitneyTopology` (`TauCeti/Geometry/Manifold/ContMDiffMap/Chart/Topology.lean:82–84`).
- **Status:** **ready — open definition (priority prerequisite).** The bundled smooth-embedding type and weak topology exist, but `rg` found no topology instance on `TauCeti.SmoothEmbedding` and no `Emb(N,M)` abbreviation with this subspace topology. Do not substitute compact-open topology.
- **Split:** The type/topology interface is independent of the restriction map and all fibration assertions.

### GT3.3.02 — compactly supported diffeomorphism group `Diff_c(M)`

- **Source:** 1402–1405.
- **Statement:** Define compactly supported diffeomorphisms of `M`, with their group structure and a topology making composition, inversion, and the restriction map continuous. Membership requires a compact `K` outside which the diffeomorphism is the identity. Expose construction/elimination, identity, composition/inverse support bounds, and membership in the fixing subgroup for `Kᶜ`, without assuming `CompactSpace M`.
- **Needs:** `TauCeti.Diff` and its group operations (`TauCeti/Geometry/Diffeomorphism/Group.lean:67–113,275–277`); `Diffeomorph.fixingSubgroup` (`TauCeti/Geometry/Diffeomorphism/FixingSubgroup/Basic.lean:72–80`); existing compact-support convention for diffeotopies in `TauCeti.SmoothIsotopy.exists_diffeotopy_apply_eq` (`TauCeti/Geometry/Manifold/SmoothIsotopy/Extension.lean:151–164`); **a topology on compactly supported diffeomorphisms of arbitrary boundaryless `M`, with continuous composition and inversion, compatible with compactly supported diffeotopies and suitable for the intended local sections of the restriction fibration (not an ad hoc discrete topology).** The existing `Diffeomorph.weakWhitneyTopology` requires `[CompactSpace M]` (`TauCeti/Geometry/Diffeomorphism/Topology.lean:86–93`), and `Diffeomorph.isTopologicalGroup` requires compact source and target (`TauCeti/Geometry/Diffeomorphism/Inversion.lean:220–255`).
- **Status:** **waiting: a general-`M` topology and continuity formulation for `Diff_c(M)`.** Only `N` is compact in §3.3; adding `[CompactSpace M]` would be an impermissible hypothesis change. An algebraic subgroup by itself is insufficient for GT3.3.03–GT3.3.09. The identity, composition and inverse support bounds can use the existing group API, but the required topology/continuity interface is not currently available.
- **Split:** This definition is separate from the embedding-space topology GT3.3.01 so the two interfaces can land and be checked independently.

### GT3.3.03 — compact-support restriction map construction

- **Source:** 1402–1404.
- **Statement:** For an embedding `e:N→M`, define `Diff_c(M) → Emb(N,M)` by `g ↦ g∘e`.
- **Needs:** GT3.3.01 and GT3.3.02; `TauCeti.SmoothEmbedding.transDiffeomorph` and its application/coercion API (`TauCeti/Geometry/Manifold/SmoothEmbedding/Diffeomorph.lean:315–333`).
- **Status:** **waiting: the `Emb(N,M)` type/topology and `Diff_c(M)` interfaces (GT3.3.01–GT3.3.02) are not yet present.**
- **Split:** The map construction is separate from its continuity GT3.3.04 and all fibration assertions.

### GT3.3.04 — continuity of the compact-support restriction map

- **Source:** 1402–1404.
- **Statement:** The restriction map `g↦g∘e` in GT3.3.03 is continuous for the specified subspace topologies.
- **Needs:** GT3.3.03; `ContMDiffMap.continuous_postcomp_manifoldWeakWhitney` (`TauCeti/Geometry/Manifold/ContMDiffMap/Chart/Comp.lean:201–206`); the induced embedding topology from GT3.3.01.
- **Status:** **waiting: the restriction-map construction GT3.3.03 and its interface prerequisites.** The postcomposition theorem applies only after those definitions are fixed.
- **Split:** Continuity is independent of existence of local sections, orbit openness and principal local triviality.

### GT3.3.05 — continuous local sections onto the orbit

- **Source:** 1402–1405.
- **Statement:** Near `e`, the restriction map `Diff_c(M) → Emb(N,M)`, `g↦g∘e`, has continuous local sections onto its orbit.
- **Needs:** GT3.3.04; Layer 1.5 tubular-neighbourhood API `TauCeti.SmoothEmbedding.exists_isTubularNeighborhood_subset` (`TauCeti/Geometry/Manifold/TubularNeighborhood/Existence.lean:119–141`) and `TauCeti.IsTubularNeighborhood` (`TauCeti/Geometry/Manifold/TubularNeighborhood/Basic.lean:50`); `TauCeti.Diffeotopy` (`TauCeti/Geometry/Diffeomorphism/Diffeotopy/Basic.lean:102`); `TauCeti.SmoothEmbedding` (`TauCeti/Geometry/Manifold/SmoothEmbedding/Basic.lean:134–140`).
- **Status:** **waiting: the compact-support restriction map GT3.3.04 (and hence GT3.3.01–GT3.3.02).** The point-evaluation local sections in `TauCeti/Geometry/Diffeomorphism/LocalSection.lean:83–111` are related but do not prove sections on `Emb(N,M)`.
- **Non-vacuity:** Rotation `F_t(z)=e^{it}z` and radial dilation `F_t(z)=(1+t)z`, with compactly supported ambient cutoffs, are required concrete witnesses (README 1427–1429).
- **Split:** Local sections, orbit openness GT3.3.06 and equivariant trivializations GT3.3.07 can each change status independently.

### GT3.3.06 — the restriction orbit is open

- **Source:** 1404–1405.
- **Statement:** The orbit of `e` under postcomposition by `Diff_c(M)` is open in `Emb(N,M)`.
- **Needs:** GT3.3.04 and the local-section conclusion GT3.3.05; the specified embedding topology GT3.3.01; tubular-neighbourhood dependency Layer 1.5 as located in GT3.3.05.
- **Status:** **waiting: GT3.3.05 (continuous local sections onto the orbit) and its interface prerequisites.** The point-orbit result `TauCeti.isOpen_orbit_diffeomorph` (`TauCeti/Geometry/Diffeomorphism/Homogeneity.lean:72`) concerns orbits in `M`, not embedding orbits.

### GT3.3.07 — locally trivial principal restriction bundle

- **Source:** 1405–1407.
- **Statement:** The restriction map is a locally trivial principal bundle whose fibre is the compactly supported diffeomorphisms fixing `e(N)` pointwise.
- **Needs:** GT3.3.04–GT3.3.06; `Diffeomorph.fixingSubgroup` (`TauCeti/Geometry/Diffeomorphism/FixingSubgroup/Basic.lean:72–80`); `Bundle.Trivialization` pattern and right-equivariance in `TauCeti.exists_trivialization_diffeomorph_apply` (`TauCeti/Geometry/Diffeomorphism/LocalSection.lean:113–138`); Layer 1.5 as located in GT3.3.05.
- **Status:** **waiting: the restriction local sections/orbit API GT3.3.05–GT3.3.06 and GT3.3.01–GT3.3.04.** The existing point-evaluation principal bundle is not a proof of the embedding restriction fibration.
- **Split:** Principal equivariance and fibre identification are retained with the bundle statement, while bare local sections and openness remain separate rows.

### GT3.3.08 — relative isotopy extension on a constant open region

- **Source:** 1409–1411.
- **Statement:** In the pinned compact-set smooth isotopy extension (`1≤m`, `m+1≤n`), the extending diffeotopy may be taken to be the identity on an open set where the family is constant, by cutting off the extended velocity field with a partition of unity.
- **Needs:** `TauCeti.SmoothIsotopy.exists_diffeotopy_apply_eq` (`TauCeti/Geometry/Manifold/SmoothIsotopy/Extension.lean:151–164`); stronger fixed-closed-set form `TauCeti.SmoothIsotopy.exists_diffeotopy_apply_eq_of_forall_notMem` (`TauCeti/Geometry/Manifold/SmoothIsotopy/Extension.lean:86–103`); `TauCeti.Diffeotopy` (`TauCeti/Geometry/Diffeomorphism/Diffeotopy/Basic.lean:102`).
- **Status:** **ready — open; existing relative-extension API witness needed.** Current main already proves the fixed-closed-set form, so this should not be made to wait on the restriction fibration unless the exact constant-open-region formulation requires it. Compare the constancy/open-set hypotheses literally before closing the target.
- **Split:** This relative form is not folded into the excluded pinned compact-set isotopy extension, nor into continuous path lifting GT3.3.09.

### GT3.3.09 — continuous path lifting

- **Source:** 1412–1414.
- **Statement:** Every continuous path in `Emb(N,M)` is covered by a continuous path in `Diff_c(M)` through the restriction map.
- **Needs:** the principal restriction bundle GT3.3.07 and local sections GT3.3.05; `TauCeti.Diffeotopy` (`TauCeti/Geometry/Diffeomorphism/Diffeotopy/Basic.lean:102`) is related smooth-path API but does not by itself lift arbitrary continuous paths.
- **Status:** **waiting: the restriction fibration GT3.3.07.**
- **Split:** Path lifting is a consequence distinct from the relative smooth extension GT3.3.08 and the finite-CW-pair property GT3.3.10.

### GT3.3.10 — homotopy lifting for finite CW pairs

- **Source:** 1412–1414.
- **Statement:** More generally, the restriction map has the homotopy lifting property for finite CW pairs.
- **Needs:** GT3.3.07; generic local-triviality-to-Hurewicz-lifting pattern `TauCeti.hasHomotopyLiftingProperty_of_exists_trivialization` (`TauCeti/Topology/Homotopy/HurewiczFibration/LocallyTrivial.lean:128–135`); Mathlib `ContinuousMap.Homotopy` (`Mathlib/Topology/Homotopy/Basic.lean:81`).
- **Status:** **waiting: the restriction fibration GT3.3.07, with its relative lifting/finite-CW formulation made explicit.** Do not claim the generic mapping-space restriction theorem `TauCeti/Topology/MappingSpace/Fibration.lean`, which concerns compact-open maps along closed cofibrations, as this smooth-embedding fibration.
- **Split:** This stronger lifting statement is independent of the one-dimensional path case GT3.3.09.

### GT3.3.11 — oriented disc theorem for arbitrary centres

- **Source:** 1415–1419.
- **Statement:** Two orientation-preserving smooth embeddings of the **closed** disc `Dⁿ` into a connected oriented `n`-manifold are ambient isotopic, with arbitrary centres. Use the pinned homogeneity lemma and common-centre disc theorem; orientation is essential.
- **Needs:** pinned common-centre `TauCeti.SmoothEmbedding.exists_smoothIsotopy_of_det_chartAt_mul_pos` and ambient form `.exists_diffeotopy_eqOn_of_det_chartAt_mul_pos` (`TauCeti/Geometry/Manifold/SmoothIsotopy/DiscTheorem.lean:100–112,154–167`); homogeneity `TauCeti.exists_diffeotopy_final_apply_eq` (`TauCeti/Geometry/Diffeomorphism/Diffeotopy/Homogeneity.lean:135`); `TauCeti.SmoothIsotopy.exists_diffeotopy_apply_eq` (`TauCeti/Geometry/Manifold/SmoothIsotopy/Extension.lean:156–164`); closed-disc instance `TauCeti.instIsManifoldClosedBall` (`TauCeti/Geometry/Manifold/Instances/ClosedBall/Basic.lean:265–267`) and `TauCeti.orientable_closedBall` (`TauCeti/Geometry/Manifold/Orientation/ClosedBall.lean:75–81`); `TauCeti.Orientable` (`TauCeti/Geometry/Manifold/Orientation/Basic.lean:419–422`).
- **Status:** **ready — open; whole-model-space API witness needed.** Current `TauCeti.SmoothEmbedding.exists_diffeotopy_eqOn_of_isOrientationPreservingAt` (`TauCeti/Geometry/Manifold/SmoothIsotopy/Orientation.lean:213–228`) proves arbitrary centres for embeddings `E→M` and compact subsets `A⊂E`. Its source model is `𝓘(ℝ,E)`, not the closed ball's `𝓡∂ n`; it is not an exact duplicate of this target.
- **Non-vacuity:** The embeddings `x↦x` and `x↦−x` of `D¹` into `ℝ` are not ambient isotopic (README 1421–1423). This check guards the orientation hypothesis.
- **Split:** This is kept apart from the explicitly excluded common-centre theorem and from the restriction-fibration consequences; its arbitrary-centre statement can change status independently.

## Explicit exclusions and duplicate-work guards

1. **Not planned again (README 1392–1401).** No target row re-proves compact-set smooth isotopy extension, `TauCeti.smoothAmbientIsotopic_iff_smoothIsotopic`, the homogeneity lemma, or the common-centre disc theorem. Their exact current locations are retained only as dependencies:
   - `TauCeti.SmoothIsotopy.exists_diffeotopy_apply_eq` (`TauCeti/Geometry/Manifold/SmoothIsotopy/Extension.lean:151–164`);
   - `TauCeti.smoothAmbientIsotopic_iff_smoothIsotopic` (`TauCeti/Geometry/Manifold/SmoothIsotopy/Extension.lean:189–195`);
   - `TauCeti.exists_diffeotopy_final_apply_eq` (`TauCeti/Geometry/Diffeomorphism/Diffeotopy/Homogeneity.lean:135`);
   - `TauCeti.SmoothEmbedding.exists_smoothIsotopy_of_det_chartAt_mul_pos` and `.exists_diffeotopy_eqOn_of_det_chartAt_mul_pos` (`TauCeti/Geometry/Manifold/SmoothIsotopy/DiscTheorem.lean:107–167`).
2. **Checks/examples.** None receives its own GT queue ID. The ownership table below attaches every check to its target(s) as required non-vacuity evidence.
3. **Other roadmaps.** Smoothing a general continuous path in `Diff(M)` into a smooth isotopy, and endpoint-fixed path smoothing (README 1291–1293, 1362–1363), are explicitly assigned to TeichmullerGeometry §0.2 and are not made prerequisites here. The negative “need not be a smooth isotopy” assertion itself is covered by the non-smooth-family counterexample GT3.2.04, so it is not lost.
4. **Unassigned Layer 3 material.** Cerf/Smale, the square, `Diff(S²) ≃ O(3)`, and all material outside §§3.1–3.3 are omitted even when they occur in the global STATUS file.
5. **Point evaluation is not restriction.** `TauCeti.exists_trivialization_diffeomorph_apply` is a principal bundle for `Diff(M) → M` at one point (`TauCeti/Geometry/Diffeomorphism/LocalSection.lean:113–151`). It is related API, not a completed `Diff_c(M) → Emb(N,M)` restriction fibration.
6. **Whole model space is not a closed disc.** `TauCeti.SmoothEmbedding.exists_diffeotopy_eqOn_of_isOrientationPreservingAt` is not used to mark GT3.3.11 complete because its source type and model-with-corners structure differ from the roadmap's closed `Dⁿ`.

## Checks ownership matrix (non-vacuity, not standalone proofs)

| README lines | Check | Owning target(s) and audit instruction |
|---|---|---|
| 1302–1304 | `$C^1$` convergence on `S¹`, second derivative of sup norm 1 | **GT3.1.08**; also guards the regularity in **GT3.1.04**. Required derivative-counterexample evidence. |
| 1305–1306 | `S⁰`, two diffeomorphisms inside four continuous maps | **GT3.1.09–GT3.1.11**; positive-dimensional hypothesis of **GT3.1.08**. |
| 1307–1308 | Components of `Diff(S¹)` | **GT3.1.34, GT3.1.38**. Existing `TauCeti.orthogonalToDiffCircleHomotopyEquiv` (`TauCeti/Geometry/Diffeomorphism/Sphere/Circle.lean:256–273`) may be consumed as evidence. |
| 1309–1311 | Rotations/reflection and quotient of order two | **GT3.1.20, GT3.1.31–GT3.1.32, GT3.1.37–GT3.1.38**. Constructors are at `TauCeti/KnotTheory/SmoothCircle.lean:71–115`. |
| 1312–1319 | Smooth rotation family on compact `S¹`; weak/strong difference for noncompact `ℝ` | **GT3.1.01, GT3.1.04, GT3.2.01**. Existing vector-valued strong/weak counterexample is at `TauCeti/Geometry/Manifold/ContMDiffMap/Chart/Strong.lean:473–531`; do not overgeneralize it to manifold targets. |
| 1320–1326 | Finite sets; disconnected sources and point-dependent count | **GT3.1.09, GT3.1.23–GT3.1.28**. Permutation-group API is `TauCeti/Geometry/Diffeomorphism/Discrete.lean:47–76`. |
| 1327–1329 | `Diff(D¹,∂D¹)` and components of `Diff(D¹)` | **GT3.1.18, GT3.1.34, GT3.1.38**. The existing interval contraction is `TauCeti.contractibleSpace_nhdsFixingSubgroup_Icc` (`TauCeti/Geometry/Diffeomorphism/Interval.lean:347–352`); compare its neighbourhood-fixing subgroup with the exact boundary-fixing statement before using it. |
| 1365–1367 | Non-smooth `|t|` rotation family | **GT3.2.04**, and the smooth-adjoint side of **GT3.2.03**. |
| 1368–1369 | `exp(i sin(kθ)/k)` family | **GT3.2.05–GT3.2.06**. Required strictness/noncontinuity witness. |
| 1370–1372 | Reflection on `O(2)` | **GT3.2.12–GT3.2.13**, with components evidence for **GT3.1.38**. |
| 1373–1376 | Antipodal degree and parity | **GT3.2.13**, plus **GT3.1.23, GT3.1.27**. Existing formulas are at `TauCeti/Geometry/Manifold/Orientation/Sphere.lean:398–418`. |
| 1377–1379 | Surjective degree on `S³` | **GT3.1.37, GT3.2.13**; must not be weakened to “index at most two”. |
| 1421–1423 | Identity versus `x↦−x` on `D¹` | **GT3.3.11**. Required orientation-hypothesis counterexample. |
| 1424–1426 | Shrinking local trefoil is only `$C^0$` | **GT3.3.05–GT3.3.10**. Required warning that neither smooth/`$C^1$` form applies; no `$C^0$` weakening is allowed. |
| 1427–1429 | Rotation and compactly cut-off radial dilation | **GT3.3.05, GT3.3.08–GT3.3.09**. Concrete downstream section/lifting witnesses. |

## STATUS reconciliation against current `tauceti/main`

The generated STATUS (`STATUS.md:1–5,31–33`) says that Layer 3 has the degree homomorphism/kernel and lacks the compact-open comparison and restriction fibration. The current-source audit gives the following more granular conclusion.

| STATUS/topic | Current evidence and disposition |
|---|---|
| Degree homomorphism with kernel `Diff⁺` | **Already present:** `Diffeomorph.degreeHom`, `.ker_degreeHom`, `.index_orientationPreservingSubgroup_le_two`, `.degreeAtRegularValue_eq_degreeHom`, `.continuous_degreeHom` (`TauCeti/Geometry/Diffeomorphism/OrientationPreserving.lean:154–277`). GT3.1.23–GT3.1.32 and GT3.1.37 are therefore `taken by others`. |
| Compact-open comparison | **Still open, but split.** Generic weak-to-compact-open forgetful continuity exists at the `ContMDiffMap` level (`TauCeti/Geometry/Manifold/ContMDiffMap/Chart/Evaluation.lean:245–253`). No exact positive-dimensional non-embedding theorem or zero-dimensional discreteness/embedding theorem was found. GT3.1.06–GT3.1.11 remain the queue; GT3.1.08 is the central hard item. |
| Closed reference embedding | **Already present, not a STATUS gap:** `TauCeti.isClosedEmbedding_orthogonalToDiffSphere` (`TauCeti/Geometry/Diffeomorphism/Sphere.lean:360–367`). GT3.2.10–GT3.2.12 are duplicates if re-queued as proofs. The exact `Diff⁺`/`SO` image equivalence is different and remains open at GT3.2.13. |
| Restriction fibration | **Still open.** Current local sections and principal trivializations are for point evaluation (`TauCeti/Geometry/Diffeomorphism/LocalSection.lean:83–151`), not embeddings. The smooth-embedding subtype has no located weak-Whitney topology instance, and no compactly supported diffeomorphism group interface was located. Prioritize GT3.3.01–GT3.3.04, then GT3.3.05–GT3.3.07 and lifting consequences. |
| Relative isotopy extension | The source contains a stronger fixed-closed-set theorem (`TauCeti/Geometry/Manifold/SmoothIsotopy/Extension.lean:86–103`). It supplies an immediate API route for GT3.3.08 but must not be used to hide the roadmap's exact constant-open-region hypotheses. |
| Arbitrary-centre disc theorem | A whole-model-space form is present (`TauCeti/Geometry/Manifold/SmoothIsotopy/Orientation.lean:213–228`). It does **not** subsume the exact closed-`Dⁿ` statement GT3.3.11. |
| Smale interval, `Diff(S¹) ≃ O(2)`, square, `Diff(S²) ≃ O(3)` | These are not assigned statement targets in §§3.1–3.3. The first two may be consumed for the Checks at `TauCeti/Geometry/Diffeomorphism/Interval.lean` and `TauCeti/Geometry/Diffeomorphism/Sphere/Circle.lean:256–273`; the latter two remain outside this inventory. |

**Changes since the STATUS pin.** `git diff --name-status 065d36b…29f3df25 -- TauCeti/Geometry/Diffeomorphism TauCeti/Geometry/Manifold/SmoothIsotopy TauCeti/Geometry/Manifold/SmoothEmbedding TauCeti/Geometry/Manifold/Orientation TauCeti/Geometry/Manifold/Degree` reports only:

- `M TauCeti/Geometry/Manifold/Orientation/Quotient.lean` (additive quotient orientation);
- `M TauCeti/Geometry/Manifold/SmoothEmbedding/LocalDiffeomorph.lean` (corestriction differential and range lemmas).

No remaining assigned STATUS item became fully subsumed between those two revisions. The already-present closed reference embedding and degree API are duplicate-work guards independently of that short interval. The additional `programme` diff contains no Layer 3 files, so it changes none of these statuses.

## Dependency graph and queue totals

- **63 independent target rows:** **36 taken by others**, **17 ready — open**, **10 waiting**.
- **§3.1:** 38 rows = 28 taken + 8 ready + 2 waiting. **§3.2:** 14 rows = 8 taken + 6 ready. **§3.3:** 11 rows = 3 ready + 8 waiting.
- **Same-layer critical path:** `GT3.3.01 + GT3.3.02 → GT3.3.03 → GT3.3.04 → GT3.3.05 → GT3.3.06 → GT3.3.07 → GT3.3.09/GT3.3.10`. GT3.3.08 and GT3.3.11 are independently ready.
- **Independent ready work:** GT3.1.06–GT3.1.11, GT3.1.28, GT3.1.38, GT3.2.03–GT3.2.06, GT3.2.13–GT3.2.14, GT3.3.01, GT3.3.08, GT3.3.11.
- **No cross-roadmap proof obligation:** Layer 1.1 boundary API and Layer 1.5 tubular-neighbourhood API are already present at the locations cited in GT3.1.18 and GT3.3.05. No missing target from another roadmap is proposed as a proof obligation.

No external statement is made here about PR or Intention availability; those checks remain with the coordinator before every proof target.
