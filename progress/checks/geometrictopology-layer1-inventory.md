# Roadmap B — GeometricTopology Layer 1 inventory

## Basis and status conventions

**Planning/source audit only.** No target was proved and no full build was run. Requested scheduling order is **1.1, 1.3, 1.3.1, 1.2, 1.5, 1.4**. Sections 1.6/1.7 are excluded.

Sources: exact `.scratch/roadmap-b/README.md` text and line numbers; pinned `STATUS.md` (only to `065d36b321dbe968ff5cf845f6f55a8cce0ac8b9`) and `PROGRESS.md`; current `tauceti/main` at `29f3df25f8ea30b06c34d3f8eeb97136f1b83b55`; `programme` at `224654fd193e0f1e0fd82fab730d02ff0398947d`; `.lake/packages/mathlib/Mathlib`.

The 81-commit programme TauCeti delta is confined to ModelCategory/CategoryTheory files, with **no Layer 1 source additions**. Therefore the current `TauCeti/...` locations below are on both main and programme. Declaration names/locations were found by source searches, not guessed.

- **taken by others** = already implemented; *existing API witness needed* means only a public specialization/wrapper should be consumed, not another proof.
- **ready (open)** = not implemented, but every dependency of the stated formulation/route exists in the permitted sources.
- **waiting: X** = specifically unavailable prerequisite X, not a suggestion to prove another roadmap's targets.

Global hypotheses at README 250–253 remain in force: real finite-dimensional Hausdorff second-countable smooth manifolds, `𝓡∂ n` with boundary. No regularity, topology or orientation hypothesis is silently changed. PR/Intention availability is deliberately not assessed.

## Coordinator completion after the planning run

The member's submitted 78-row inventory was rejected for bundling the three dimension-one claims.
Its model budget then ended before revision. The coordinator added GT1.4.03–GT1.4.05 and renumbered
old GT1.4.03–06 to GT1.4.06–09 in one pass. The first new row is an explicit open two-component
computation; the other two are specializations of the already present sphere identity, checked
against `ConnectedSum/Sphere/Reduction.lean` and `Sphere/Basic.lean`. The complete Layer 1 inventory
is now **81 targets: 27 taken by others, 23 ready-open, 31 waiting**.
These are source/inventory corrections, not new proofs, and every row still needs its live
PR/Intention check before implementation.

## Current-main refresh of pinned STATUS

| Topic | Refreshed evidence |
|---|---|
| Collars | `TauCeti.nonempty_smoothCollar`, `TauCeti/Geometry/Manifold/Boundary/Collar/Existence.lean:85`, implements the pinned `C^∞` collar theorem for Hausdorff σ-compact half-space manifolds. `SmoothCollar` is regularity-polymorphic (`Collar/Smooth.lean:104`), but no global finite-`k` existence declaration was found. Collar uniqueness/diffeotopy remains open. |
| Whole-boundary gluing | `BoundaryPushout.chartedSpace`/`.isManifold` exist at `Gluing/Boundary/Basic.lean:443,557`; smooth inclusions at `Basic.lean:857` and `Diffeomorph.lean:178`; closed inclusions at `Boundary/Pushout.lean:178,183`; seam at `Boundary/Pushout.lean:248`; compactness/connectedness at `:198,221`. `swapDiffeomorph` and collar-compatible `congrDiffeomorph` are at `Gluing/Boundary/Diffeomorph.lean:148,306`. **This does not solve collar independence.** |
| Face gluing/handles | Face/abstract-boundary substrate exists (`Corners/Face.lean`; `Corners/AbstractBoundary/Basic.lean:282`; `Corners/AbstractBoundary/Manifold.lean:253,331`), but no smooth face-collar/face-gluing or smooth handle-attachment/corner-rounding declaration was found. `Morse/Cell/Attachment.lean:819` is an ambient sublevel comparison, not that interface. These remain genuine frontier items. |
| Ball complements | `ballExterior`, radial atlas and smooth manifold theorem exist at `Boundary/BallExterior.lean:99,202,272`, with compactness at `:151` and boundary-set equality at `:209`. Canonical `SmoothCollar`, sphere diffeomorphism, literal source-domain wrapper and neat embedding remain separate. |
| Tubular neighbourhoods | Pinned intrinsic/Riemannian/closed-disc/Euclidean results exist at `TubularNeighborhood/Existence.lean:70`, `Riemannian/Coordinates.lean:191`, `Riemannian/DiscSphere.lean:57`, `Euclidean.lean:563`. Straight-line retraction also exists at `DeformationRetract.lean:135,165`. Generic disc/sphere manifold structures already exist at `VectorBundle/Riemannian/Disc.lean:103,116` and `Sphere.lean:182,202`; transporting those atlases to the embedded tube/complement is separate from the still-open tube uniqueness and ambient-diffeotopy problems. |
| Connected sum | Native `ConnectedSum.assocDiffeomorph` exists at `ConnectedSum/Assoc.lean:626`; `fundamentalGroupMulEquiv` exists at `ConnectedSum/FundamentalGroup.lean:176`. The old STATUS must not cause duplicate associativity or π₁ proofs. Orientation-preservation of associativity, both cut-and-glue models and Euler characteristic are distinct; no direct latter declarations were found. |

The pinned priorities **collar uniqueness, collar independence, face gluing, smooth handles** are still valid. Layer 3 priorities are audited by the other direction.

---

# 1.1 Smooth collars

**Split rationale.** Data, forgetful topology, local models, cover finiteness, regularity-specific existence, shrinking, reparametrization, uniqueness, interior manifold/homotopy and component operations have independent public statuses. The second uniqueness bullet is separate because it adds `Diffeotopy`, relative/support and `[0,1/2)` conditions. The two reparametrizations are separate constructors.

### GT1.1.01 — Smooth-collar data
- **Source:** README 257–262.
- **Target:** Define `c : ∂M × [0,1) → M` for a `C^k` manifold over `𝓡∂ (n+1)`, using `TauCeti.isManifold_boundary` and the product half-space model, such that `c` is a `C^k` embedding with open image and `c(x,0)=x`.
- **Needs:** Mathlib `IsManifold`, `ModelWithCorners.boundary`, `modelWithCornersEuclideanHalfSpace`; Tau Ceti `TauCeti.isManifold_boundary`.
- **Evidence / status:** **taken by others.** `TauCeti.SmoothCollar`, `Boundary/Collar/Smooth.lean:104`, uses injective local diffeomorphism and supplies open embedding/range at `:176–177`; boundary manifold at `Boundary/Charts.lean:311`; model at `Mathlib/Geometry/Manifold/Instances/Real.lean:205`; `IsManifold` at `Mathlib/Geometry/Manifold/IsManifold/Basic.lean:780`.
- **Evidence:** Interval, polar, empty boundary, half-line and noncompact-boundary Checks at README 304–305, 307–310, 318–322 are attached, not standalone. Existing witnesses: `SmoothCollar.unitInterval` (`Collar/Interval.lean:280`), `.closedBall` (`Collar/ClosedBall/Smooth.lean:228`), `.euclideanHalfSpace` (`Collar/HalfSpace.lean:48`).

### GT1.1.02 — Smooth collar forgets to `TauCeti.IsCollar`
- **Source:** README 261–262, 278–284.
- **Target:** Every smooth collar yields a topological collar of boundary inclusion.
- **Needs:** `TauCeti.SmoothCollar`, `TauCeti.IsCollar`, interval/half-space identification.
- **Evidence / status:** **taken by others.** `IsCollar` at `Collar/Global.lean:53`; `SmoothCollar.isCollar` at `Collar/Smooth.lean:299` converts with `homeomorphNormalIioOpens`. The unbundled standard model `EuclideanHalfSpace.boundaryCollar` also exists at `Collar/Euclidean.lean:65`, so the roadmap spelling is current.
- **Split:** Separate public conversion from definition data.

### GT1.1.03 — Global smooth-collar existence
- **Source:** README 264–270.
- **Target:** Every second-countable (in particular compact) smooth manifold with boundary has a smooth collar, without compactifying `∂M`.
- **Needs:** `IsManifold`, `ModelWithCorners.boundary`; `TauCeti.isManifold_boundary`, `TauCeti.IsLocallyCollared`; inward-flow substrate.
- **Evidence / status:** **taken by others.** `TauCeti.nonempty_smoothCollar` at `Collar/Existence.lean:85`, assuming `IsManifold ... ∞`, `T2Space`, `SigmaCompactSpace`; uses `exists_isOutwardPointingField` (`Boundary/OutwardExistence.lean:59`) and `exists_contMDiffOn_boundaryFlow` (`Boundary/BoundaryFlow/Basic.lean:72`). `IsLocallyCollared` is `Collar/Global.lean:252`. Do not re-prove.
- **Scope evidence:** README 320–322 noncompact-boundary `[0,∞) × ℝ` remains required.

### GT1.1.04 — Local product collar charts at every boundary point
- **Source:** README 271–276, 280–284.
- **Target:** For every `k≠0` and boundary point, give a product collar chart whose source is `C^k` diffeomorphic to `V × [0,ε)`, `V ⊆ ∂M` open, with zero slice exactly the boundary.
- **Needs:** `modelWithCornersEuclideanHalfSpace`, `Diffeomorph`; `TauCeti.IsProductCollarChart`, `.exists_isProductCollarChart_of_mem_boundary`, `.diffeomorphProd`.
- **Evidence / status:** **taken by others.** Structure at `Collar/Local.lean:416`, existence at `:607`, product diffeomorphism at `Collar/Diffeomorph.lean:174`, zero-slice formula at `:235`. Mathlib `Diffeomorph` at `Geometry/Manifold/Diffeomorph.lean:85`.

### GT1.1.05 — Finite/locally finite cover and smooth patching
- **Source:** README 271–278.
- **Target:** The chart cover of `∂M` is finite for compact boundary and locally finite in general; patch the inward field by a smooth partition of unity.
- **Needs:** GT1.1.04 and `SmoothPartitionOfUnity`.
- **Evidence / status:** **ready (open).** `SmoothPartitionOfUnity` at `Mathlib/Geometry/Manifold/PartitionOfUnity.lean:131`, subordinate existence at `:570`; regularity-parametric `BumpCovering.contMDiff_toPartitionOfUnity_of_contMDiff` at `TauCeti/Geometry/Manifold/PartitionOfUnity/Basic.lean:56`. No packaged chart-cover declaration was found.
- **Consumed, not queued:** Brown `IsLocallyCollared.isCollared`, `Collar/Brown.lean:459`, and `isCollared_subtypeVal_boundary`, `Collar/Topological.lean:265`.

### GT1.1.06 — `C^k` collar for compact boundary
- **Source:** README 285–288.
- **Target:** For `k≠0`, a `C^k` half-space manifold with compact boundary has an open `C^k` embedding `c : ∂M × [0,1) → M` with `c(x,0)=x`.
- **Needs:** GT1.1.01, GT1.1.04, compact-cover selection and the variable-regularity partition-of-unity API (no dependence on a pending collar theorem).
- **Evidence / status:** **ready (open).** The structure/local charts/POU API exist. Only the `k=∞` global `nonempty_smoothCollar` was found; this finite-`k` result is not taken and needs no other-roadmap result.

### GT1.1.07 — `C^k` collar for paracompact boundary
- **Source:** README 288–290.
- **Target:** Extend GT1.1.06 to paracompact boundary via locally finite local collars.
- **Needs:** GT1.1.04–06 and regularity-parametric POU.
- **Evidence / status:** **waiting: finite-`k` compact-boundary collar (GT1.1.06).** Once that base case exists, local finiteness is the additional step. Brown is compact-only. Required witness: `[0,∞) × ℝ` with noncompact boundary at README 320–322.

### GT1.1.08 — Shrink a collar by `0 < ε ≤ 1`
- **Source:** README 291–293.
- **Target:** Restriction to `∂M × [0,ε)` followed by `(x,t) ↦ (x,εt)` is a collar.
- **Needs:** `TauCeti.SmoothCollar`, interval model.
- **Evidence / status:** **taken by others.** `SmoothCollar.shrink`, `Collar/Shrink.lean:157`, with formula/image at `:163,168`.

### GT1.1.09 — Reparametrize by a diffeomorphism fixing zero
- **Source:** README 291–293.
- **Target:** Precomposition with `id × ψ`, for a diffeomorphism `ψ` of `[0,1)` fixing `0`, is a collar.
- **Needs:** `TauCeti.SmoothCollar`, `Diffeomorph`, interval corners.
- **Evidence / status:** **taken by others.** `SmoothCollar.reparam`, `Collar/Smooth.lean:329`, with application at `:343`.

### GT1.1.10 — Collar uniqueness after shrinking, up to boundary-relative isotopy
- **Source:** README 294–295.
- **Target:** Any two smooth collars agree after shrinking up to a diffeomorphism isotopic to the identity through boundary-pointwise-fixing diffeomorphisms.
- **Needs:** `TauCeti.SmoothCollar`, `TauCeti.Diffeotopy`, shrinking/flow/POU.
- **Evidence / status:** **ready (open), P0.** `Diffeotopy` exists at `Diffeomorphism/Diffeotopy/Basic.lean:102`; no collar uniqueness/isotopy declaration was found. `SmoothCollar.opensRangeCongr` at `Collar/Smooth.lean:233` only compares images and is not the ambient theorem.

### GT1.1.11 — Sharp uniqueness as a supported diffeotopy
- **Source:** README 296–298.
- **Target:** For `c,c'`, construct `Φ : TauCeti.Diffeotopy` relative to `∂M`, identity outside a boundary neighbourhood, with `Φ.final ∘ c = c'` on `∂M × [0,1/2)`.
- **Needs:** `TauCeti.Diffeotopy`/`.final`, smooth collars and shrinking.
- **Evidence / status:** **ready (open), P0.** No matching declaration was found. This is the precise dependency for full-gluing collar independence and exterior collars; all support/shrinking conditions are mandatory.

### GT1.1.12 — Interior as boundaryless `C^k` manifold
- **Source:** README 289–290 and duplicate at 299–300 (counted once).
- **Target:** Equip `M ∖ ∂M = (𝓡∂ n).interior M` with boundaryless `C^k` manifold structure.
- **Needs:** `ModelWithCorners.interior`, `IsManifold`.
- **Evidence / status:** **taken by others.** `instChartedSpaceInterior` and `instIsManifoldInterior` at `TauCeti/Geometry/Manifold/Boundary/Interior.lean:164,222`; inclusion local diffeomorphism at `:354`.

### GT1.1.13 — Interior inclusion homotopy equivalence, full noncompact-boundary scope
- **Source:** README 299–300.
- **Target:** Interior inclusion is a homotopy equivalence under only Layer 1 global hypotheses.
- **Needs:** Smooth collar, `IsCollar`, interior inclusion.
- **Evidence / status:** **ready (open).** `TauCeti.interiorHomotopyEquiv` at `Collar/Interior.lean:54` **adds compact boundary**, exactly as does the closure argument behind `IsCollar.homotopyEquivOfRangeEq` at `Collar/Retraction.lean:295`. It cannot be claimed as the full roadmap statement; retain half-line/noncompact Checks.

### GT1.1.14 — Collars of a disjoint union
- **Source:** README 301–302.
- **Target:** Collars sum over disjoint union and restrict to each summand.
- **Needs:** `TauCeti.SmoothCollar`, sum manifold instances.
- **Evidence / status:** **taken by others.** `SmoothCollar.sum`, `.restrictInl`, `.restrictInr`, `.sumEquiv` at `Collar/Sum.lean:128,216,235,295`.

### GT1.1.15 — Restrict a collar to each boundary component
- **Source:** README 301–302.
- **Target:** A collar of one manifold restricts to every connected boundary component, preserving open image and zero slice.
- **Needs:** smooth collar, component/clopen topology, topological restriction.
- **Evidence / status:** **ready (open).** `IsCollar.restrict` exists at `Collar/Global.lean:197`, but only two-summand smooth special cases exist. GT1.1.14 does not subsume arbitrary connected components.

---

# 1.3 Gluing along the boundary and handles

**Split rationale.** Definitions precede properties. Full inclusions, seam, compactness, connectedness, collar/attaching independence, doubles, face constructions, handles, gluing laws and exterior collars have independent statuses. Boundary connected sum is a definition row because the trivial-handle theorem otherwise has no precise operation. Full-boundary specializations never replace the more general face statements.

### GT1.3.01 — Whole-boundary quotient and boundaryless smooth atlas
- **Source:** README 353–360, 423–424.
- **Target:** Define `M ∪_f N` as quotient of `M ⊔ N` by `x∼f(x)`, with the three-chart boundaryless atlas from two interiors and the union of collars identified with `∂M × (-1,1)`.
- **Needs:** quotient topology, `Diffeomorph`; `TauCeti.chartedSpaceOfIsOpenEmbedding`, `TauCeti.SmoothEmbedding`; Layer 1.1.
- **Evidence / status:** **taken by others.** `BoundaryPushout` at `Boundary/Pushout.lean:110`; `seamCollar` at `Gluing/Boundary/Basic.lean:129`; atlas at `:443`; manifold theorem at `:557`; generic open-cover atlas at `Gluing/Basic.lean:157,205`.

### GT1.3.02 — Smooth face-collar data
- **Source:** README 361–363, 366–369.
- **Target:** Define collar data for a proper codimension-zero union of faces `A ⊆ ∂M`, with its manifold-with-corners structure and corner compatibility on `∂A`; include `A=∂M` as degenerate case.
- **Needs:** Layer 1.1, `modelWithCornersEuclideanQuadrant`, DifferentialGeometry 5.5 face/abstract-boundary substrate.
- **Evidence / status:** **ready (open), P0 prerequisite.** Face charts at `Corners/Face.lean` (`existsUnique_equiv_extend_apply_eq_zero_iff`, `:386`), abstract boundary at `Corners/AbstractBoundary/Basic.lean:282`, quadrant model at `Mathlib/Geometry/Manifold/Instances/Real.lean:236`. Only topological `IsCollar.restrict` (`Collar/Global.lean:197`) and model examples such as `cornerBallFacesCollar` (`Corners/CornerBall.lean:131,202`) were found.
- **Definition reason:** Without this data, arbitrary face gluing and corner conditions cannot even be quantified; silently using a full collar loses `∂A`.

### GT1.3.03 — Face gluing as a manifold with corners
- **Source:** README 361–363, 366–370, 375–378.
- **Target:** Given face collars and `f : A ≃ₘ B`, define `M ∪_f N` by the collar atlas, with corners along `∂A` and smooth transitions on interiors/seam.
- **Needs:** GT1.3.02, quadrant model, quotient topology, `Diffeomorph`, abstract faces, `TauCeti.SmoothEmbedding`.
- **Evidence / status:** **waiting: GT1.3.02 smooth face-collar data.** Abstract boundary manifold is at `Corners/AbstractBoundary/Manifold.lean:253,331`, but no face-glued atlas declaration was found.
- **Evidence:** Proper-arc gluing of discs with two corners at arc endpoints, README 410–412.

### GT1.3.04 — Full boundary as degenerate face gluing
- **Source:** README 369–370.
- **Target:** For `A=∂M`, `B=∂N`, identify face gluing (including atlas and seam collar) with GT1.3.01.
- **Needs:** GT1.3.01, GT1.3.03.
- **Evidence / status:** **waiting: face gluing.** Full construction exists, but equivalence of the two constructions is not thereby implemented.

### GT1.3.05 — Face gluing under diffeotopy of the face identification
- **Source:** README 370–372.
- **Target:** Changing `f : A ≃ₘ B` by a diffeotopy of `B` gives diffeomorphic face gluings with corners.
- **Needs:** GT1.3.03, `TauCeti.Diffeotopy`, `TauCeti.SmoothEmbedding`.
- **Evidence / status:** **waiting: face gluing.** `Diffeotopy` is available, but full-boundary `congrDiffeomorph` does not encode the face theorem.

### GT1.3.06 — Face gluing is independent of the chosen face collars
- **Source:** README 370–372.
- **Target:** Changing the face collars gives a diffeomorphic manifold-with-corners face gluing, using collar comparison data and retaining compatibility on `∂A`; the full-boundary specialization is GT1.3.13.
- **Needs:** GT1.3.03 face gluing and supported collar uniqueness (GT1.1.11) for arbitrary collar changes.
- **Evidence / status:** **waiting: smooth face gluing (GT1.3.03) and collar uniqueness (GT1.1.11).** The full-boundary collar independence row is separately tracked as GT1.3.13 and cannot discharge arbitrary face collars/corners. This is the face half of the source sentence at 370–372, not a duplicate of GT1.3.05 (face identification diffeotopy).

### GT1.3.07 — Smooth handle attachment and corner rounding
- **Source:** README 363–364, 373–378, 388–390.
- **Target:** For `φ : S^{k-1} × D^{n-k} → ∂M`, construct `M ∪_φ (D^k × D^{n-k})` with smooth face-glued charts and corner along `S^{k-1} × S^{n-k-1}` straightened by the collar. Include `k=0,n`.
- **Needs:** GT1.3.02–03, corners/collars, `TauCeti.SmoothEmbedding`.
- **Evidence / status:** **waiting: face gluing with corner charts (GT1.3.03).** Rounding belongs to the construction, not an assumed existing theorem. `Morse/Cell/Attachment.lean:819` and `AlgebraicTopology/Disk/Handle.lean` are not substitutes.
- **Evidence:** Orientation/framing examples README 407–421 must attach to this row/GT1.3.18.

### GT1.3.08 — Left inclusion is closed smooth embedding
- **Source:** README 380–381.
- **Target:** `M → M ∪_f N` is smooth embedding with closed image.
- **Needs:** GT1.3.01.
- **Evidence / status:** **taken by others.** `BoundaryPushout.isSmoothEmbedding_inl`, `Gluing/Boundary/Basic.lean:857`; `isClosedEmbedding_inl`, `Boundary/Pushout.lean:178`.

### GT1.3.09 — Right inclusion is closed smooth embedding
- **Source:** README 380–381.
- **Target:** `N → M ∪_f N` is smooth embedding with closed image.
- **Needs:** GT1.3.01.
- **Evidence / status:** **taken by others.** `isSmoothEmbedding_inr`, `Gluing/Boundary/Diffeomorph.lean:178`; `isClosedEmbedding_inr`, `Boundary/Pushout.lean:183`.

### GT1.3.10 — Full images meet exactly at the seam
- **Source:** README 381–382.
- **Target:** The intersection of the two piece images is image of `∂M`.
- **Needs:** GT1.3.01.
- **Evidence / status:** **taken by others.** `BoundaryPushout.range_inl_inter_range_inr`, `Boundary/Pushout.lean:248`.

### GT1.3.11 — Compactness of full gluing
- **Source:** README 381–382.
- **Target:** Full gluing is compact when both pieces are compact.
- **Needs:** topological `BoundaryPushout`.
- **Evidence / status:** **taken by others.** Instance `Boundary/Pushout.lean:198`, exact iff at `:202`.

### GT1.3.12 — Connectedness of full gluing
- **Source:** README 381–382.
- **Target:** Full gluing is connected when pieces are connected and `∂M` is nonempty.
- **Needs:** `BoundaryPushout`, nonempty boundary.
- **Evidence / status:** **taken by others.** `ConnectedSpace` at `Boundary/Pushout.lean:221`, precisely `Nonempty ∂M` and preconnected pieces.

### GT1.3.13 — Full gluing is collar-independent with support away from seam
- **Source:** README 383–384 and overview at 370–372.
- **Target:** Changing collars gives a diffeomorphism of full gluings that is identity away from prescribed seam region.
- **Needs:** GT1.3.01 and collar existence/uniqueness, specifically GT1.1.11.
- **Evidence / status:** **waiting: supported collar uniqueness (GT1.1.11), P0.** `congrDiffeomorph` at `Gluing/Boundary/Diffeomorph.lean:306` requires already supplied diffeomorphisms carrying collars; it does not construct them for arbitrary collar changes.

### GT1.3.14 — Full gluing under isotopy of boundary identification
- **Source:** README 383–385.
- **Target:** Replacing `f` by an isotopic boundary diffeomorphism gives diffeomorphic full gluing.
- **Needs:** GT1.3.01, `TauCeti.Diffeotopy`, `TauCeti.SmoothEmbedding`, collars.
- **Evidence / status:** **ready (open).** No declaration found; unlike collar change, this does not logically require uniqueness. Solid-torus identity/factor-swap check (README 405–406) shows gluing map remains data, not that arbitrary maps are isotopic.

### GT1.3.15 — The double is boundaryless
- **Source:** README 386–387.
- **Target:** `M ∪_id M` has boundaryless smooth structure.
- **Needs:** GT1.3.01.
- **Evidence / status:** **taken by others (existing API witness needed).** Specialize `BoundaryPushout.isManifold`, `Gluing/Boundary/Basic.lean:557`.

### GT1.3.16 — Double contains `M` as codimension-zero submanifold with boundary
- **Source:** README 386–387.
- **Target:** Package the left copy inside the double as codimension-zero smooth submanifold with boundary.
- **Needs:** GT1.3.08–10.
- **Evidence / status:** **taken by others (existing API witness needed).** Closed smooth embedding and exact seam are already proved; no set-only weakening allowed.

### GT1.3.17 — Double is closed iff `M` is compact
- **Source:** README 386–387.
- **Target:** The boundaryless double is compact iff `M` is compact.
- **Needs:** GT1.3.15 and `compactSpace_iff`.
- **Evidence / status:** **taken by others (existing API witness needed).** `Boundary/Pushout.lean:202`. Check: half-line double is noncompact `ℝ` (README 403–404).

### GT1.3.18 — Handle attachment under isotopic attaching embeddings
- **Source:** README 388–389.
- **Target:** Isotopic attaching embeddings give diffeomorphic smooth handle attachments, with orientation/framing data retained in embeddings.
- **Needs:** GT1.3.07, `TauCeti.Diffeotopy`, `TauCeti.SmoothEmbedding`.
- **Evidence / status:** **waiting: smooth handle attachment.** No orientation-free or framing-free replacement permitted; use README 407–421 as evidence.

### GT1.3.19 — Define the boundary connected sum used by trivial handles
- **Source:** Required by README 389–390.
- **Target:** Define boundary connected sum for `M` and `S^k × D^{n-k}`, including attaching discs and manifold-with-boundary/corner structure.
- **Needs:** face gluing, ball complements/collars, orientation where applicable.
- **Evidence / status:** **waiting: face collars/gluing (GT1.3.02–03).** No Manifold `BoundaryConnectedSum`/`boundaryConnectedSum` declaration was found; the only exact-phrase source hit is prose at `KnotTheory/BraidWord/SeifertMatrix/ConnectedSum.lean:28`. Ordinary connected sum is not a replacement.
- **Definition reason:** Required before the next theorem can be stated.

### GT1.3.20 — Attaching map extending over whole handle yields trivial attachment
- **Source:** README 388–390.
- **Target:** If the attaching embedding extends over `D^k × D^{n-k}` into `M`, identify the attachment with boundary connected sum of `M` and `S^k × D^{n-k}`.
- **Needs:** GT1.3.07 and GT1.3.19.
- **Evidence / status:** **waiting: smooth handles and boundary-connected-sum definition.** Existing Morse-cell comparisons do not have this conclusion.

### GT1.3.21 — Left face piece as closed submanifold with corners
- **Source:** README 391–392.
- **Target:** `M` embeds as closed submanifold with corners in face gluing.
- **Needs:** GT1.3.03.
- **Evidence / status:** **waiting: face gluing.**

### GT1.3.22 — Right face piece as closed submanifold with corners
- **Source:** README 391–392.
- **Target:** `N` embeds as closed submanifold with corners in face gluing.
- **Needs:** GT1.3.03.
- **Evidence / status:** **waiting: face gluing.** The full-boundary right/left APIs do not prove the corner versions.

### GT1.3.23 — Face pieces meet exactly at `A ≅ B`
- **Source:** README 391–393.
- **Target:** Intersection of face-piece images is precisely the seam identified by `f`.
- **Needs:** GT1.3.03, GT1.3.21–22.
- **Evidence / status:** **waiting: face gluing/inclusions.** Full seam theorem at `Boundary/Pushout.lean:248` is only special case.

### GT1.3.24 — Face seam bicollar restricting to both face collars
- **Source:** README 392–393.
- **Target:** Construct `A × (-1,1) → M ∪_f N` restricting on each side to given face collars, with corner compatibility on `∂A`.
- **Needs:** GT1.3.02–03.
- **Evidence / status:** **waiting: smooth face collars/gluing.** More than full-boundary `seamCollar`: corner condition on `∂A` is included.

### GT1.3.25 — Associativity of gluing up to diffeomorphism
- **Source:** README 394–395.
- **Target:** Associativity for the stated operation, including face data and nested collar/face compatibilities, up to diffeomorphism with corners.
- **Needs:** GT1.3.03 and nested face compatibility.
- **Evidence / status:** **waiting: face gluing and nested face data.** Whole-boundary gluing alone cannot express intermediate attachments.

### GT1.3.26 — Commutativity of gluing up to diffeomorphism
- **Source:** README 394–395.
- **Target:** Exchanging pieces and inverting face identification gives diffeomorphism with corners.
- **Needs:** GT1.3.03.
- **Evidence / status:** **waiting: face gluing.** Full special case is already subsumed by `BoundaryPushout.swapDiffeomorph`, `Gluing/Boundary/Diffeomorph.lean:148`.

### GT1.3.27 — Naturality under diffeomorphisms of pairs
- **Source:** README 394–395.
- **Target:** A diffeomorphism `(M,A) → (M',A')` compatible with `f,f'` induces a diffeomorphism of face gluings.
- **Needs:** GT1.3.03 and collar transport.
- **Evidence / status:** **waiting: face gluing and collar transport.** Full collar-compatible case exists as `BoundaryPushout.congrDiffeomorph`, `Gluing/Boundary/Diffeomorph.lean:306`.

### GT1.3.28 — Disjoint handle attachments commute
- **Source:** README 396–397.
- **Target:** Smooth handles attached along disjoint regions commute up to diffeomorphism, including rounding order.
- **Needs:** GT1.3.07 and GT1.3.25.
- **Evidence / status:** **waiting: smooth handles and face-gluing associativity.**

### GT1.3.29 — A `0`-handle is a disjoint ball
- **Source:** README 396–397, 454.
- **Target:** Identify a `0`-handle attachment with disjoint union by an `n`-disc, explicitly handling empty attaching region.
- **Needs:** GT1.3.07 at `k=0`.
- **Evidence / status:** **waiting: smooth handles at index zero.** `Morse/Cell/HandlePushout.lean:430–431` is only topological corroboration.

### GT1.3.30 — An `n`-handle caps a boundary sphere
- **Source:** README 396–397, 454.
- **Target:** Identify an `n`-handle with capping the corresponding boundary sphere, retaining attaching diffeomorphism and rounded atlas.
- **Needs:** GT1.3.07 at `k=n`.
- **Evidence / status:** **waiting: smooth handles at top index.**

### GT1.3.31 — Exterior collars
- **Source:** README 398–400.
- **Target:** For compact-boundary `M`, gluing `∂M × [0,1]` to `M` along `∂M ≅ ∂M × {0}` is diffeomorphic to `M`, by a diffeomorphism identity outside a boundary collar.
- **Needs:** Layer 1.1 existence and uniqueness; face gluing for cylinder's remaining outer boundary.
- **Evidence / status:** **waiting: supported collar uniqueness (GT1.1.11) and face gluing (GT1.3.03).** Full-boundary gluing is insufficient since added cylinder retains its other boundary. Supported condition is part of the same witness.

---
# 1.3.1 Morse functions on compact manifolds with boundary

**Split rationale.** Definitions, excellent existence, finiteness, regular levels, regular-band product, the low-band collar, one-handle crossing and iteration are separate. Morse and pairwise-distinct values stay in one existence row because they concern the same existential function; finiteness is independent and already implemented. Iteration is not folded into one-handle crossing.

### GT1.3.1.01 — Triad Morse/excellent definition and index
- **Source:** README 426–434.
- **Target:** For compact `W` with `∂W = V₀ ⊔ V₁`, either side possibly empty, define smooth `f : W → [0,1]` with `f⁻¹(0)=V₀`, `f⁻¹(1)=V₁`, no critical points on a neighbourhood of `∂W`, and `TauCeti.IsMorseOn (𝓡∂ n) f` on the interior. Index is `TauCeti.manifoldMorseIndex`; excellent also requires pairwise-distinct critical values.
- **Needs:** `TauCeti.IsMorseOn`, `TauCeti.manifoldMorseIndex`, `ModelWithCorners.interior`.
- **Evidence / status:** **taken by others (existing API witness needed).** `IsTriadFunction` at `Morse/Triad/Basic.lean:92` has exact fibres, range and boundary-critical condition; `IsExcellent` at `:294` has interior Morse and `InjOn` critical values; `.compl_criticalPoints_mem_nhdsSet_boundary` at `:172` strengthens the closed critical-set complement to a boundary neighbourhood. Index at `Morse/Index.lean:90`. Use the conjunction rather than a different predicate.
- **Evidence:** Disc and boundary-partition examples at README 460–468, including forced interior index-0 minimum when both annulus circles are in `V₁`.

### GT1.3.1.02 — Excellent Morse function exists on every triad
- **Source:** README 436–442.
- **Target:** Every compact triad carries a Morse function with pairwise-distinct critical values: `t` near `V₀`, `1-t` near `V₁`, unchanged on a closed collar under compactly supported perturbation; empty-boundary case is rescaled boundaryless existence.
- **Needs:** Layer 1.1 collars/interior; `TauCeti.IsMorseOn`, `TauCeti.manifoldMorseIndex`, `TauCeti.exists_isMorse`, `ContMDiffMap.exists_isMorseOn_hasCompactSupport_sub_compl`, `TauCeti.IsNondegenerateCriticalPoint.exists_morse_chart`; `SmoothBumpFunction`, flows.
- **Evidence / status:** **ready (open).** `TauCeti.exists_isMorse` at `Morse/Generic/Basic.lean:306`; relative approximation at `Morse/Generic/Relative.lean:48`; manifold Morse chart at `Analysis/Calculus/Morse/NormalForm.lean:538`; `SmoothBumpFunction` at `Mathlib/Geometry/Manifold/BumpFunction.lean:73`. Collar and interior are current. Smooth handles are not on this bullet's route and are not invented as blockers.
- **Evidence:** `(1+|x|²)/2` on disc, rejection of `|x|²`, and boundary-partition example at README 461–468.

### GT1.3.1.03 — Excellent triad function has finitely many critical points
- **Source:** README 436–438.
- **Target:** Critical set of an excellent function on compact triad is finite.
- **Needs:** compactness, interior nondegeneracy, no boundary critical points.
- **Evidence / status:** **taken by others.** `TauCeti.IsExcellent.finite_criticalPoints`, `Morse/Triad/Basic.lean:320`, assumes `IsManifold I 1`, compactness, `C¹` and disjoint critical set/boundary—all supplied by triad definition. Do not re-prove inside existence.

### GT1.3.1.04 — Regular band is a compatible product by a diffeomorphism
- **Source:** README 443–449.
- **Target:** If `[a,b] ⊆ [0,1]` has no critical value, construct `f⁻¹[a,b] ≃ₘ f⁻¹(a) × [a,b]` that is identity on `f⁻¹(a)` and carries `f` to second coordinate.
- **Needs:** Layer 1.1; source route exterior gluing (Layer 1.3), `TauCeti.exists_flow_apply_eq_sub`, `TauCeti.exists_diffeomorph_sublevel`; regular-level manifold API.
- **Evidence / status:** **waiting: smooth face/exterior-band gluing on the stated route (GT1.3.03/GT1.3.31).** `exists_flow_apply_eq_sub` at `Morse/Deformation.lean:166`, `exists_diffeomorph_sublevel` at `:277`, `exists_bandHomeomorph_diffeomorph` at `Morse/Deformation/Band.lean:209`. The last has global **homeomorphism**, open-band diffeomorphism and level diffeomorphisms, but not the required diffeomorphism of the whole manifold with boundary. Do not mark taken; an alternative completion may remove the route blocker but not the conclusion.
- **Evidence:** Annulus `f(x)=|x|-1` with no critical points (README 465–466).

### GT1.3.1.05 — Regular levels are closed `(n-1)`-manifolds
- **Source:** README 445–446.
- **Target:** Every regular level in compact triad is a closed (hence compact) smooth `(n-1)`-manifold with regular-level atlas.
- **Needs:** regular-value manifold theorem, Hausdorff/compact topology, codimension one.
- **Evidence / status:** **taken by others (existing API witness needed).** `TauCeti.isManifold_regularLevel`, `RegularValue/Level/Basic.lean:462`; `isSmoothEmbedding_coe_regularLevel` at `:515`. Continuous `f` and compact Hausdorff `W` give closed/compact level. No handle dependency.

### GT1.3.1.06 — Low regular band is a smooth collar of `V₀`
- **Source:** README 445–449.
- **Target:** For small `ε>0`, identify `f⁻¹[0,ε]` with a `TauCeti.SmoothCollar` of `V₀`, with `t` as normal coordinate (dually `1-t` near `V₁` when used).
- **Needs:** GT1.3.1.01 and regular-band product GT1.3.1.04; Layer 1.1 collar structure.
- **Evidence / status:** **waiting: global smooth regular-band identification (GT1.3.1.04).** `TauCeti.isCollared_levelInclusion` at `Morse/Deformation/Collar.lean:127` and `..._of_compactSpace` at `:140` give only topological `IsCollared`, not exact `SmoothCollar`/normal-coordinate data.

### GT1.3.1.07 — Elementary one-handle step
- **Source:** README 450–458.
- **Target:** If regular `0<a<b<1` and `f⁻¹[a,b]` contains exactly one critical point `p` of index `λ`, produce `φ : S^{λ-1} × D^{n-λ} → f⁻¹(a)` and a diffeomorphism from `f⁻¹[0,b]` to `f⁻¹[0,a]` with one handle attached, identity near `V₀`; `λ=0` gives disjoint disc, `λ=n` cap. Attaching sphere is descending sphere in Morse chart carried by regular-band flow.
- **Needs:** GT1.3.1.04, smooth handles GT1.3.07, `TauCeti.IsNondegenerateCriticalPoint.exists_morse_chart`, `TauCeti.manifoldMorseIndex`, flows.
- **Evidence / status:** **waiting: smooth handles and regular-band gluing.** `IsMorse.exists_diffeomorph_sublevel_eq_union_handles` at `Morse/Cell/Attachment.lean:819` is an ambient sublevel comparison, without exact triad/face-glued/identity-near-`V₀` conclusion.
- **Evidence:** Disc index 0 and upright-torus indices `0,1,1,2`, with `(−1)^λ` Euler change (README 461–464).

### GT1.3.1.08 — Iterated handle decomposition of the triad
- **Source:** README 457–458.
- **Target:** Iterating critical points in increasing critical-value order builds `W` from `f⁻¹[0,ε]` (collar of `V₀`) by exactly one smooth handle per critical point, retaining attaching data and regularity.
- **Needs:** GT1.3.1.02–04 and GT1.3.1.06–07; finite critical set GT1.3.1.03.
- **Evidence / status:** **waiting: regular-band gluing and elementary smooth handle step.** Finite/cell-attachment results do not substitute for the smooth handle decomposition.

---

# 1.2 Complements of embedded balls

**Split rationale.** Definition, compactness, connectedness, boundary diffeomorphism, canonical collar, local independence, neat inclusion and ambient-boundary identity are separate. Source `e` has domain the open `(1+δ)`-ball, so the current full-space coordinate-chart `ballExterior` theorem is cited as an analogue, not silently identified with exact source interface.

### GT1.2.01 — Ball complement as smooth manifold with boundary
- **Source:** README 324–331, 350–351.
- **Target:** For `n≥1`, boundaryless `M` and smooth `e` on open radius-`(1+δ)` ball, define subtype `M ∖ e(B°)` with boundary `e(S^{n-1})`: original interior charts, radial charts `(1≤r<1+δ,θ)` through `e`.
- **Needs:** Mathlib `IsManifold`, `Manifold.IsSmoothEmbedding`; Tau Ceti `TauCeti.SmoothEmbedding`, `TauCeti.chartedSpaceOfIsOpenEmbedding`; Layer 1.1 radial collars.
- **Evidence / status:** **ready (open for literal source-domain interface).** `TauCeti.ballExterior φ r` at `Boundary/BallExterior.lean:99`, `ballExteriorChartedSpace` at `:202`, `isManifold_ballExteriorChartedSpace` at `:272`, using `sphereBicollar` at `:120,173,246`. `Manifold.IsSmoothEmbedding` is at `Mathlib/Geometry/Manifold/SmoothEmbedding.lean:73`. A wrapper retaining actual open-ball `e`, rather than substituting whole-space chart, remains to be stated. Agreement must be by subtype/radial atlas construction, not `HEq`/`erw` repair.

### GT1.2.02 — Compactness of ball complement
- **Source:** README 333–334.
- **Target:** If `M` is compact, the complement is compact.
- **Needs:** Closed underlying subtype, openness of removed ball.
- **Evidence / status:** **ready (open for source wrapper; otherwise existing API specialization).** `isClosed_ballExterior` and `isCompact_ballExterior` at `Boundary/BallExterior.lean:147–153` prove coordinate-chart version. Compactness is separate from atlas construction.

### GT1.2.03 — Connectedness for `n≥2`
- **Source:** README 333–334.
- **Target:** If `M` is connected and `n≥2`, complement is connected.
- **Needs:** The underlying complement subtype and manifold puncture connectivity (the proof need not wait for the atlas row).
- **Evidence / status:** **ready (open).** Reusable `ConnectedSum.isPreconnected_puncture` and `.pathConnectedSpace_puncture` at `ConnectedSum/Topology.lean:71,112` give dimension-at-least-two puncture API. No exact ball-complement connectedness declaration found.
- **Evidence:** For `n=1`, `M=ℝ`, complement of `(-1,1)` has two components (README 342–344), so `n≥2` is essential.

### GT1.2.04 — Boundary sphere diffeomorphism through `e`
- **Source:** README 333–334.
- **Target:** Boundary of complement is diffeomorphic to `S^{n-1}` via `e`, with radial atlas, not just set equality.
- **Needs:** The existing radial atlas, sphere manifold structure and local-diffeomorphism comparison in `Boundary/BallExterior.lean` (the generic API, not the pending source-domain wrapper).
- **Evidence / status:** **ready (open).** `boundary_ballExteriorChartedSpace` at `Boundary/BallExterior.lean:209` identifies only boundary set; `contMDiff_sphereBicollar` and `isLocalDiffeomorph_sphereBicollar` at `:231,246` provide smooth radial data. No packaged boundary-sphere `Diffeomorph` was found.

### GT1.2.05 — Canonical radial `SmoothCollar`
- **Source:** README 335–336.
- **Target:** Radial chart gives canonical smooth collar of complement, with zero slice exactly `e` on sphere.
- **Needs:** The existing radial `sphereBicollar` atlas and Layer 1.1 collar/time reparametrization (the boundary-diffeomorphism comparison is part of the same construction, not a separate pending input).
- **Evidence / status:** **ready (open).** `sphereBicollar`, preimage characterization and `IsBicollar` at `Boundary/BallExterior.lean:120,130,173`; local diffeomorphism at `:246`. No `SmoothCollar ... ballExterior` declaration found. Generic existential collar cannot replace the radial formula.

### GT1.2.06 — Independence when embeddings agree near closed ball
- **Source:** README 335–336.
- **Target:** Two embeddings agreeing on a neighbourhood of closed unit ball give same complement subtype **and same canonical collar**, by construction.
- **Needs:** GT1.2.01 and GT1.2.05.
- **Evidence / status:** **waiting: canonical radial ball-complement collar (GT1.2.05).** `ConnectedSum.congrLeftDiffeomorph` at `ConnectedSum/Congr.lean:414` concerns native sum and eventual equality near centre, not complement collar-data equality. No matching declaration found.

### GT1.2.07 — Inclusion as neat smooth embedding
- **Source:** README 337–338.
- **Target:** Complement inclusion into `M` is smooth embedding of manifold with boundary into boundaryless manifold, with exact boundary preimage/neatness and local flatness.
- **Needs:** Radial ball-complement atlas/collar and the neat `TauCeti.IsLocallyFlat` case.
- **Evidence / status:** **ready (open).** `contMDiff_subtypeVal_ballExteriorChartedSpace` at `Boundary/BallExterior.lean:287` proves only smoothness. Neat theorem `IsLocallyFlat.of_isSmoothEmbedding_of_preimage_boundary` is at `LocallyFlat/Neat.lean:356` (dimension form at `:367`), but ball-complement immersion/smooth-embedding packaging remains; the radial construction can be used directly without duplicating GT1.2.01/GT1.2.05.

### GT1.2.08 — Ambient nonempty boundary: exact disjoint-union boundary
- **Source:** README 339–340.
- **Target:** If `M` has nonempty boundary and `e` lands in interior, complement boundary is `∂M ⊔ e(S^{n-1})`, with no identification.
- **Needs:** Interior-ball radial charts, `TauCeti.isManifold_boundary`, boundary/sum and radial-collar construction.
- **Evidence / status:** **ready (open).** Existing `Boundary/BallExterior.lean` assumes **boundaryless** ambient `𝓡 (n+1)`, so cannot be quoted here. Boundary sum support is in `Boundary/Sum.lean`; this proposition can be proved directly with the interior-ball radial atlas without waiting for the boundaryless manifold-wrapper row, and must retain both components.

### §1.2 Checks attached (not standalone targets)
- **GT1.2.01/GT1.2.05:** Euclidean complement diffeomorphism to `S^{n-1} × [1,∞)` by `x ↦ (x/|x|,|x|)`, README 345–346.
- **GT1.2.04/GT1.2.08:** two disjoint balls in `Sⁿ` give `S^{n-1} × [0,1]`; one from `S¹` gives interval with two-point `S⁰` boundary, README 347–348.

---

# 1.5 Tubular neighbourhoods

**Consumed exclusions (README 568–579):** intrinsic normal bundle, whole-bundle theorem, Riemannian form, closed normal disc/sphere existence and Euclidean tube are not queued again. Witnesses at `TubularNeighborhood/Existence.lean:70`, `Riemannian/Coordinates.lean:191`, `Riemannian/DiscSphere.lean:57`, `Euclidean.lean:563`. Current intrinsic fibres are `Manifold.IsImmersion.NormalSpace` at `Immersion/NormalSpace/Basic.lean:116` (re-exported under `SmoothEmbedding/NormalSpace`); call sites use `f.isImmersion.NormalSpace`.

**Split rationale.** Isotopy uniqueness, pair-type corollary, retraction, disc/sphere smooth structures, regularity/interface, ambient diffeotopy, closed-tube compactness/boundary and complement compactness/boundary are separate. The `C^k` tube and `IsTubularNeighborhood` fields stay one shared-witness target because the interface requires chosen tube/radius. Topological compactness differs from manifold-boundary data.

### GT1.5.01 — Uniqueness by isotopy through tubes
- **Source:** README 581–583; Needs at 631–633.
- **Target:** Any two tubular neighbourhoods of `f` are isotopic through tubular neighbourhoods, with identification maps as data, not merely underlying opens.
- **Needs:** `TauCeti.SmoothEmbedding.exists_diffeomorph_normalBundle_subset`, intrinsic normal bundle, shrinking/radial comparison; `TauCeti.SmoothIsotopy.exists_diffeotopy_apply_eq` for later ambient realization.
- **Evidence / status:** **ready (open), P0.** Whole-bundle theorem and `TubularNeighborhood/Shrinking.lean` exist; isotopy extension at `Geometry/Manifold/SmoothIsotopy/Extension.lean:156`; no tube-uniqueness declaration found.
- **Evidence:** “Identification is data” annulus example at README 615–619 blocks set-only uniqueness.

### GT1.5.02 — Pair `(M,tube)` independent of metric and radius
- **Source:** README 581–583.
- **Target:** Diffeomorphism type of `(M,tube)` is independent of metric and sufficiently small radius via GT1.5.01.
- **Needs:** GT1.5.01 and tube/diffeotopy data.
- **Evidence / status:** **waiting: tubular isotopy (GT1.5.01).** Separate existence for each metric/radius is not independence.

### GT1.5.03 — Straight-line deformation retraction onto core
- **Source:** README 584–586.
- **Target:** Tube image deformation retracts onto `f(S)` by fibrewise straight-line homotopy.
- **Needs:** `TauCeti.IsTubularNeighborhood`, radial continuity, zero section.
- **Evidence / status:** **taken by others.** `IsTubularNeighborhood.deformation` at `DeformationRetract.lean:135`, `.homotopyEquiv` at `:165`, `.exists_deformation_range` at `:185`. Structure at `TubularNeighborhood/Basic.lean:50` includes `continuous_radial`.
- **Evidence:** Unit-circle computation and noncompact/immersion counterexamples (README 608–614, 626–629).

### GT1.5.04 — Closed disc and sphere bundles are smooth submanifolds
- **Source:** README 584–586 and reused at 601–605.
- **Target:** For compact `S`, pinned closed normal disc and sphere bundles are smooth submanifolds in the form used by Dehn surgery.
- **Needs:** `exists_isClosedEmbedding_normalExp_disc`, normal-bundle manifold atlas, compact core, Layer 1.1 collars.
- **Evidence / status:** **taken by others (existing API witness needed).** Generic `TauCeti.discBundleChartedSpace` and `isManifold_discBundle` give the closed disc as a manifold with boundary (`VectorBundle/Riemannian/Disc.lean:63,103`), and `sphereBundleChartedSpace`, `isManifold_sphereBundle`, `isSmoothEmbedding_coe_sphereBundle` give the sphere's atlas/manifold/smooth embedding (`VectorBundle/Riemannian/Sphere.lean:164,182,202`). The remaining wrapper instantiates these for the induced normal metric and transports them through `exists_isClosedEmbedding_normalExp_disc` at `Riemannian/DiscSphere.lean:57`; do not rebuild the generic atlas.

### GT1.5.05 — `C^k` Riemannian tube in a manifold as `IsTubularNeighborhood` data
- **Source:** README 587–598.
- **Target:** For `C^k` embedding `f:S→M`, `k≥2`, compact `S`, boundaryless smooth Riemannian `M`, choose constant `ε>0` so normal exponential is `C^(k-1)` diffeomorphism from normal vectors of length `<ε` onto open neighbourhood of `f(S)`; package open tube, fibrewise star-shapedness, zero section→`f`, radial continuity as `TauCeti.IsTubularNeighborhood`. Consume Euclidean theorem, do not re-prove it.
- **Needs:** Mathlib `TangentBundle`, `Bundle.ContMDiffRiemannianMetric`, `Manifold.IsSmoothEmbedding`; exponential map; `TauCeti.IsTubularNeighborhood`; compact shrinking/discs.
- **Evidence / status:** **ready (open for constant-radius packaged interface).** `SmoothEmbedding.contMDiffOn_normalExp` at `Riemannian/Regularity.lean:63` proves `m+1≤n ⇒ C^m`; `exists_partialDiffeomorph_normalExp_subset` at `Riemannian/Coordinates.lean:90` supplies global `C^m` inverse near zero section. `normalExp` at `Riemannian/Basic.lean:114`; ambient exponential at `Riemannian/Geodesic/Exponential.lean:127,316`. `TangentBundle` at `Mathlib/Geometry/Manifold/IsManifold/Basic.lean:1087`; `ContMDiffRiemannianMetric` at `Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean:251`. Euclidean interface at `Euclidean.lean:563` and nonconstant global inverse do not supply this exact package.
- **Evidence:** Unit circle `ε≤1`, shrinking circles, figure-eight, point/codimension-zero examples (README 608–614, 623–625).

### GT1.5.06 — Uniqueness by ambient diffeotopy fixing `f(S)`
- **Source:** README 599–600.
- **Target:** Realize isotopy of any two tubes by `TauCeti.Diffeotopy` of `M` fixing `f(S)`, final map carrying one identification/tube to other.
- **Needs:** GT1.5.01 and `TauCeti.SmoothIsotopy.exists_diffeotopy_apply_eq`.
- **Evidence / status:** **waiting: tubular isotopy (GT1.5.01).** `SmoothIsotopy/Extension.lean:156` is available, but its compact-support hypotheses must be retained. No current tube-diffeotopy theorem found.

### GT1.5.07 — Closed `ε`-tube is compact
- **Source:** README 601–603.
- **Target:** For compact `S`, closed `ε`-tube in `M` is compact.
- **Needs:** Compact core, finite-dimensional normal fibres, closed disc-bundle embedding.
- **Evidence / status:** **taken by others (existing API witness needed).** `Riemannian/DiscSphere.lean:57` supplies the closed embedding, and `TauCeti.isCompact_setOf_norm_le_bundle` at `Topology/VectorBundle/DiscSphere.lean:62` makes the intrinsic closed disc compact for compact base/finite-dimensional fibre. Its continuous/closed image under the supplied normal expansion is therefore compact. The Euclidean `isCompact_normalDiscBundleOfRadius` at `TubularNeighborhood/DiscSphere/Basic.lean:158` is an additional special-case witness.

### GT1.5.08 — Closed `ε`-tube is a manifold with boundary exactly sphere bundle
- **Source:** README 601–603.
- **Target:** Equip closed tube with smooth manifold-with-boundary atlas whose boundary is exactly normal sphere bundle; retain compactness separately as GT1.5.07.
- **Needs:** GT1.5.04 smooth structures, GT1.5.07 and normal-exp frontier.
- **Evidence / status:** **taken by others (existing API witness needed).** Generic `boundary_discBundle` at `VectorBundle/Riemannian/Disc.lean:116` says exactly that the closed disc bundle's manifold boundary is its sphere bundle, and GT1.5.07 supplies compactness. `Riemannian/DiscSphere.lean:57` supplies the normal-exponential (closed) embedding. The remaining public wrapper transports the generic `discBundleChartedSpace`/`boundary_discBundle` atlas to the closed-tube image and compares it with the frontier at `Riemannian/DiscSphere.lean:74–77`; do not re-prove the generic atlas theorem.

### GT1.5.09 — Complement of open tube in compact `M` is compact
- **Source:** README 601–605.
- **Target:** If `M` is compact, `M` minus open `ε`-tube is compact.
- **Needs:** Open tube, compact Hausdorff ambient, closure identification.
- **Evidence / status:** **ready (open).** `Riemannian/DiscSphere.lean:65–77` provides open/closed embeddings and closure/frontier formulas; no exact complement compactness declaration found.

### GT1.5.10 — Complement is compact manifold with same sphere-bundle boundary
- **Source:** README 601–605.
- **Target:** Complement of open tube in compact `M` has smooth manifold-with-boundary structure with boundary exactly normal sphere bundle, exposing surgery/normal-bundle interface.
- **Needs:** the transported closed-tube/complement atlas and two-sided collars; Layer 1.1, GT1.5.08–09, and the normal-exp frontier/sphere identification. Generic disc/sphere atlases are already available and must be consumed, not re-proved (see GT1.5.04, GT1.5.08).
- **Evidence / status:** **waiting: compactness of the ambient complement (GT1.5.09).** Frontier identity at `Riemannian/DiscSphere.lean:76–77`, generic `boundary_discBundle` at `VectorBundle/Riemannian/Disc.lean:116`, and the compact closed-tube atlas are present. No declaration gives compactness or the manifold-with-boundary structure on `M` minus the open tube; after GT1.5.09 this still needs an ambient atlas/pasting wrapper, not another generic disc proof.

### §1.5 Checks attached
Shrinking circles, figure-eight, identification-as-data, knotted circles, point/codimension-zero and noncompact-core examples at README 610–629 belong to their owners above. They prevent unproved global-constant-width or set-only formulations and are not standalone proofs.

---

# 1.4 Connected sum

**Consumed exclusions:** README 479–487 and 508–527 explicitly exclude re-planning native construction, manifold/Hausdorff/compact/connected results, orientability, ball independence, commutativity and sphere identities. Current witnesses: `ConnectedSum` at `ConnectedSum/Basic.lean:212`; `chartedSpace`/`isManifold` at `Smooth.lean:110,200`; `t2Space` at `Basic.lean:671`; compact/connected at `Topology.lean:131,170`; `orientation`/`orientable` at `Orientation.lean:152,241`; independence at `Independence.lean:82,116`; `OrientedConnectedSum` at `Oriented.lean:142`; comm/neg at `:221,237`; sphere at `Sphere/Reduction.lean:111` and `Oriented.lean:281`.

**Split rationale:** Oriented and unoriented cut-and-glue have different seam maps/hypotheses. Orientation-preserving associativity, π₁, Euler and concrete orientation reversal are separate. Generic `assocDiffeomorph` does not by itself discharge orientation preservation.

### GT1.4.01 — Oriented cut-and-glue description
- **Source:** README 489–493; Needs at 527–531, 563–564.
- **Target:** For orientation-preserving smooth closed-ball embeddings `e_M,e_N`, pinned sum along corresponding coordinate balls is orientation-preservingly diffeomorphic to full-boundary gluing of open-ball complements along `e_N ∘ r ∘ e_M⁻¹`, with `r` the specified fixed reflection of `S^{n-1}`. Comparison uses complement collars and respects orientation on each summand.
- **Needs:** native/oriented connected sum and orientation; Layer 1.2 canonical complement/collar; Layer 1.3 full gluing; `TauCeti.SmoothEmbedding`, `TauCeti.Diffeotopy`.
- **Evidence / status:** **waiting: canonical complement collar/boundary-sphere interface (GT1.2.04–05).** Full gluing exists, but no `ConnectedSum`/`BoundaryPushout` comparison declaration found. Orientation and reflection cannot be dropped.

### GT1.4.02 — Orientation-preserving associativity
- **Source:** README 494–495.
- **Target:** Native connected sum is associative up to **orientation-preserving** diffeomorphism with nested coordinate-ball data and connected/Hausdorff/orientation conventions.
- **Needs:** `TauCeti.ConnectedSum`, oriented sum/orientation and nested balls; native proof does not require ball-complement route.
- **Evidence / status:** **ready (open orientation-preservation wrapper).** `ConnectedSum.assocDiffeomorph` at `ConnectedSum/Assoc.lean:626` constructs `C^n` diffeomorphism `(M#N)#P ≃ M#(N#P)` with open-embedding/local-diffeomorphism and centre-disjointness conditions. No `isOrientationPreservingAt ... assocDiffeomorph` declaration was found; full target is not taken, underlying map must be reused.
- **Split:** The three `n=1` claims are separate targets GT1.4.03–GT1.4.05, not consequences of associativity.

### GT1.4.03 — `ℝ # ℝ` is two lines
- **Source:** README 494–495.
- **Target:** For the native one-dimensional connected sum of two copies of `ℝ`, prove that the result has exactly two connected components, each diffeomorphic to `ℝ`. Retain the actual coordinate balls/inversion data; do not infer connectedness from the dimension-at-least-two instance.
- **Needs:** Native `TauCeti.ConnectedSum` and its quotient/atlas, real one-dimensional manifold models, and the explicit two-sided puncture/inversion computation together with interval/connected-component API in Mathlib.
- **Evidence / status:** **ready (open).** No named computation of `ℝ # ℝ` was found in the connected-sum modules on current main. The native construction already exists at `ConnectedSum/Basic.lean:212`, its smooth atlas at `ConnectedSum/Smooth.lean:200`, and the underlying puncture data at `ConnectedSum/Topology.lean:71–112`; the dimension-at-least-two connectedness theorem is not a usable dependency here. The two-ended real puncture and re-gluing calculation can be made directly using these existing sources, with no other-roadmap theorem assumed.

### GT1.4.04 — `ℝ # S¹` is one line
- **Source:** README 494–495.
- **Target:** Identify the native one-dimensional connected sum of `ℝ` with `S¹` by a diffeomorphism onto `ℝ`, including the ordinary open-ball choices and without adding compactness of `ℝ`.
- **Needs:** The native sphere-identity theorem, one-dimensional real and circle models, and the appropriate open coordinate balls/open-embedding and local-diffeomorphism witnesses.
- **Evidence / status:** **taken by others (existing API specialization).** `ConnectedSum.nonempty_diffeomorph_sphere`, `ConnectedSum/Sphere/Reduction.lean:106–124`, applies to every Hausdorff smooth `n`-manifold with `0 < n` and arbitrary smooth coordinate balls; its hypotheses do not require compactness. Instantiate `n = 1` and `M = ℝ` with the standard circle ball/open-embedding API (`ConnectedSum/Sphere/Basic.lean`). This is an existing sphere identity, not a new proof of associativity.

### GT1.4.05 — `S¹ # S¹` is one circle
- **Source:** README 494–495.
- **Target:** Identify the native one-dimensional connected sum of two copies of `S¹` by a diffeomorphism onto `S¹`, without importing an orientation-reversing counterexample or a dimension-at-least-two argument.
- **Needs:** The native sphere-identity or direct sphere/sphere theorem, the standard `S¹` coordinate balls and their smooth-open-embedding/local-diffeomorphism proofs.
- **Evidence / status:** **taken by others.** Directly specialize `ConnectedSum.nonempty_diffeomorph_sphere` (`ConnectedSum/Sphere/Reduction.lean:106–124`) to `M = S¹`, or use `ConnectedSum.nonempty_diffeomorph_connectedSum_sphereBall` (`ConnectedSum/Sphere/Basic.lean:431–438`). The hypotheses `n = 1 > 0`, Hausdorffness and the standard circle manifold/round-sphere data are already available. This statement was incorrectly left as evidence under associativity; it is an existing standalone sphere identity, not new work.

### GT1.4.06 — Fundamental group is free product for `n≥3`
- **Source:** README 496–498 and route at 504–506.
- **Target:** Based isomorphism `π₁(M#N) ≅ π₁(M) * π₁(N)` from punctured summands and simply connected punctured-ball overlap.
- **Needs:** `TauCeti.isPushout_fundamentalGroup`, native connected sum, connected/locally path-connected summands and identified basepoints.
- **Evidence / status:** **taken by others.** `ConnectedSum.fundamentalGroupMulEquiv` at `ConnectedSum/FundamentalGroup.lean:176` gives `Monoid.Coprod ... ≃* FundamentalGroup (ConnectedSum ...)` for `2 < Module.rank ℝ E`; overlap theorem at `:78`. Van Kampen at `AlgebraicTopology/FundamentalGroup/VanKampen/Basic.lean:350`. Do not duplicate.
- **Evidence:** `L(2,1)#L(3,1)` two factors (README 552–553) and genus-two/dimension-two non-isomorphism at 554–558 documenting necessity of `n≥3`.

### GT1.4.07 — Euler characteristic formula for compact summands, all `n≥1`
- **Source:** README 496–498; Needs at 527–531, 563–564.
- **Target:** For compact `M,N`, `χ(M#N)=χ(M)+χ(N)-χ(Sⁿ)`, with χ from finitely generated rational singular homology and no added orientation hypothesis.
- **Needs:** `TauCeti.finsum_finrank_singularHomology_mayerVietoris` (or packaged Euler version), native sum, singular homology, finite-CW-type/finitely generated homology for pieces, overlap, sum and sphere.
- **Evidence / status:** **ready (open).** Rank theorem at `AlgebraicTopology/Singular/MayerVietoris/Finrank.lean:48`; packaged open-cover additivity at `AlgebraicTopology/Cellular/EulerCharacteristic/MayerVietoris.lean:55`; sphere term `TauCeti.eulerChar_sphere` at `Cellular/EulerCharacteristic/Sphere.lean:62`. Finite CW type for the compact boundaryless summands/sum is supplied by `TauCeti.FiniteCWType.of_isManifold` at `Morse/CWModel.lean:576`; complements of finite sets by `Set.Finite.finiteCWType_compl_of_isManifold` at `Morse/CWModel/Puncture.lean:313`. Native compact smooth sum is present. No direct connected-sum Euler declaration found.
- **Evidence:** `T²#T²` has χ `0+0-2=-2` (README 536–537); `n=1` compact/noncompact scopes must not be mixed (538–539).

### GT1.4.08 — Reversing one orientation can change diffeomorphism type
- **Source:** README 499–500; Checks at 533–535 and 542–551.
- **Target:** Give concrete orientation-sensitive example with explicit cup-product/intersection-form invariant and orientations.
- **Needs:** `TauCeti.OrientedConnectedSum`, orientation reversal, suitable concrete homology/cup-product invariants.
- **Evidence / status:** **ready (open for concrete comparison).** `OrientedConnectedSum.nonempty_diffeomorph_neg` at `Oriented.lean:237` proves only `M#N ≃ (-M)#(-N)`, not requested distinction. `ConnectedSum.orientation` at `Orientation.lean:152`. No direct CP² connected-sum signature comparison was found in connected-sum modules.
- **Evidence:** CP² forms `diag(1,1)` and `diag(1,-1)`, signatures `2` and `0` (README 533–535), and second-ball orientation analysis at 542–551. Merely giving two orientations would be vacuous.

### GT1.4.09 — Unoriented cut-and-glue description
- **Source:** README 500–506; Needs at 563–564.
- **Target:** For **closed** `M,N` and balls `e₁,e₂` diffeomorphic onto images, identify native sum with full-boundary gluing of `M ∖ e₁(B°)` and `N ∖ e₂(B°)` along `e₂ ∘ e₁⁻¹`, using seam collars. Inversion fixes unit sphere and radius `r→1/r`; for `n≥3` overlap is simply connected for π₁ interpretation.
- **Needs:** native connected sum, Layer 1.2 complement/canonical collar, Layer 1.3 full gluing; no orientation hypothesis.
- **Evidence / status:** **waiting: canonical complement collar and sphere diffeomorphism (GT1.2.04–05).** No direct comparison declaration found. Unlike GT1.4.01, seam has no reflection and closedness is explicit; do not merge into weaker theorem.
- **Evidence:** `ℝP²#ℝP²` Klein bottle without orientation (README 540–541), second-ball calculation at 542–551, self-sum at 559–561 (images may meet; no disjointness added).

---

# Queue front (open work only)

1. **P0 — collar uniqueness:** GT1.1.10–11. Sharp GT1.1.11 unblocks collar-independent gluing GT1.3.13 and exterior collars GT1.3.31.
2. **P0 — face data then face gluing:** GT1.3.02 is ready and currently blocks face gluing, face laws, smooth handles and the source-route exterior-band work.
3. **P0 — smooth handles after face gluing:** GT1.3.07 unlocks isotopy independence, index `0`/`n`, disjoint commutation and elementary Morse step. Existing Morse-cell results are supporting API, not the same target.
4. **P1 — finite regularity and ball-complement interface:** GT1.1.06 and GT1.2.04–05 are ready (GT1.1.07 then follows the compact-boundary case); the canonical ball-complement collar feeds both connected-sum cut-and-glue models. GT1.2.06 waits for that collar.
5. **P1 — regular-band smooth upgrade:** GT1.3.1.04 must strengthen global-homeomorphism/open-band-diffeomorphism to whole-band diffeomorphism, then unlocks GT1.3.1.06–08.
6. **P1 — tubular uniqueness and compact-complement interface:** GT1.5.01 unlocks GT1.5.02/06 and GT1.5.05 proceeds independently with regularity-parametric normal-exp API. Generic disc/sphere/compactness/boundary facts GT1.5.04, GT1.5.07–08 are already API witnesses; the remaining wrapper transports them to the closed-tube image, while GT1.5.09–10 addresses the genuinely separate complement.
7. **P1 — independent connected-sum additions:** GT1.4.02 (orientation preservation), GT1.4.07 (Euler), GT1.4.08 (concrete orientation reversal) do not wait for face gluing. Cut-and-glue GT1.4.01/GT1.4.09 waits for complements.

Corollaries remain `waiting` when their required pending target is absent; none is marked `ready` just because an eventual proof could cite another open row. No missing result of another roadmap is proposed for proof merely to make a statement ready.

---

# Common dependency-location ledger

The rows above give theorem-specific evidence. This ledger records the general declarations that recur in their `Needs:` fields. It is included so that a general item (for example quotient topology or model interior) is not accepted merely because its name is familiar.

| Exact item | Current source location |
|---|---|
| `IsManifold` | `Mathlib/Geometry/Manifold/IsManifold/Basic.lean:780` |
| `ModelWithCorners.interior` | `Mathlib/Geometry/Manifold/IsManifold/InteriorBoundary.lean:109` |
| `ModelWithCorners.boundary` | `Mathlib/Geometry/Manifold/IsManifold/InteriorBoundary.lean:118` |
| `modelWithCornersEuclideanHalfSpace` | `Mathlib/Geometry/Manifold/Instances/Real.lean:205` |
| `modelWithCornersEuclideanQuadrant` | `Mathlib/Geometry/Manifold/Instances/Real.lean:236` |
| `instTopologicalSpaceQuotient` / quotient topology | `Mathlib/Topology/Constructions.lean:59` |
| `Diffeomorph` | `Mathlib/Geometry/Manifold/Diffeomorph.lean:85` |
| `Manifold.IsSmoothEmbedding` | `Mathlib/Geometry/Manifold/SmoothEmbedding.lean:73` |
| `SmoothPartitionOfUnity` | `Mathlib/Geometry/Manifold/PartitionOfUnity.lean:131`; subordinate existence at `:570` |
| `SmoothBumpFunction` | `Mathlib/Geometry/Manifold/BumpFunction.lean:73` |
| `TangentBundle` | `Mathlib/Geometry/Manifold/IsManifold/Basic.lean:1087` |
| `Bundle.ContMDiffRiemannianMetric` | namespace `Bundle` at `Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean:228`, declaration at `:251` |
| `FundamentalGroup` | `Mathlib/AlgebraicTopology/FundamentalGroupoid/FundamentalGroup.lean:34` |
| `singularHomologyFunctor` | `Mathlib/AlgebraicTopology/SingularHomology/Basic.lean:54` |
| `TauCeti.IsLocallyCollared` | `TauCeti/Geometry/Manifold/Boundary/Collar/Global.lean:252` |
| `TauCeti.IsCollar` | `TauCeti/Geometry/Manifold/Boundary/Collar/Global.lean:53` |
| `TauCeti.Diffeotopy` / `.final` | `TauCeti/Geometry/Diffeomorphism/Diffeotopy/Basic.lean:102,210` |
| `TauCeti.SmoothEmbedding` | `TauCeti/Geometry/Manifold/SmoothEmbedding/Basic.lean:134` |
| `Manifold.IsImmersion.NormalSpace` (current normal-space form) | `TauCeti/Geometry/Manifold/Immersion/NormalSpace/Basic.lean:116`; re-exported through `SmoothEmbedding/NormalSpace/Basic.lean:9` |
| `TauCeti.Orientable`, `TauCeti.Manifold.Orientation` | `TauCeti/Geometry/Manifold/Orientation/Basic.lean:419,41` respectively |
| `TauCeti.IsMorseOn` | `TauCeti/Geometry/Manifold/Morse/Basic.lean:136` |
| `TauCeti.manifoldMorseIndex` | `TauCeti/Geometry/Manifold/Morse/Index.lean:90` |
| `TauCeti.IsNondegenerateCriticalPoint.exists_morse_chart` | `TauCeti/Analysis/Calculus/Morse/NormalForm.lean:538` |
| `TauCeti.exists_flow_apply_eq_sub` | `TauCeti/Geometry/Manifold/Morse/Deformation.lean:166` |
| `TauCeti.exists_diffeomorph_sublevel` | `TauCeti/Geometry/Manifold/Morse/Deformation.lean:277` |
| `ContMDiffMap.exists_isMorseOn_hasCompactSupport_sub_compl` | `TauCeti/Geometry/Manifold/Morse/Generic/Relative.lean:48` |
| `TauCeti.exists_isMorse` | `TauCeti/Geometry/Manifold/Morse/Generic/Basic.lean:306` |
| `TauCeti.chartedSpaceOfIsOpenEmbedding` | `TauCeti/Geometry/Manifold/Gluing/Basic.lean:157` |
| `TauCeti.isPushout_fundamentalGroup` | `TauCeti/AlgebraicTopology/FundamentalGroup/VanKampen/Basic.lean:350` |
| `TauCeti.finsum_finrank_singularHomology_mayerVietoris` | `TauCeti/AlgebraicTopology/Singular/MayerVietoris/Finrank.lean:48` |

Negative/absence evidence is limited to this authoritative source union. Phrases such as “no face-gluing declaration found” mean no matching current declaration was located in the relevant source audit; they are not inferred from the pinned STATUS alone. Existing declarations are still checked for statement shape, and generic topological/topological-pushout results are not silently treated as smooth atlas results.
