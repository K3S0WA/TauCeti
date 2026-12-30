/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import Mathlib.Tactic.ScopedNS

/-!
# The weak Whitney topology on smooth embeddings

The existing bundled type `TauCeti.SmoothEmbedding` carries the subspace topology inherited from
`ContMDiffMap.manifoldWeakWhitneyTopology` along `SmoothEmbedding.toContMDiffMap`. No new
embedding type is introduced. As for the diffeomorphism space, the topology is selected for a
compact source manifold; compactness of the target is never required.

Use `open scoped TauCeti.SmoothEmbeddingWeakWhitney` to select this topology. This also selects the
manifold weak Whitney topology on the underlying maps. In particular, the `n = ∞` instance is the
weak `C^∞` topology on the embedding space used by restriction maps.

## Main declarations

* `TauCeti.SmoothEmbedding.mem_range_toContMDiffMap_iff`: membership in the range of the forgetful
  map is exactly Mathlib's smooth-embedding predicate.
* `TauCeti.SmoothEmbedding.weakWhitneyTopology`: the induced weak Whitney topology.
* `TauCeti.SmoothEmbedding.isEmbedding_toContMDiffMap`: the forgetful map is a topological
  embedding.
* `TauCeti.SmoothEmbedding.continuous_weakWhitney_iff` and
  `TauCeti.SmoothEmbedding.tendsto_weakWhitney_iff`: continuity and convergence are tested after
  applying `toContMDiffMap`.
* `TauCeti.SmoothEmbedding.isOpen_weakWhitney_iff` and
  `TauCeti.SmoothEmbedding.nhds_eq_comap_toContMDiffMap`: the open-set and neighbourhood forms of
  the induced topology.
* `TauCeti.SmoothEmbedding.contMDiffMap_id_mem_range_toContMDiffMap`: the identity is a concrete
  member of the embedding space's image in the smooth-map space.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace TauCeti.SmoothEmbedding

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  {n : ℕ∞ω}

/-- A smooth embedding is determined by its underlying bundled smooth map. -/
theorem toContMDiffMap_injective :
    Function.Injective (toContMDiffMap : SmoothEmbedding I J n N M → C^n⟮I, N; J, M⟯) :=
  fun _ _ h ↦ SmoothEmbedding.ext fun x ↦ DFunLike.congr_fun h x

@[simp]
theorem toContMDiffMap_inj {f g : SmoothEmbedding I J n N M} :
    f.toContMDiffMap = g.toContMDiffMap ↔ f = g :=
  toContMDiffMap_injective.eq_iff

/-- A bundled smooth map comes from a smooth embedding exactly when it satisfies Mathlib's
smooth-embedding predicate. -/
theorem mem_range_toContMDiffMap_iff {f : C^n⟮I, N; J, M⟯} :
    f ∈ Set.range (toContMDiffMap : SmoothEmbedding I J n N M → C^n⟮I, N; J, M⟯) ↔
      Manifold.IsSmoothEmbedding I J n f := by
  constructor
  · rintro ⟨e, rfl⟩
    exact e.isSmoothEmbedding
  · intro hf
    exact ⟨⟨f, hf⟩, rfl⟩

/-- The underlying bundled smooth map of the identity embedding is the identity smooth map. -/
@[simp]
theorem toContMDiffMap_id [IsManifold I n N] :
    (SmoothEmbedding.id (I := I) (n := n) (M := N)).toContMDiffMap = ContMDiffMap.id := by
  apply ContMDiffMap.ext
  intro x
  simpa only [coe_toContMDiffMap, ContMDiffMap.id_apply] using
    SmoothEmbedding.id_apply (I := I) (n := n) x

/-- The identity smooth map is the image of the identity smooth embedding. -/
theorem contMDiffMap_id_mem_range_toContMDiffMap [IsManifold I n N] :
    (ContMDiffMap.id : C^n⟮I, N; I, N⟯) ∈
      Set.range (toContMDiffMap : SmoothEmbedding I I n N N → C^n⟮I, N; I, N⟯) :=
  ⟨SmoothEmbedding.id, toContMDiffMap_id⟩

variable [CompactSpace N] [IsManifold I n N] [IsManifold J n M]

/-- The weak Whitney topology on smooth embeddings: the topology induced along the forgetful map
to bundled smooth maps with their manifold weak Whitney topology. -/
@[instance_reducible]
noncomputable def weakWhitneyTopology : TopologicalSpace (SmoothEmbedding I J n N M) :=
  let _ := ‹CompactSpace N›
  .induced toContMDiffMap ContMDiffMap.manifoldWeakWhitneyTopology

-- Select the weak Whitney topology on smooth embeddings and their underlying smooth maps.
scoped[TauCeti.SmoothEmbeddingWeakWhitney] attribute [instance 1100]
  TauCeti.SmoothEmbedding.weakWhitneyTopology ContMDiffMap.manifoldWeakWhitneyTopology

open scoped TauCeti.SmoothEmbeddingWeakWhitney

/-- The forgetful map realizes smooth embeddings as a subspace of the weak Whitney map space. -/
theorem isEmbedding_toContMDiffMap :
    Topology.IsEmbedding (toContMDiffMap : SmoothEmbedding I J n N M → C^n⟮I, N; J, M⟯) :=
  toContMDiffMap_injective.isEmbedding_induced

/-- The forgetful map from smooth embeddings is inducing for the weak Whitney topology. -/
theorem isInducing_toContMDiffMap :
    Topology.IsInducing (toContMDiffMap : SmoothEmbedding I J n N M → C^n⟮I, N; J, M⟯) :=
  isEmbedding_toContMDiffMap.isInducing

/-- The forgetful map from smooth embeddings to smooth maps is continuous. -/
theorem continuous_toContMDiffMap :
    Continuous (toContMDiffMap : SmoothEmbedding I J n N M → C^n⟮I, N; J, M⟯) :=
  isEmbedding_toContMDiffMap.continuous

/-- A family of smooth embeddings is continuous exactly when its underlying family of smooth maps
is continuous for the manifold weak Whitney topology. -/
theorem continuous_weakWhitney_iff {P : Type*} [TopologicalSpace P]
    {f : P → SmoothEmbedding I J n N M} :
    Continuous f ↔ Continuous fun p ↦ (f p).toContMDiffMap :=
  isInducing_toContMDiffMap.continuous_iff

/-- Convergence of smooth embeddings is convergence of their underlying smooth maps. -/
theorem tendsto_weakWhitney_iff {P : Type*} {l : Filter P}
    {f : P → SmoothEmbedding I J n N M} {e : SmoothEmbedding I J n N M} :
    Tendsto f l (𝓝 e) ↔ Tendsto (fun p ↦ (f p).toContMDiffMap) l (𝓝 e.toContMDiffMap) :=
  isInducing_toContMDiffMap.tendsto_nhds_iff

/-- Open sets in the embedding space are exactly preimages of open sets in the smooth-map space. -/
theorem isOpen_weakWhitney_iff {s : Set (SmoothEmbedding I J n N M)} :
    IsOpen s ↔ ∃ t : Set C^n⟮I, N; J, M⟯,
      IsOpen t ∧ toContMDiffMap ⁻¹' t = s :=
  isOpen_induced_iff

/-- Neighbourhoods in the embedding space are the comap of neighbourhoods in the map space. -/
theorem nhds_eq_comap_toContMDiffMap (e : SmoothEmbedding I J n N M) :
    𝓝 e = Filter.comap toContMDiffMap (𝓝 e.toContMDiffMap) :=
  isInducing_toContMDiffMap.nhds_eq_comap e

/-- Evaluation at a fixed source point is continuous on the embedding space. -/
theorem continuous_eval_const (x : N) : Continuous fun e : SmoothEmbedding I J n N M ↦ e x :=
  (ContMDiffMap.continuous_eval_const_manifoldWeakWhitney x).comp continuous_toContMDiffMap

/-- Evaluation at a fixed source point, bundled as a continuous map on smooth embeddings. -/
noncomputable def evalAt (x : N) : C(SmoothEmbedding I J n N M, M) :=
  ⟨fun e ↦ e x, continuous_eval_const x⟩

@[simp]
theorem evalAt_apply (x : N) (e : SmoothEmbedding I J n N M) : evalAt x e = e x := by
  rw [evalAt]
  exact congrFun (ContinuousMap.coe_mk (fun e : SmoothEmbedding I J n N M ↦ e x) _) e

/-- A Hausdorff target gives a Hausdorff space of smooth embeddings. -/
theorem t2Space_weakWhitney [T2Space M] : T2Space (SmoothEmbedding I J n N M) :=
  isEmbedding_toContMDiffMap.t2Space

scoped[TauCeti.SmoothEmbeddingWeakWhitney] attribute [instance]
  TauCeti.SmoothEmbedding.t2Space_weakWhitney ContMDiffMap.t2Space_manifoldWeakWhitney

end TauCeti.SmoothEmbedding
