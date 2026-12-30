import TauCeti.Geometry.Manifold.SmoothEmbedding.Topology

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.SmoothEmbeddingWeakWhitney

namespace TauCeti.SmoothEmbedding.Consumer

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M]

section CompactSource

variable [CompactSpace N] [IsManifold I ∞ N] [IsManifold J ∞ M]

#synth TopologicalSpace (SmoothEmbedding I J ∞ N M)
#synth TopologicalSpace C^∞⟮I, N; J, M⟯

example {P : Type*} [TopologicalSpace P] {f : P → SmoothEmbedding I J ∞ N M}
    (hf : Continuous fun p ↦ (f p).toContMDiffMap) : Continuous f :=
  continuous_weakWhitney_iff.2 hf

example {P : Type*} {l : Filter P} {f : P → SmoothEmbedding I J ∞ N M}
    {e : SmoothEmbedding I J ∞ N M} :
    Tendsto f l (𝓝 e) ↔ Tendsto (fun p ↦ (f p).toContMDiffMap) l (𝓝 e.toContMDiffMap) :=
  tendsto_weakWhitney_iff

example (e : SmoothEmbedding I J ∞ N M) (x : N) : evalAt x e = e x :=
  evalAt_apply x e

example [T2Space M] : T2Space (SmoothEmbedding I J ∞ N M) :=
  inferInstance

end CompactSource

section Identity

variable [CompactSpace N] [IsManifold I ∞ N]

#synth TopologicalSpace (SmoothEmbedding I I ∞ N N)

example : (ContMDiffMap.id : C^∞⟮I, N; I, N⟯) ∈
    Set.range (toContMDiffMap : SmoothEmbedding I I ∞ N N → C^∞⟮I, N; I, N⟯) :=
  contMDiffMap_id_mem_range_toContMDiffMap

end Identity

section OpenInclusion

variable [IsManifold J ∞ M] (s : TopologicalSpace.Opens M) [CompactSpace s]

#synth TopologicalSpace (SmoothEmbedding J J ∞ s M)

example : (SmoothEmbedding.ofOpens (I := J) (n := ∞) s).toContMDiffMap ∈
    Set.range (toContMDiffMap : SmoothEmbedding J J ∞ s M → C^∞⟮J, s; J, M⟯) :=
  mem_range_toContMDiffMap_iff.2 (SmoothEmbedding.ofOpens (I := J) (n := ∞) s).isSmoothEmbedding

example : ∃ e : SmoothEmbedding J J ∞ s M, ∀ x, e x = x :=
  ⟨SmoothEmbedding.ofOpens s, SmoothEmbedding.ofOpens_apply s⟩

end OpenInclusion

end TauCeti.SmoothEmbedding.Consumer
