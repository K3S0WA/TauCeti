# Canonical Roadmap A inventory — all 122 labelled targets

Generated locally at 2026-12-20T20:40:05Z. Canonical source: TauCetiRoadmap revision `7aa8c96fd2d4e625cdb91f1330aeb7e5a8cebf71`.
Implementation reference: `tauceti/main` at `c56d11703a4ecee25d7a6158511799381da786a6`; pinned Mathlib
`59eeb892afd065d2c2235b764388c2ea2f47e00b`, Lean `4.38.0-rc1`.

**Coverage:** AccessibleLimits 31,
WeakFactorizationSystems 32,
ModelCategories 59; total **122/122**.
`Suggested.lean` explicitly says that it is not exhaustive, so it was not used as the target list.
The statement and `Needs` below are exact paragraphs from the canonical README, with physical
source lines joined by spaces. A missing `Needs` paragraph is reported, not invented. `Section
Dependencies` preserves the corresponding `### Dependencies` block verbatim when one exists.

The three states used for planning are `ready`, `waiting`, and `taken by others`; `statement
checked` describes an existing local receipt/bundle, not a fourth proof-ready claim. Source
fidelity and current compilation are separate checks: this inventory does not revalidate all old
receipts, is not external CI, and does not replace a fresh target-level audit before a new branch.
The exact legacy records, receipt restrictions and suffixed-row mappings survive in
[the verbatim extract](modelcategorytheory-a-legacy-extract.md). No Roadmap B target is added by
this migration and Smith remains blocked by the file overlap on live #59133.


## AccessibleLimits — 1.1 Directed colimits of a set of presentable objects

### AccessibleLimits §1.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:90–100`; raw-source SHA-256 `b1c5f576ce973cf68dc9a1e5ce920abdc7a5d30a0e3b7ca72b59b215840f73e4`.

Planning state: **taken by others**.

**Statement.** Prove: let `K` be κ-accessible and `S` a set of κ-presentable objects. The full subcategory `lim→ S` of objects that are κ-filtered colimits of objects of `S` is closed under κ-filtered colimits in `K`, is κ-accessible, and its κ-presentable objects are the retracts in `K` of objects of `S`. An object `E` lies in `lim→ S` exactly when every map from a κ-presentable object of `K` to `E` factors through an object of `S`. (Pos, Prop. 1.2, p. 6.)

**Proof route.** Positselski's: for `E` satisfying the factorization condition, the canonical diagram of `E` over `S` is cofinal in its canonical diagram over all κ-presentable objects.

**Needs.** Mathlib `Presentable/Dense.lean`, `Functor.Final`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Already supplied by the current public libraries: Tau Ceti ObjectProperty/CardinalInd.lean; #59460 at c8ce5e1dee; current tauceti/main checked. No duplicate wrapper is requested.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### AccessibleLimits §1.1.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:101–109`; raw-source SHA-256 `ead1a071beaa0b238a1d9fad52b7383369c7ed4a9210a48e3e63d2a6695484d6`.

Planning state: **statement checked**.

**Statement.** Prove: for regular `λ ≤ κ`, a λ-accessible category has colimits of λ-indexed chains, and a λ-accessible functor preserves κ-filtered colimits and colimits of λ-indexed chains.

**Proof route.** A κ-filtered category is λ-filtered; the ordinal `λ` is a λ-directed poset because `λ` is regular, so a λ-indexed chain is a λ-filtered diagram. (Implicit in Pos, the deduction of Cor. 9.2 from Thm 9.1, p. 28.)

**Needs.** Mathlib `IsCardinalFiltered`, `isCardinalFiltered_preorder`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### AccessibleLimits §1.1.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:110–117`; raw-source SHA-256 `f6ef093ab56347ef99482a7456a2847b8c4d9f72bbc4d58ed547efdcbb061892`.

Planning state: **statement checked**.

**Statement.** Prove: a product of fewer than κ κ-accessible categories is κ-accessible, and a family is κ-presentable exactly when each component is. (Pos, Prop. 2.1, p. 7.)

**Proof route.** κ-filtered colimits commute with κ-small products of sets, and a κ-small product of κ-filtered categories is κ-filtered.

**Needs.** Mathlib `IsCardinalFiltered`, `HasCardinalLT`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## AccessibleLimits — 1.2 Equifiers

### AccessibleLimits §1.2.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:126–129`; raw-source SHA-256 `170eed6112080f35f4179df13eef7447d75c976b8be0d2f8d9f3693d7dfc84e0`.

Planning state: **statement checked**.

**Statement.** Define, for functors `F, G : K ⥤ L` and natural transformations `φ, ψ : F ⟶ G`, the equifier `equifier φ ψ : ObjectProperty K` of the objects `X` with `φ.app X = ψ.app X`, and the joint equifier of a family of such pairs.

**Needs.** No explicit target-local *Needs:* paragraph.

**Section Dependencies.** Mathlib.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

**Legacy normalization.** (unsuffixed) → statement checked, (unsuffixed) → statement checked.

### AccessibleLimits §1.2.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:130–132`; raw-source SHA-256 `faf8943561f119ea3ccb40f8c4dbc75a50aeb85c521272fe198a4f85a369f9bc`.

Planning state: **statement checked**.

**Statement.** Prove: the equifier is replete, is closed under every colimit that `F` preserves and under every limit that `G` preserves.

**Needs.** No explicit target-local *Needs:* paragraph.

**Section Dependencies.** Mathlib.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### AccessibleLimits §1.2.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:133–142`; raw-source SHA-256 `c7d0b12b0b61142301c413f5700a358d1b3b0b596dcc0ba5ddf823f96d371c39`.

Planning state: **waiting**.

**Statement.** Prove: under `(κ, λ)`, if `F` preserves κ-presentable objects, every map in `K` from a κ-presentable object to an object of the equifier factors through an object of the equifier that is κ-presentable in `K`. (Pos, Prop. 3.2, pp. 7–8.)

**Proof route.** Positselski's: write the target as a κ-filtered colimit of κ-presentable objects and build a λ-indexed chain along which `φ` and `ψ` are successively equalized; its colimit is κ-presentable, being a κ-small colimit of κ-presentable objects, and `F` of it is the colimit of the chain of images.

**Needs.** §1.2.1; Mathlib `isCardinalPresentable_of_isColimit`, `Presentable/Dense.lean`.

**Section Dependencies.** Mathlib.

**Availability / next-work assessment.** No independent next-work package: AccessibleLimits §1.2.1 is locally checked but not upstream. No-stacking forbids using it as a fresh dependency; the mathematical gap may nevertheless be closed locally.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### AccessibleLimits §1.2.4

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:143–150`; raw-source SHA-256 `43a0798e43c71981780a6c79cc5b8d93c6d55e28f980fbe8f33f6737ed100b90`.

Planning state: **waiting**.

**Statement.** Prove: under `(κ, λ)` with `F` preserving κ-presentable objects, the equifier is κ-accessible, an object of it is κ-presentable exactly when it is κ-presentable in `K`, and the inclusion preserves κ-filtered colimits and colimits of λ-indexed chains. (Pos, Thm 3.1, p. 7.)

**Proof route.** §1.1.1 with `S` the κ-presentable objects of `K` lying in the equifier, and §1.2.3.

**Needs.** §1.1.1, §1.2.2, §1.2.3.

**Section Dependencies.** Mathlib.

**Availability / next-work assessment.** Waiting on AccessibleLimits §1.2.3. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### AccessibleLimits §1.2.5

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:151–154`; raw-source SHA-256 `26b5ce0aa31406426485e48d06c4e28fb7e4026d38deb099e7feae318374c424`.

Planning state: **waiting**.

**Statement.** Prove the same for the joint equifier of fewer than κ pairs. (Pos, Rem. 3.3, pp. 8–9.)

**Needs.** §1.1.3, §1.2.4.

**Section Dependencies.** Mathlib.

**Availability / next-work assessment.** Waiting on AccessibleLimits §1.2.4. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## AccessibleLimits — 2.1 The inserter of two accessible functors

### AccessibleLimits §2.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:172–180`; raw-source SHA-256 `ee0ec11c5ab1678b95c1ef3d84d274c3a79d505408027afc5640c4a77d6bf94b`.

Planning state: **taken by others**.

**Statement.** Prove: if `K` and `L` have κ-filtered colimits, `F` and `G` preserve them and `F X` is κ-presentable, then `(X, ψ)` is κ-presentable in `Inserter F G` whenever `X` is κ-presentable. (Pos, Prop. 4.2, pp. 9–10; the hypotheses are the standing assumptions of Pos, §4, p. 9.)

**Proof route.** The hom set out of `(X, ψ)` is an equalizer of hom sets out of `X` and out of `F X`, and κ-filtered colimits commute with equalizers.

**Needs.** Mathlib `Inserter`, `Inserter.proj`.

**Section Dependencies.** Layer 1 (§1.1.3).

**Availability / next-work assessment.** Already supplied by the current public libraries: Mathlib CategoryTheory/Inserter/Accessible.lean:56–78, public instance; pinned Mathlib 59eeb892. No duplicate wrapper is requested.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

**Library evidence note.** Mathlib documents the inserter accessibility file as active WIP: the presentability instance and pentagon lemma exist, while finality and accessibility are its remaining TODOs. These states are assigned by actual declarations, not its introductory claim that the file proves the whole theorem.

### AccessibleLimits §2.1.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:181–187`; raw-source SHA-256 `e96d368e82ee0e2298b06962f45d2bef9bdf69278f5567c85926f3393b1fbe24`.

Planning state: **taken by others**.

**Statement.** Prove the chain-construction lemma: under `(κ, λ)` with `F` preserving κ-presentable objects, for `(K, φ)` in the inserter, κ-presentable `S`, `T`, maps `S ⟶ T ⟶ K` and `σ : F S ⟶ G T` compatible with `φ`, there are `(U, ψ)` in the inserter with `U` κ-presentable, a map `(U, ψ) ⟶ (K, φ)` and a map `T ⟶ U` over `K` such that `ψ` restricted to `F S` is `σ` followed by `G T ⟶ G U`. (Pos, Lemma 4.5, pp. 10–13.)

**Needs.** §2.1.1; Mathlib `isCardinalPresentable_of_isColimit`.

**Section Dependencies.** Layer 1 (§1.1.3).

**Availability / next-work assessment.** Already supplied by the current public libraries: Mathlib CategoryTheory/Inserter/Accessible.lean:1072–1170, exists_Δ_of_pentagon; U is a κ-presentable inserter with the claimed maps and equations; exact target content is therefore already supplied, not an unfinished TODO. No duplicate wrapper is requested.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

**Library evidence note.** Mathlib documents the inserter accessibility file as active WIP: the presentability instance and pentagon lemma exist, while finality and accessibility are its remaining TODOs. These states are assigned by actual declarations, not its introductory claim that the file proves the whole theorem.

### AccessibleLimits §2.1.3

**Post-preflight outcome (2026-12-20):** Direct proof accepted locally at `f551c70c98bd…`, source SHA-256 `f1758140c5550ea0c740df00cc4abb7fd3c051a709cd7926fef09d6a80d4fd73`; clean six-stage receipt and independent coordinator replay. Its independent cofinality alternative is also accepted locally after exact-byte coordinator replay, ordinary public consumer and 20-declaration private-artifact checks; B has no fresh full receipt and remains an alternative proof, not a second package. This supersedes only the earlier planning state below, not the canonical statement or dependencies. Receipt and review: `inserter-finality-a-coordinator-review.md` and `inserter-finality-a-coordinator-receipt.json`.

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:188–193`; raw-source SHA-256 `017ac547431e2112f2b82db0e52123f810f4b1ad16db3c9ef2137e825ba771e4`.

Planning state: **ready**.

**Statement.** Prove: for `(K, φ)` in the inserter, the category of objects of the inserter with κ-presentable underlying object over `(K, φ)` is κ-filtered, and its projection to the canonical diagram of `K` is final. (Pos, Props 4.3, 4.4, pp. 10, 13–16.)

**Needs.** §2.1.2; Mathlib `Functor.Final`, `IsCardinalFiltered`.

**Section Dependencies.** Layer 1 (§1.1.3).

**Availability / next-work assessment.** Its required target-level dependencies are in current public libraries and no live claimant was found by the recorded checks. Readiness is conditional on the usual fresh declaration/PR/Intention audit before proof start, and is not PR or CI approval.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

**Library evidence note.** Mathlib documents the inserter accessibility file as active WIP: the presentability instance and pentagon lemma exist, while finality and accessibility are its remaining TODOs. These states are assigned by actual declarations, not its introductory claim that the file proves the whole theorem.

### AccessibleLimits §2.1.4

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:194–200`; raw-source SHA-256 `fa3a51e779ff891aa92ba2a39bf5d28324aa4e23dd7aca8a2ce86f3f64492947`.

Planning state: **waiting**.

**Statement.** Prove: under `(κ, λ)` with `F` preserving κ-presentable objects, `Inserter F G` is κ-accessible, `(X, ψ)` is κ-presentable exactly when `X` is, and `Inserter.proj` preserves κ-filtered colimits and colimits of λ-indexed chains, is conservative and preserves and reflects κ-presentable objects. (Pos, Thm 4.1, p. 9.)

**Needs.** §2.1.1, §2.1.3; Mathlib `Inserter/Limits.lean`.

**Section Dependencies.** Layer 1 (§1.1.3).

**Availability / next-work assessment.** Waiting on AccessibleLimits §2.1.3. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

**Library evidence note.** Mathlib documents the inserter accessibility file as active WIP: the presentability instance and pentagon lemma exist, while finality and accessibility are its remaining TODOs. These states are assigned by actual declarations, not its introductory claim that the file proves the whole theorem.

### AccessibleLimits §2.1.5

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:201–205`; raw-source SHA-256 `3bf7a37f34997c55f97bf31a3058d2aff09d45312694a0f07a824394828ce8fc`.

Planning state: **waiting**.

**Statement.** Prove the same for the joint inserter of fewer than κ pairs of functors. (Pos, Rem. 4.6, p. 17.)

**Needs.** §1.1.3, §2.1.4.

**Section Dependencies.** Layer 1 (§1.1.3).

**Availability / next-work assessment.** Waiting on AccessibleLimits §2.1.4. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

**Library evidence note.** Mathlib documents the inserter accessibility file as active WIP: the presentability instance and pentagon lemma exist, while finality and accessibility are its remaining TODOs. These states are assigned by actual declarations, not its introductory claim that the file proves the whole theorem.

### AccessibleLimits §2.1.6

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:206–208`; raw-source SHA-256 `68d9b402838b01b2f2c8baea6834454172962e26cc86a3f886793702f6870100`.

Planning state: **ready**.

**Statement.** Prove the universal property: functors `X ⥤ Inserter F G` are equivalent to pairs of a functor `H : X ⥤ K` and a natural transformation `H ⋙ F ⟶ H ⋙ G`.

**Needs.** No explicit target-local *Needs:* paragraph.

**Section Dependencies.** Layer 1 (§1.1.3).

**Availability / next-work assessment.** Its required target-level dependencies are in current public libraries and no live claimant was found by the recorded checks. Readiness is conditional on the usual fresh declaration/PR/Intention audit before proof start, and is not PR or CI approval.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

**Library evidence note.** Mathlib documents the inserter accessibility file as active WIP: the presentability instance and pentagon lemma exist, while finality and accessibility are its remaining TODOs. These states are assigned by actual declarations, not its introductory claim that the file proves the whole theorem.



## AccessibleLimits — 3.1 Pseudopullbacks

### AccessibleLimits §3.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:226–236`; raw-source SHA-256 `a7b854902ea64e832d483ae1bb72fffadbd9ea7d608f67931daf948267ece021`.

Planning state: **waiting**.

**Statement.** Prove: under `(κ, λ)`, if `F : A ⥤ B` and `G : C ⥤ B` both preserve κ-presentable objects, then `CategoricalPullback F G` is κ-accessible, a triple `(a, c, θ)` is κ-presentable exactly when `a` and `c` are, and both projections preserve κ-filtered colimits, colimits of λ-indexed chains and κ-presentable objects. (Pos, Cor. 5.1, p. 17.)

**Proof route.** The inserter of `(a, c) ↦ (F a, G c)` and `(a, c) ↦ (G c, F a)` gives quadruples `(a, c, θ', θ'')`; the joint equifier of the two composites with identities gives the triples with `θ'` invertible.

**Needs.** §1.1.3, §1.2.5, §2.1.4; Mathlib `CategoricalPullback`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on AccessibleLimits §1.2.5, AccessibleLimits §2.1.4. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### AccessibleLimits §3.1.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:237–243`; raw-source SHA-256 `f298939017e98db2d2562df80c8c802d3e805a547e4a79f6709ca8ff442bfbc1`.

Planning state: **waiting**.

**Statement.** Prove the same for the iso-inserter of `P, Q : H ⥤ G`, the category of pairs `(h, P h ≅ Q h)`. (Pos, Rem. 5.2, pp. 18–19.)

**Needs.** §3.1.1.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on AccessibleLimits §3.1.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## AccessibleLimits — 3.2 Isofibrations

### AccessibleLimits §3.2.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:244–249`; raw-source SHA-256 `7adccf4d14ee2d86cd9463ea353193dc321ea58b75e43af3d149bbf784163629`.

Planning state: **waiting**.

**Statement.** Define `Functor.IsIsofibration P` for `P : E ⥤ B`: for every object `e` and isomorphism `P e ≅ b` there are an isomorphism `e ≅ e'` and an equality `P e' = b` carrying the first to the second. Prove: isomorphisms of categories, composites and base changes of isofibrations are isofibrations; inclusions of replete full subcategories, `Inserter.proj`, the projections of a categorical pullback, and the forgetful functors of §5.1 are isofibrations.

**Needs.** No explicit target-local *Needs:* paragraph.

**Section Dependencies.** Layers 1, 2.

**Availability / next-work assessment.** No independent next-work package: AccessibleLimits §5.1.1, AccessibleLimits §5.1.2 is locally checked but not upstream. No-stacking forbids using it as a fresh dependency; the mathematical gap may nevertheless be closed locally.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### AccessibleLimits §3.2.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:250–259`; raw-source SHA-256 `1b16ea0fe934b97ff54472c38175dbc7a846069a19b5d1bd7c8fc8c614e279e3`.

Planning state: **waiting**.

**Statement.** Prove: for an isofibration `P : E ⥤ B` and any `F : A ⥤ B`, the functor from the strict pullback of categories to `CategoricalPullback F P` sending `(a, e)` to `(a, e, 𝟙)` is an equivalence, compatible with the projections to `A` and `E`. (Joyal–Street, Thm 1; used at GKR, proof of Lemma 2.14, p. 8.)

**Proof route.** The functor is fully faithful for any `P`; essential surjectivity lifts the isomorphism `θ` through `P`.

**Needs.** §3.2.1; Mathlib `CategoricalPullback`, `Cat/Limit.lean`.

**Section Dependencies.** Layers 1, 2.

**Availability / next-work assessment.** Waiting on AccessibleLimits §3.2.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## AccessibleLimits — 4.1 Functor categories

### AccessibleLimits §4.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:276–285`; raw-source SHA-256 `3b8e2331b50c783d1bd5e120367f1c58c12c2e4f93cdb73f9b9f2d797aff0ade`.

Planning state: **waiting**.

**Statement.** Prove: under `(κ, λ)`, for a κ-small category `C` and a κ-accessible `K` with colimits of λ-indexed chains, `C ⥤ K` is κ-accessible and a functor is κ-presentable exactly when all its values are. (Pos, Thm 6.1, p. 19.)

**Proof route.** The joint inserter of "source" and "target" from the product over objects to the product over arrows gives families of maps; the joint equifier over composable pairs and over objects gives the functors.

**Needs.** §1.1.3, §1.2.5, §2.1.5.

**Section Dependencies.** Layers 1, 2.

**Availability / next-work assessment.** Waiting on AccessibleLimits §1.2.5, AccessibleLimits §2.1.5. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## AccessibleLimits — 5.1 The categories

### AccessibleLimits §5.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:303–305`; raw-source SHA-256 `2005b62661a8fd097c2c76b85112a2a349eca849a6c49555a7b9115ccd57bcfe`.

Planning state: **statement checked**.

**Statement.** Construct equivalences, over the base category, `Endofunctor.Algebra T ≌ Inserter T (𝟭 _)` and `Endofunctor.Coalgebra T ≌ Inserter (𝟭 _) T`.

**Needs.** No explicit target-local *Needs:* paragraph.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### AccessibleLimits §5.1.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:306–311`; raw-source SHA-256 `b92a1c72806e1f772c8c787aa1164d133cc6f583b78cf47abcedd02ecad73553`.

Planning state: **statement checked**.

**Statement.** Define the category `PointedEndofunctor.Algebra R η` of algebras for a pointed endofunctor `(R, η : 𝟭 ⟶ R)`: algebras `(X, a : R X ⟶ X)` of the endofunctor with `η_X ≫ a = 𝟙`; and dually `CopointedEndofunctor.Coalgebra L ε` for `(L, ε : L ⟶ 𝟭)`. Identify each with an equifier in the corresponding inserter, and identify `Monad.Algebra` and `Comonad.Coalgebra` with joint equifiers of two pairs.

**Needs.** No explicit target-local *Needs:* paragraph.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### AccessibleLimits §5.1.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:312–319`; raw-source SHA-256 `4ee49e51a82808490b0e9cefa73bb11693f1f277da32907f2801d887484f150c`.

Planning state: **waiting**.

**Statement.** Prove: the forgetful functors of all six categories are faithful, conservative isofibrations; on the coalgebra side they create the colimits that exist in the base, on the algebra side the limits. (GKR, proof of Lemma 2.11, p. 7.)

**Needs.** §3.2.1; Mathlib `Inserter/Limits.lean`, `Monad/Limits.lean`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on AccessibleLimits §3.2.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## AccessibleLimits — 5.2 Accessibility

### AccessibleLimits §5.2.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:320–330`; raw-source SHA-256 `a6fd5ac1bb4500bb6a83efa2b2a6280bb17435ba7b1ac5182d19766d465def3f`.

Planning state: **waiting**.

**Statement.** Prove: under `(κ, λ)` for an endofunctor `T` of `K`, the categories of coalgebras for `T`, for a copointed structure on `T`, and for a comonad structure on `T` are κ-accessible with colimits of λ-indexed chains, a coalgebra is κ-presentable exactly when its underlying object is, and the forgetful functor preserves κ-filtered colimits and colimits of λ-indexed chains.

**Proof route.** The inserter of `(𝟭, T)` by §2.1.4, whose source functor is the identity, followed by the joint equifier of §5.1.2 by §1.2.5, whose source functors are the forgetful functor and, for the coassociativity, the forgetful functor again.

**Needs.** §1.2.5, §2.1.4, §5.1.2.

**Section Dependencies.** Layers 1, 2 and §3.2.1.

**Availability / next-work assessment.** Waiting on AccessibleLimits §1.2.5, AccessibleLimits §2.1.4. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### AccessibleLimits §5.2.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:331–340`; raw-source SHA-256 `93a7edefc83e1488ce7aa2ab608599ffd2b35b6056a4a48f450625ce7d99b7c6`.

Planning state: **waiting**.

**Statement.** Prove: under `(κ, λ)`, if moreover `T` preserves κ-presentable objects, the same holds for the categories of algebras for `T`, for a pointed structure on `T`, and for a monad structure on `T`. (AR, Thm 2.78 is the cardinal-free form.)

**Proof route.** The inserter of `(T, 𝟭)`, followed by the joint equifier whose source functors are the forgetful functor `U` for the unit law and `U ⋙ T ⋙ T` for the associativity; both preserve κ-presentable objects by §2.1.4 and the hypothesis on `T`.

**Needs.** §1.2.5, §2.1.4, §5.1.2.

**Section Dependencies.** Layers 1, 2 and §3.2.1.

**Availability / next-work assessment.** Waiting on AccessibleLimits §1.2.5, AccessibleLimits §2.1.4. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## AccessibleLimits — 6.1 The limit theorem

### AccessibleLimits §6.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:356–370`; raw-source SHA-256 `c4a6d17736c66b95d820a8adb2f0635d8028749c0407321e915dded11575be31`.

Planning state: **waiting**.

**Statement.** Prove: for accessible categories and accessible functors, the inserter, the equifier, the pseudopullback and the categories of (co)algebras of Layer 5 for accessible (co)pointed endofunctors and (co)monads are accessible, and their projections and forgetful functors are accessible. (Pos, Cor. 9.2, p. 28; Makkai–Paré, Thm 5.1.6.)

**Proof route.** Choose a regular `λ` for which all the categories and functors involved are λ-accessible; by §1.1.2 they have and preserve colimits of λ-indexed chains. Mathlib's uniformization, applied to the finite family of functors, gives `κ` sharply above `λ` for which the categories are κ-accessible and the source functors preserve κ-presentable objects, so `(κ, λ)` holds.

**Needs.** §1.1.2, §1.2.4, §2.1.4, §3.1.1, §5.2.1, §5.2.2; Mathlib `IsCardinalAccessibleCategory.uniformization_of_small`, `Cardinal.SharplyLT`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on AccessibleLimits §1.2.4, AccessibleLimits §2.1.4, AccessibleLimits §3.1.1, AccessibleLimits §5.2.1, AccessibleLimits §5.2.2. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## AccessibleLimits — 6.2 Preimages of accessibly embedded subcategories

### AccessibleLimits §6.2.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:371–380`; raw-source SHA-256 `5cd4bafdc566053b11e5da2269da49b05005667179e26c09132f123c9332e3f2`.

Planning state: **waiting**.

**Statement.** Prove: let `F : K ⥤ M` be an accessible functor between accessible categories and `P` a replete full subcategory of `M` that is accessible and accessibly embedded. Then the preimage of `P` under `F` is accessible and accessibly embedded in `K`. (AR, Rem. 2.50; HTT, Prop. A.2.6.5 and Cor. A.2.6.7 are the case of presentable categories.)

**Proof route.** The preimage is the strict pullback of the inclusion of `P`, an isofibration, along `F`; apply §3.2.2, then §6.1.1 for the pseudopullback, then invariance under equivalence.

**Needs.** §3.2.2, §6.1.1; Mathlib `Equivalence.isAccessibleCategory`.

**Section Dependencies.** Layers 1–5.

**Availability / next-work assessment.** Waiting on AccessibleLimits §3.2.2, AccessibleLimits §6.1.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### AccessibleLimits §6.2.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:381–385`; raw-source SHA-256 `349b25626c84d66b016d047383f72801761cddca291838383d6b5b890a2d9d86`.

Planning state: **waiting**.

**Statement.** Prove: the intersection of a small family of accessible, accessibly embedded replete full subcategories of an accessible category is accessible and accessibly embedded.

**Needs.** §6.2.1, §1.1.3.

**Section Dependencies.** Layers 1–5.

**Availability / next-work assessment.** Waiting on AccessibleLimits §6.2.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## AccessibleLimits — 7.1 Completeness and adjoint functor theorems

### AccessibleLimits §7.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:402–410`; raw-source SHA-256 `78c3321aa416b0e2c999c7a6c34d2f42a3b9e899bef43fa1a2a93fbefc11eb81`.

Planning state: **taken by others**.

**Statement.** Prove: a locally presentable category has all small limits. (AR, Cor. 1.28.)

**Proof route.** A locally κ-presentable category is equivalent to a reflective subcategory of the category of presheaves on its κ-presentable objects, closed under κ-filtered colimits; reflective subcategories of complete categories are complete.

**Needs.** Mathlib `IsCardinalLocallyPresentable.iff_exists_isStrongGenerator`, `Presentable/Dense.lean`, `hasLimits_of_reflective`.

**Section Dependencies.** Mathlib.

**Availability / next-work assessment.** Already supplied by the current public libraries: Tau Ceti Presentable/LocallyPresentable.lean:55, hasLimitsOfSize_of_isLocallyPresentable; current tauceti/main. No duplicate wrapper is requested.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### AccessibleLimits §7.1.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:411–428`; raw-source SHA-256 `f43d4aca5cb94c95d2cbdf4f1a2bfaf3c9689c4ef6de6eb2fecdeadcb779003d`.

Planning state: **taken by others**.

**Statement.** Prove: a functor from a locally presentable category to a locally small category is a left adjoint exactly when it preserves small colimits; a functor between locally presentable categories is a right adjoint exactly when it is accessible and preserves small limits; a right adjoint between locally presentable categories is accessible. (AR, Thm 1.66.)

**Proof route.** For the right adjoint, Mathlib's solution-set condition for accessible functors and the general adjoint functor theorem, with §7.1.1. For the left adjoint, let `F : C ⥤ D` preserve colimits and let `A` be the small dense subcategory of κ-presentable objects of `C`. For `d` in `D` let `c_d` be the colimit in `C` of the small diagram of pairs `(a, F a ⟶ d)` with `a` in `A`; since `F` preserves it there is a map `F c_d ⟶ d`, and every `F c ⟶ d` factors through it because `c` is the colimit of its canonical diagram over `A`. Of `D` this uses only that it is locally small, so that the diagram is small. This is the solution-set condition for `F.op`, and the general adjoint functor theorem applies to `F.op` because `Cᵒᵖ` is complete; `Adjunction.unop` returns the adjunction.

**Needs.** §7.1.1; Mathlib `SolutionSetCondition.lean`, `isRightAdjoint_of_preservesLimits_of_solutionSetCondition`, `Presentable/Dense.lean`, `Adjunction.unop`, `Adjunction.isCardinalPresentable_leftAdjoint_obj`.

**Section Dependencies.** Mathlib.

**Availability / next-work assessment.** Already supplied by the current public libraries: Tau Ceti Presentable/AdjointFunctorTheorems.lean:77,133, both adjoint functor theorems; current tauceti/main. No duplicate wrapper is requested.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### AccessibleLimits §7.1.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:429–440`; raw-source SHA-256 `de41e4594b2770a6fe889c5ec2c17102a91291485d7c0a762765513c2edd5238`.

Planning state: **statement checked**.

**Statement.** Prove: an accessible category is complete exactly when it is cocomplete. (AR, Cor. 2.47.)

**Proof route.** A cocomplete accessible category is locally presentable, hence complete by §7.1.1. For the converse, let `C` be κ-accessible and complete; the restricted Yoneda functor from `C` to presheaves on its κ-presentable objects is fully faithful, preserves limits and κ-filtered colimits, so it satisfies the solution-set condition and has a left adjoint by the general adjoint functor theorem. So `C` is reflective in a cocomplete category, hence cocomplete.

**Needs.** §7.1.1; Mathlib `SolutionSetCondition.of_isCardinalAccessible`, `isRightAdjoint_of_preservesLimits_of_solutionSetCondition`, `Presentable/Dense.lean`, `Presentable/Presheaf.lean`, `hasColimits_of_reflective`.

**Section Dependencies.** Mathlib.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### AccessibleLimits §7.1.4

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md:441–444`; raw-source SHA-256 `d0bfbecd31b38d4483148834bffeb642bb28fc0f68e1016c4b92ad1573da1c47`.

Planning state: **taken by others**.

**Statement.** Prove: for a small category `C` and a locally presentable `K`, `C ⥤ K` is locally presentable.

**Needs.** §7.1.1; Mathlib `Presentable/Presheaf.lean`.

**Section Dependencies.** Mathlib.

**Availability / next-work assessment.** Already supplied by the current public libraries: Mathlib CategoryTheory/Presentable/Presheaf.lean:82–102; cardinal and cardinal-free small diagram-category locally-presentable instances; current pin. No duplicate wrapper is requested.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## WeakFactorizationSystems — 1.1 Closure properties

### WeakFactorizationSystems §1.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:84–87`; raw-source SHA-256 `f6eb2315059373bd50c326c04b54b2bbaa5651306c5a3868b74661380bfc40c5`.

Planning state: **statement checked**.

**Statement.** Prove: if `I ≤ J.rlp.llp` then `I.rlp.llp ≤ J.rlp.llp`. (Standard.)

**Needs.** Mathlib `le_llp_iff_le_rlp`, `antitone_llp`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §1.1.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:88–92`; raw-source SHA-256 `13a5f5f6d851694cfb2754f59febbf9fbffef56f3c0b0a901cb9bcb24f3ecfba`.

Planning state: **taken by others**.

**Statement.** Prove: for an adjunction `F ⊣ G` and a class `I` in the source of `F`, `(I.map F).rlp = (I.rlp).inverseImage G` and `(I.rlp.llp).map F ≤ (I.map F).rlp.llp`. (Standard.)

**Needs.** Mathlib `Adjunction.hasLiftingProperty_iff`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Already supplied by the current public libraries: Tau Ceti MorphismProperty/LiftingProperty.lean:93–113, rlp_strictMap and strictMap_llp_le_llp; current tauceti/main. No duplicate wrapper is requested.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §1.1.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:93–101`; raw-source SHA-256 `485424aa60c5955af855f686f44457dfcbff888bb3150fb957130bfe4218008a`.

Planning state: **ready**.

**Statement.** Prove: a weak factorization system `(L, R)` on `C` induces one on `Cᵒᵖ`, on `Over X` and `Under X` with the classes created by the forgetful functor, and on a product of categories. A functorial factorization realizes at most one weak factorization system: its classes are the retracts of the maps `Lfun f`, respectively `Rfun f`. (GKR, Def. 2.1 and footnote 3, pp. 5–6.)

**Needs.** Mathlib `IsWeakFactorizationSystem`, `RetractArgument.lean`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Its required target-level dependencies are in current public libraries and no live claimant was found by the recorded checks. Readiness is conditional on the usual fresh declaration/PR/Intention audit before proof start, and is not PR or CI approval.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## WeakFactorizationSystems — 1.2 The two-variable calculus

### WeakFactorizationSystems §1.2.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:102–110`; raw-source SHA-256 `3ef3fe537040eab4a584c83f95632823796baeabf6a35dedf5dd58dfbd3289ff`.

Planning state: **ready**.

**Statement.** Prove: let `F : C₁ ⥤ C₂ ⥤ C₃` be part of an adjunction of two variables, and `I₁`, `I₂`, `K` classes of maps of `C₁`, `C₂`, `C₃` such that the pushout-product of a map of `I₁` with a map of `I₂` lies in `K.rlp.llp`. Then the pushout-product of a map of `I₁.rlp.llp` with a map of `I₂.rlp.llp` lies in `K.rlp.llp`. (Hovey, Lemma 4.2.4; Riehl, Lemma 3.10 and Rem. 3.11.)

**Proof route.** Hovey's: transpose twice through the pullback-hom.

**Needs.** Mathlib `rlp_llp_rlp`, `ParametrizedAdjunction.hasLiftingProperty_iff`, `Functor.PushoutObjObj`.

**Section Dependencies.** Mathlib.

**Availability / next-work assessment.** Its required target-level dependencies are in current public libraries and no live claimant was found by the recorded checks. Readiness is conditional on the usual fresh declaration/PR/Intention audit before proof start, and is not PR or CI approval.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## WeakFactorizationSystems — 2.1 Locally presentable categories

### WeakFactorizationSystems §2.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:127–136`; raw-source SHA-256 `199c1356e17cc6c20be5951503b184502625c82b1056a4e5e46baedbd1fe295f`.

Planning state: **statement checked**.

**Statement.** Prove: in a locally presentable category every small set `I` of maps has `HasSmallObjectArgument` (in `Suggested.lean`, `hasSmallObjectArgument_of_isLocallyPresentable`). (HTT, Prop. A.1.2.5; Beke, Prop. 1.3.)

**Proof route.** Choose a regular κ for which the sources of the maps of `I` are κ-presentable; then `IsCardinalForSmallObjectArgument I κ` holds, the preservation clause being κ-presentability of the sources applied to κ-indexed chains.

**Needs.** Mathlib `IsCardinalForSmallObjectArgument`, `IsCardinalPresentable`, `IsLocallyPresentable`.

**Section Dependencies.** Mathlib.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** Live #59133 supplies the same SmallObjectArgument.lean dependency; local duplicate is never for submission.

### WeakFactorizationSystems §2.1.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:137–142`; raw-source SHA-256 `6cc62daae0109f150e06a5c3f9b498382ac6b7e0dc1659e952ab724bf0f8fa7b`.

Planning state: **statement checked**.

**Statement.** Prove: for `I` small in a locally presentable category, `(I.rlp.llp, I.rlp)` is a weak factorization system, whose left class is described by Mathlib's `llp_rlp_of_hasSmallObjectArgument`. (Standard.)

**Needs.** §2.1.1; Mathlib `llp_rlp_of_hasSmallObjectArgument`, `HasFunctorialFactorization`.

**Section Dependencies.** Mathlib.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** Live #59133 / WFS §2.1.1 and no-stacking gate.

### WeakFactorizationSystems §2.1.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:143–152`; raw-source SHA-256 `05c66eb2fd247409b1edd921b6ed4f39e14cce6e529789f6823daeb6e9daacaa`.

Planning state: **statement checked**.

**Statement.** Prove: for `I` small in a locally presentable category there is a functorial factorization for `(I.rlp.llp, I.rlp)` whose middle-object functor `Arrow C ⥤ C` is accessible. (Rosický, Rem. 4.2 (2).)

**Proof route.** For the cardinal κ of §2.1.1, one step of the small object argument is a pushout of a coproduct indexed by the squares from maps of `I`; the set of such squares is a κ′-accessible functor of the arrow, for a regular κ′ ≥ κ for which the sources and targets of the maps of `I` are κ′-presentable; the iteration of length κ is then a colimit of κ′-accessible functors.

**Needs.** §2.1.1; Mathlib `SmallObject.functor`, `SmallObject.iteration`, the accessibility of `Arrow C`.

**Section Dependencies.** Mathlib.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** Live #59133 / WFS §2.1.1 and no-stacking gate.

### WeakFactorizationSystems §2.1.4

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:153–159`; raw-source SHA-256 `b70f02ead19257180586266ed1f9310204e22df620d975ff8ba6cc791a726046`.

Planning state: **statement checked**.

**Statement.** Prove: in a locally presentable category, if the sources and targets of the maps of a small set `I` are κ-presentable, for a regular cardinal κ, there is a functorial factorization for `(I.rlp.llp, I.rlp)` whose middle-object functor preserves κ-filtered colimits; in particular it preserves filtered colimits when they are finitely presentable. (HTT, Prop. A.1.2.5, with its proof.)

**Needs.** §2.1.3.

**Section Dependencies.** Mathlib.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** Live #59133 / WFS §2.1.1 and no-stacking gate.



## WeakFactorizationSystems — 3.1 The pointed and copointed endofunctors of a factorization

### WeakFactorizationSystems §3.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:177–180`; raw-source SHA-256 `d269fd21b4c7a0bbac6e9d5dea8d3bfce97a0fc90d63c64f723cf7159800bf82`.

Planning state: **statement checked**.

**Statement.** Define, for `FunctorialFactorizationData L R` on `C`, the endofunctors `Lfun`, `Rfun` of `Arrow C` with their copoint `ε` and point `η` of the Conventions (in `Suggested.lean`, `lFun F`, `rFun F`, `copoint F` and `point F`). (GKR, (2.10), p. 7.)

**Needs.** No explicit target-local *Needs:* paragraph.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §3.1.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:181–189`; raw-source SHA-256 `6bdbfcc5f82ed4d93f5e1e640ae03af214fdca6bc83f1ae09b36b5a31f06c4ca`.

Planning state: **statement checked**.

**Statement.** Prove: a functorial factorization, for classes not assumed to form a weak factorization system, realizes a weak factorization system exactly when every `Lfun f` admits a coalgebra structure for `(Lfun, ε)` and every `Rfun f` an algebra structure for `(Rfun, η)`. (GKR, Lemma 3.1, p. 10, after Rosický–Tholen, Thm 2.4.)

**Needs.** §3.1.1, §1.1.3; Part AccessibleLimits §5.1.2.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## WeakFactorizationSystems — 3.2 Accessibility

### WeakFactorizationSystems §3.2.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:190–194`; raw-source SHA-256 `7aadb22d0d76e331292b07213a0846b1193f5a4ed05a8e62e11c5438f745dc6a`.

Planning state: **statement checked**.

**Statement.** Define: a weak factorization system `(L, R)` on a locally presentable category is *accessible* when it has a functorial factorization whose middle-object functor `Arrow C ⥤ C` is accessible. This is a property of the pair of classes (in `Suggested.lean`, `IsAccessibleWFS`). (GKR, Def. 2.4, pp. 5–6; Rosický, Def. 4.1.)

**Needs.** No explicit target-local *Needs:* paragraph.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §3.2.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:195–200`; raw-source SHA-256 `028ff3ea510fca5bacec62e90dbe1a87dfb5704cf8c0e5240474a89e83445ff6`.

Planning state: **statement checked**.

**Statement.** Prove: the weak factorization system generated by a small set of maps in a locally presentable category is accessible (in `Suggested.lean`, `isAccessibleWFS_of_isSmall`). (Rosický, Rem. 4.2 (2); GKR, p. 3.)

**Needs.** §2.1.2, §2.1.3.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §3.2.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:201–207`; raw-source SHA-256 `0b8a68be438780f7bec23484e68f528f99e4364e576e6a7aeb3af6848ad32542`.

Planning state: **statement checked**.

**Statement.** Prove: accessible weak factorization systems are stable under small products of categories and under passage to `Over X` and `Under X`. (Standard.)

**Needs.** §1.1.3, §3.2.1; Mathlib accessibility of `Over`, `Under`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

**Legacy normalization.** a (small products) → statement checked, b (Over X) → statement checked, c (Under X) → statement checked.



## WeakFactorizationSystems — 3.3 Cloven maps

### WeakFactorizationSystems §3.3.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:208–214`; raw-source SHA-256 `30a4ddb005b63145f22c6d00c35cef5c74352c10319d5b5b3752763657ab2ff0`.

Planning state: **statement checked**.

**Statement.** Define `Clov(L)` as the category of coalgebras for `(Lfun, ε)` and `Clov(R)` as the category of algebras for `(Rfun, η)`. An object of `Clov(L)` is a map `f : A ⟶ B` with `s : B ⟶ Z f` such that `f ≫ s = i_f` and `s ≫ p_f = 𝟙`; an object of `Clov(R)` is `g : C ⟶ D` with `r : Z g ⟶ C` such that `i_g ≫ r = 𝟙` and `r ≫ g = p_g`. (GKR, Def. 2.8, p. 6.)

**Needs.** §3.1.1; Part AccessibleLimits §5.1.2.

**Section Dependencies.** Layers 1, 2; Part AccessibleLimits.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §3.3.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:215–225`; raw-source SHA-256 `fc55ccff2aeb39119cfb55af797b66909e3fccbf4feba125372b30b47e1058d8`.

Planning state: **waiting**.

**Statement.** Prove: for an accessible weak factorization system, `Clov(L)` and `Clov(R)` are locally presentable; `Clov(L) ⥤ Arrow C` is a left adjoint isofibration whose image is the class `L`; `Clov(R) ⥤ Arrow C` is a right adjoint isofibration whose image is the class `R`. (GKR, Lemma 2.11, p. 7.)

**Proof route.** Accessibility of both categories by Part AccessibleLimits §6.1.1; the coalgebra category has colimits created by the forgetful functor and the algebra category has limits, so each is locally presentable by Part AccessibleLimits §7.1.3 and the adjoints exist by §7.1.2. The image statements are the retract argument.

**Needs.** §3.3.1; Part AccessibleLimits §5.1.3, §6.1.1, §7.1.2, §7.1.3.

**Section Dependencies.** Layers 1, 2; Part AccessibleLimits.

**Availability / next-work assessment.** Waiting on AccessibleLimits §5.1.3, AccessibleLimits §6.1.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §3.3.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:226–233`; raw-source SHA-256 `a81d6babb73529a7db35980d52d12fec5fdbd92a1c8b1b555b927d2ad832abb3`.

Planning state: **statement checked**.

**Statement.** Prove: for a weak factorization system `(L, R)` with a functorial factorization, a cloven `L`-map `(f, s)` and a map `g` of `L` composable with it, `f ≫ g` has a cloven structure `t` such that `(𝟙, g)` is a morphism `(f, s) ⟶ (f ≫ g, t)` of `Clov(L)`. Dual statement for `R`. (GKR, Lemma 2.12, pp. 7–8.)

**Proof route.** GKR's: `t` is a lift of `g` against `p_{f ≫ g}`, which exists because `L ≤ R.llp`.

**Needs.** §3.3.1.

**Section Dependencies.** Layers 1, 2; Part AccessibleLimits.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

**Legacy normalization.** a (left composition) → statement checked, b (right composition) → statement checked.



## WeakFactorizationSystems — 4.1 Lifted cloven maps

### WeakFactorizationSystems §4.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:254–264`; raw-source SHA-256 `5ca26ad90606fec79463e0d6812f53fe5f6c72564071e3ea8762c3b7a6d0186c`.

Planning state: **statement checked**.

**Statement.** Define, for a weak factorization system `(L, R)` on `M`, the left-lifted pair along a left adjoint and the right-lifted pair along a right adjoint as in the Conventions. Prove `(L.inverseImage V).rlp.llp = L.inverseImage V` for a left adjoint `V` and `(R.inverseImage U).llp.rlp = R.inverseImage U` for a right adjoint `U`, so that each lifted pair is a weak factorization system as soon as it has factorizations. (GKR, (2.2), p. 5.)

**Proof route.** For `V ⊣ G`, `L = R.llp` gives `L.inverseImage V = (R.map G).llp` by §1.1.2 in the opposite categories, and `W.llp.rlp.llp = W.llp`; dually for `U`, from `R = L.rlp`.

**Needs.** §1.1.2; Mathlib `llp_rlp_llp`, `rlp_llp_rlp`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

**Legacy normalization.** a (left lifted classes) → statement checked, b (right lifted classes) → statement checked.

### WeakFactorizationSystems §4.1.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:265–275`; raw-source SHA-256 `10999c2d0bba1f1e3b83270a580fc973cd781691b9fe38873a552622cdb9b03d`.

Planning state: **waiting**.

**Statement.** Prove: for an accessible weak factorization system on `M` and a left adjoint `V : K ⥤ M` between locally presentable categories, the strict pullback of `Clov(L) ⥤ Arrow M` along `Arrow K ⥤ Arrow M` is locally presentable, and its projection to `Arrow K` is a left adjoint isofibration whose image is `L.inverseImage V`. (GKR, (2.13) and Lemma 2.14 (1), p. 8.)

**Proof route.** By §3.3.2 the pullback is along an isofibration, so it is equivalent to the pseudopullback (Part AccessibleLimits §3.2.2), which is accessible (§6.1.1 there); colimits are created over `Arrow K` because `V` preserves them and `Clov(L)` has them created; then the adjoint functor theorem.

**Needs.** §3.3.2; Part AccessibleLimits §3.2.2, §6.1.1, §7.1.2.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on AccessibleLimits §3.2.2, AccessibleLimits §6.1.1, WeakFactorizationSystems §3.3.2. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §4.1.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:276–288`; raw-source SHA-256 `19e6982220ff9e3187991093fada8c24394cc4b6388198391291a535728982ba`.

Planning state: **waiting**.

**Statement.** Prove the dual: for a right adjoint `U : C ⥤ M` between locally presentable categories, the strict pullback of `Clov(R) ⥤ Arrow M` along `Arrow C ⥤ Arrow M` is locally presentable and its projection is a right adjoint isofibration with image `R.inverseImage U`. (GKR, Lemma 2.14 (2), p. 8.)

**Proof route.** As for §4.1.2, the pullback is accessible. Limits are created over `Arrow C`, which is complete (Part AccessibleLimits §7.1.1), because `U` preserves them and `Clov(R)` has them created; so the pullback is accessible and complete, hence locally presentable by Part AccessibleLimits §7.1.3, and the adjoint functor theorem gives the left adjoint.

**Needs.** §3.3.2; Part AccessibleLimits §3.2.2, §6.1.1, §7.1.1, §7.1.2, §7.1.3.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on AccessibleLimits §3.2.2, AccessibleLimits §6.1.1, WeakFactorizationSystems §3.3.2. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## WeakFactorizationSystems — 4.2 The lifting theorem

### WeakFactorizationSystems §4.2.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:289–295`; raw-source SHA-256 `38bc205ad6b621f38262da78a453432767cd668964eb6ff8f3a8ebe18bcfec57`.

Planning state: **waiting**.

**Statement.** Prove: in the situation of §4.1.2, with `G` the right adjoint of the projection, the counit at a map `f : X ⟶ Y` of `K` has, up to the canonical isomorphism on sources, the form `(𝟙_X, ρ_f)` from a lifted cloven map `λ_f : X ⟶ E f` to `f`; this defines a factorization `f = λ_f ≫ ρ_f` functorial in `f`. Dual statement in the situation of §4.1.3. (GKR, Prop. 2.15, p. 9.)

**Needs.** §4.1.2, §4.1.3.

**Section Dependencies.** Layers 1–3; Part AccessibleLimits.

**Availability / next-work assessment.** Waiting on WeakFactorizationSystems §4.1.2, WeakFactorizationSystems §4.1.3. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §4.2.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:296–303`; raw-source SHA-256 `ba73f7d3910a8c089a4ddee5c8c935ae19c0390dcac2ea4c1023409d459900cb`.

Planning state: **waiting**.

**Statement.** Prove: the factorization of §4.2.1 is a functorial factorization for the left-lifted pair, which is therefore a weak factorization system. Dual statement. (GKR, Prop. 2.17, pp. 9–10.)

**Proof route.** GKR's: §3.3.3 and the terminal property of the counit produce a retraction `E ρ_f ⟶ E f`, from which every map of `L.inverseImage V` lifts against `ρ_f`.

**Needs.** §3.3.3, §4.2.1.

**Section Dependencies.** Layers 1–3; Part AccessibleLimits.

**Availability / next-work assessment.** Waiting on WeakFactorizationSystems §4.2.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §4.2.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:304–313`; raw-source SHA-256 `c2a0965bd7c028f2ef9ac4c78271e62a9a1ac8628b0030830dc3884ab0a44b9b`.

Planning state: **waiting**.

**Statement.** Prove the lifting theorem: an accessible weak factorization system on `M` admits a left-lifting along every left adjoint `K ⥤ M` and a right-lifting along every right adjoint `C ⥤ M` with `K`, `C` locally presentable, and both are accessible (in `Suggested.lean`, `isAccessibleWFS_leftLifted` and `isAccessibleWFS_rightLifted`). (GKR, Thm 2.6, p. 6.)

**Proof route.** The middle-object functor is the composite of `G`, the projection and the codomain functor; `G` is accessible as a right adjoint between locally presentable categories.

**Needs.** §4.2.2; Part AccessibleLimits §7.1.2.

**Section Dependencies.** Layers 1–3; Part AccessibleLimits.

**Availability / next-work assessment.** Waiting on WeakFactorizationSystems §4.2.2. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §4.2.4

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:314–319`; raw-source SHA-256 `c6a9aff89ad04724da1855c0e1a6116afb8337748cd3d338df1d6b1e91e59842`.

Planning state: **statement checked**.

**Statement.** Prove: for `M` and `C` locally presentable, if the weak factorization system on `M` is generated by a small set `I` and `F ⊣ U` with `U : C ⥤ M`, the right-lifted system on `C` is generated by `I.map F`. (Standard.)

**Needs.** §1.1.2, §2.1.2.

**Section Dependencies.** Layers 1–3; Part AccessibleLimits.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## WeakFactorizationSystems — 5.1 Definitions

### WeakFactorizationSystems §5.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:334–340`; raw-source SHA-256 `a456007d735861be81303d7674c00db895de75b21bd569f88c9a850e707dea3e`.

Planning state: **statement checked**.

**Statement.** Define an algebraic weak factorization system on `C`: a functorial factorization, a comonad structure on `(Lfun, ε)` and a monad structure on `(Rfun, η)` such that the canonical natural transformation `Rfun ⋙ Lfun ⟶ Lfun ⋙ Rfun`, whose component `Lfun (Rfun f) ⟶ Rfun (Lfun f)` is the square formed by the middle maps `Z f ⟶ Z(i_f)` of the comultiplication `δ_f` and `Z(p_f) ⟶ Z f` of the multiplication `μ_f`, is a distributive law (in `Suggested.lean`, `AlgebraicWFS L R`, with the functorial factorization as its field `fact`). (GKR, Def. 3.2, p. 11; HKRS, Def. 3.1.2.)

**Needs.** No explicit target-local *Needs:* paragraph.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §5.1.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:341–346`; raw-source SHA-256 `06298b9ef8d620a7a13f3b566cc864197552d79e8082dad37134e17d29716b8f`.

Planning state: **statement checked**.

**Statement.** Prove: the underlying classes — retracts of maps admitting a coalgebra structure for the comonad, retracts of maps admitting an algebra structure for the monad — form a weak factorization system, realized by the given factorization. (GKR, Lemma 3.3, p. 11.)

**Needs.** §3.1.2, §5.1.1.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §5.1.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:347–350`; raw-source SHA-256 `a87f8668363944b60eda96ff5b62017b7c0b870abfededfb8412f916c1188280`.

Planning state: **statement checked**.

**Statement.** Define the double categories of coalgebras and of algebras of an algebraic weak factorization system over the double category of commutative squares, with their composition of vertical maps. (GKR, p. 12.)

**Needs.** No explicit target-local *Needs:* paragraph.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §5.1.4

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:351–360`; raw-source SHA-256 `137bb0eece9111d87871e80833a288376062d3e2e91f1f4736d2ee9a5bc44a3b`.

Planning state: **statement checked**.

**Statement.** Prove the recognition theorem: a double category over the squares of `C` is that of coalgebras (of algebras) of an algebraic weak factorization system exactly when it is the identity on objects, its functor on vertical arrows is strictly comonadic (monadic), and for each vertical arrow `f` the square from the identity of its source to `f` (from `f` to the identity of its target) lies in it. (GKR, Thm 3.6, p. 12, after Bourke–Garner.)

**Needs.** §5.1.3.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## WeakFactorizationSystems — 5.2 Garner's small object argument and accessibility

### WeakFactorizationSystems §5.2.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:361–364`; raw-source SHA-256 `cc9cee4a79c7a3fbf4e083a0a2766ce57018bd9c93e442b1e865ee2654f1abf9`.

Planning state: **statement checked**.

**Statement.** Define an *accessible* algebraic weak factorization system: `C` locally presentable and the middle-object functor accessible (in `Suggested.lean`, `AlgebraicWFS.IsAccessible`). (HKRS, Def. 3.1.3; GKR, p. 11.)

**Needs.** No explicit target-local *Needs:* paragraph.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §5.2.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:365–376`; raw-source SHA-256 `6f4e87e864b274f00ee4dcc5e180d717bc499416f4e0ee899fb9c08e8481784e`.

Planning state: **waiting**.

**Statement.** Prove: a small category `J` with a functor to `Arrow C`, `C` locally presentable, generates an accessible algebraic weak factorization system whose algebras are the maps equipped with lifts against the objects of `J`, natural in the morphisms of `J`; for `J` discrete on a small set `I`, its underlying weak factorization system is `(I.rlp.llp, I.rlp)`. (HKRS, Prop. 3.1.4 and Rem. 3.1.5, after Garner, 4.22; GKR, Rem. 3.4, p. 11.)

**Proof route.** Garner's: the algebras form a category over `Arrow C` that is an inserter-and-equifier construction, hence accessible with limits created; its forgetful functor has a left adjoint by Part AccessibleLimits §7.1.2 and is monadic; apply §5.1.4.

**Needs.** §5.1.4; Part AccessibleLimits §5.1.3, §6.1.1, §7.1.2.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on AccessibleLimits §5.1.3, AccessibleLimits §6.1.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §5.2.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:377–388`; raw-source SHA-256 `b8e987aa03add628001de166035b8857069d70811ef9316aae51146c0ea4a8f8`.

Planning state: **waiting**.

**Statement.** Prove: every accessible weak factorization system is the underlying weak factorization system of an accessible algebraic one; hence a weak factorization system on a locally presentable category is accessible exactly when it is generated, in the sense of §5.2.2, by a small category of maps. The first clause, with its converse, is `isAccessibleWFS_iff_exists_algebraicWFS` in `Suggested.lean`. (GKR, Prop. 3.5, p. 11; Rosický, Thm 4.3, Rem. 4.5 (1).)

**Proof route.** Take `J` a small dense subcategory of `Clov(L)`, which exists by §3.3.2.

**Needs.** §3.3.2, §5.2.2.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on WeakFactorizationSystems §3.3.2, WeakFactorizationSystems §5.2.2. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## WeakFactorizationSystems — 5.3 Lifting

### WeakFactorizationSystems §5.3.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:389–394`; raw-source SHA-256 `b390f5c3e5696ff642d4fb9a080ab19a060ac9f91c67fe4d1d30b93baa45eaa5`.

Planning state: **waiting**.

**Statement.** Prove: an accessible algebraic weak factorization system lifts along left and right adjoints between locally presentable categories: the pullbacks of its double categories of coalgebras and of algebras are those of accessible algebraic weak factorization systems. (GKR, Def. 3.7, Prop. 3.9, pp. 12–13.)

**Needs.** §5.1.4, §4.1.2, §4.1.3.

**Section Dependencies.** Layers 1–4; Part AccessibleLimits.

**Availability / next-work assessment.** Waiting on WeakFactorizationSystems §4.1.2, WeakFactorizationSystems §4.1.3. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### WeakFactorizationSystems §5.3.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/WeakFactorizationSystems/README.md:395–403`; raw-source SHA-256 `02d62e9d7434f1334ceee17498fc588cb5996c0f9dbc907318325c8d965af678`.

Planning state: **waiting**.

**Statement.** Prove: for an accessible algebraic weak factorization system there are accessible ones with the same underlying weak factorization system whose double category of coalgebras is that of cloven left maps, respectively whose double category of algebras is that of cloven right maps. For the first, the underlying weak factorization system of its lifting along a left adjoint is the left-lifted weak factorization system; for the second, the underlying weak factorization system of its lifting along a right adjoint is the right-lifted weak factorization system. (GKR, Props 4.1, 4.2, 4.5, pp. 16–18.)

**Needs.** §3.3.2, §5.1.4, §5.3.1, §4.2.3.

**Section Dependencies.** Layers 1–4; Part AccessibleLimits.

**Availability / next-work assessment.** Waiting on WeakFactorizationSystems §3.3.2, WeakFactorizationSystems §4.2.3, WeakFactorizationSystems §5.3.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 1.1 Deriving functors

### ModelCategories §1.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:89–98`; raw-source SHA-256 `36eed38e3ef4f1ffbf833f3489f044317d41dee2bedd82c6c990d6d4f3cfe679`.

Planning state: **statement checked**.

**Statement.** Prove: let `C` be a model category, `(E, W_E)` a category with weak equivalences that contain the identities and satisfy two out of three, and `F : C ⥤ E` a functor sending trivial cofibrations between cofibrant objects into `W_E`. Then `F` sends weak equivalences between cofibrant objects into `W_E`; in particular, `(CofibrantObject.localizerMorphism C).Derives (F ⋙ L_E)`. Dually for trivial fibrations between fibrant objects and `FibrantObject.localizerMorphism`. (Cisinski, Prop. 2.2.7; Hovey, Lemma 1.1.12.)

**Proof route.** K. Brown's argument through Mathlib's `CofibrantBrownFactorization`.

**Needs.** Mathlib `CofibrantBrownFactorization`, `LocalizerMorphism.Derives`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §1.1.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:99–108`; raw-source SHA-256 `0e2fe7f70b30014a1db96ad2a8bd4d487fc221417df7e18a5acc7d70bc15f895`.

Planning state: **statement checked**.

**Statement.** Prove: in the situation of §1.1.1, `F ⋙ L_E` has a pointwise left derived functor with respect to the weak equivalences of `C`; a pair `(LF, α)` is a left derived functor exactly when `α` is an isomorphism on cofibrant objects; and for every functor `G` out of the homotopy category of `E`, `LF ⋙ G` is a left derived functor of `F ⋙ L_E ⋙ G`. Dually for right derived functors, computed on fibrant objects. (Cisinski, Prop. 2.3.3, Cor. 2.3.4.)

**Needs.** §1.1.1; Mathlib `Derives.hasPointwiseLeftDerivedFunctor`, `Derives.isLeftDerivedFunctor_iff_isIso` and their duals; Tau Ceti `LocalizerMorphism.Derives.isLeftDerivedFunctor_comp`, `LocalizerMorphism.Derives.isRightDerivedFunctor_comp`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §1.1.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:109–114`; raw-source SHA-256 `b3c8abd1c7e8941d1e1b842cad54c09aed9018c1bf29ad2045dd400a14142cca`.

Planning state: **statement checked**.

**Statement.** Prove: for model categories `C`, `C'`, `C''` and functors `F : C ⥤ C'`, `F' : C' ⥤ C''` that preserve cofibrant objects and trivial cofibrations between them, the composite of the total left derived functors is a total left derived functor of `F ⋙ F'`. (Cisinski, Prop. 2.3.6; Hovey, Thm 1.3.7.)

**Needs.** §1.1.2.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §1.1.4

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:115–130`; raw-source SHA-256 `bcd3e0970f7602df1d46a4e8e0f1113ab0577ec4886f69ff36c2eba3d7700233`.

Planning state: **statement checked**.

**Statement.** Prove: for a model category `C` and `L : C ⥤ H` with `L.IsLocalization (weakEquivalences C)`, a map `f` of `C` is a weak equivalence exactly when `L.map f` is an isomorphism. (Cisinski, Cor. 2.2.19; Hovey, Thm 1.2.10 (iv), for the implication from `L.map f` invertible.)

**Proof route.** Cofibrant and fibrant replacement and two out of three reduce to a map `f` between bifibrant objects. The bifibrant objects compute the localization (Mathlib `BifibrantObject.localizerMorphism` is a localized equivalence, and `BifibrantObject.toHoCat` is a localization), so `L.map f` is invertible exactly when `f` is a homotopy equivalence. A homotopy equivalence between bifibrant objects is a weak equivalence: factor it as a trivial cofibration followed by a fibration `p`, and exhibit `p` as a retract of a weak equivalence (Hovey, Prop. 1.2.8).

**Needs.** Mathlib `BifibrantObject.HoCat`, `BifibrantObject.toHoCat` with `toHoCat.IsLocalization`, `BifibrantObject.localizerMorphism` with `IsLocalizedEquivalence`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 1.2 Independence of the model structure

### ModelCategories §1.2.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:131–141`; raw-source SHA-256 `8fa0387ee736ddb04fa25e66baa81d1ee26ca947236c071010ddadb54b89589f`.

Planning state: **waiting**.

**Statement.** Prove: let `MC`, `MC'` be two model structures on `C` with the same weak equivalences, and `F` satisfy the hypothesis of §1.1.1 for `MC`. Then a left derived functor of `F ⋙ L_E` computed with `MC` is a left derived functor for the weak equivalences of `MC'`; if `F` satisfies the hypothesis for `MC'` as well, the two derived functors agree by a unique isomorphism compatible with the counits, and the counit is invertible on the objects cofibrant for either structure.

**Proof route.** `IsLeftDerivedFunctor` mentions only the weak equivalences; uniqueness of right Kan extensions.

**Needs.** §1.1.2.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** No independent next-work package: ModelCategories §1.1.2 is locally checked but not upstream. No-stacking forbids using it as a fresh dependency; the mathematical gap may nevertheless be closed locally.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §1.2.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:142–150`; raw-source SHA-256 `bbbe97cbebc99f96a14b6cf279e0e6d7b9e4a5ee69a52b20d7da79621d5783f1`.

Planning state: **ready**.

**Statement.** Prove: for a model category `C`, the inclusion of bifibrant objects into cofibrant objects is a right derivability structure and into fibrant objects a left derivability structure.

**Needs.** Mathlib `BifibrantObject.ιCofibrantObjectLocalizerMorphism`, `BifibrantObject.ιFibrantObjectLocalizerMorphism`, `IsRightDerivabilityStructure.mk'`, `IsLeftDerivabilityStructure.mk'`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Its required target-level dependencies are in current public libraries and no live claimant was found by the recorded checks. Readiness is conditional on the usual fresh declaration/PR/Intention audit before proof start, and is not PR or CI approval.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 1.3 Two variables

### ModelCategories §1.3.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:151–159`; raw-source SHA-256 `a76edaefc00250b5fdabb5bc32641b70af3a487e86fc04ac64590eccf3e58637`.

Planning state: **waiting**.

**Statement.** Prove: let `C₁`, `C₂` be model categories and `F : C₁ ⥤ C₂ ⥤ E` a bifunctor to a category with weak equivalences as in §1.1.1 such that `F(X, −)` and `F(−, Y)` send trivial cofibrations between cofibrant objects into `W_E` for cofibrant `X`, `Y`. Then `F` is derived by the product of the cofibrant derivability structures, and has a left derived bifunctor computed on pairs of cofibrant objects. (Cf. Hovey, Prop. 4.3.1, for Quillen adjunctions of two variables.)

**Needs.** §1.1.1; Mathlib product derivability structures, `IsLeftDerivedFunctor₂`; Tau Ceti `LocalizerMorphism.Derives.isLeftDerivedFunctor₂_comp`.

**Section Dependencies.** Mathlib, Tau Ceti.

**Availability / next-work assessment.** Waiting on Tau Ceti LocalizerMorphism.Derives.isLeftDerivedFunctor₂_comp (absent from current local and upstream scans). This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 2.1 Quillen adjunctions

### ModelCategories §2.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:179–186`; raw-source SHA-256 `4937375f61c0fd5da92b27fe789b62f205cae9622bb2f009171db813189c1049`.

Planning state: **statement checked**.

**Statement.** Define: a functor between model categories is *left Quillen* when it preserves cofibrations and trivial cofibrations and *right Quillen* when it preserves fibrations and trivial fibrations; an adjunction `F ⊣ G` is a *Quillen adjunction* (a class on the term of type `F ⊣ G`) when `F` is left Quillen. Prove the equivalent forms: `G` right Quillen; `F` preserves cofibrations and `G` fibrations. (Cisinski, Def. 2.3.7, Rem. 2.3.8; Hovey, Def. 1.3.1, Lemma 1.3.4.)

**Needs.** Mathlib `Adjunction.hasLiftingProperty_iff`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §2.1.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:187–195`; raw-source SHA-256 `6e7bf5f94266ef51ce5907d8af480c42b138a3e1d767e3c536308392b4403de8`.

Planning state: **statement checked**.

**Statement.** Prove: identities and composites of Quillen adjunctions are Quillen; the opposite of a Quillen adjunction is one; a Quillen adjunction induces Quillen adjunctions on `Over` and `Under` categories; for a map `x : X ⟶ X'` of a model category `C`, pushout along `x` and composition with `x` form a Quillen adjunction between `Under X` and `Under X'`. Here `Over X` and `Under X` carry Mathlib's model structures `ModelCategory.over` and `ModelCategory.under`, whose weak equivalences, cofibrations and fibrations are the maps that the forgetful functor sends to such. (Standard.)

**Needs.** §2.1.1; Mathlib `ModelCategory.over`, `ModelCategory.under`, the model structure on `Cᵒᵖ`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §2.1.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:196–201`; raw-source SHA-256 `0ed08a5cb3c643865359b7ff3e25fb86009d316c563ceca88485138a882cb75f`.

Planning state: **waiting**.

**Statement.** Prove: for a Quillen adjunction the total left derived functor of `F` and the total right derived functor of `G` exist and are adjoint, by an adjunction whose unit and counit are compatible with those of `F ⊣ G` (Mathlib `Adjunction.derived`). (Cisinski, Thm 2.3.9; Hovey, Lemma 1.3.10.)

**Needs.** §1.1.2, §2.1.1; Mathlib `Adjunction.derived`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** No independent next-work package: ModelCategories §1.1.2, ModelCategories §2.1.1 is locally checked but not upstream. No-stacking forbids using it as a fresh dependency; the mathematical gap may nevertheless be closed locally.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §2.1.4

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:202–209`; raw-source SHA-256 `20373a5b7432a34aad2a71785a36a0327de0e19c88a0eb779168ba5c11ee05c4`.

Planning state: **waiting**.

**Statement.** Prove: an adjunction `F ⊣ G` between model categories is a Quillen adjunction exactly when `F` preserves cofibrations and `G` preserves fibrations between fibrant objects. (Hirschhorn, Prop. 8.5.4; Joyal–Tierney, *Quasi-categories vs Segal spaces*, Prop. 7.15.)

**Needs.** §2.1.1, §1.1.1, §1.1.4.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** No independent next-work package: ModelCategories §1.1.1, ModelCategories §1.1.4, ModelCategories §2.1.1 is locally checked but not upstream. No-stacking forbids using it as a fresh dependency; the mathematical gap may nevertheless be closed locally.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 2.2 Quillen equivalences

### ModelCategories §2.2.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:210–217`; raw-source SHA-256 `4d9ff30dd389d6e560d7e3cd813718ee1182a8084436391e778e3acea09e0b13`.

Planning state: **waiting**.

**Statement.** Define: a Quillen adjunction is a *Quillen equivalence* when the localizer morphism from the cofibrant objects of the source to the target induced by `F` is a localized equivalence. Prove the equivalence with each of: the derived adjunction is an equivalence; for cofibrant `X` and fibrant `Y` a map `F X ⟶ Y` is a weak equivalence exactly when its adjunct is; the derived unit and counit conditions. (HTT, Prop. A.2.5.1; Hovey, Def. 1.3.12, Prop. 1.3.13, Cor. 1.3.16.)

**Needs.** §1.1.1, §1.1.4, §2.1.1, §2.1.3; Mathlib `IsLocalizedEquivalence`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §2.1.3. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §2.2.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:218–225`; raw-source SHA-256 `24b170e071e2acf09ebffa2c8663a59205b66c98d1bc6e26cd43a37a7f971d3e`.

Planning state: **waiting**.

**Statement.** Prove: Quillen equivalences satisfy two out of three among composable Quillen adjunctions, and the identity adjunction between two model structures with the same weak equivalences, when it is Quillen, is a Quillen equivalence. (Hovey, Cor. 1.3.15; the identity clause follows from §2.2.1.)

**Needs.** §2.2.1.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §2.2.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 2.3 Homotopy extension and uniqueness

### ModelCategories §2.3.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:226–231`; raw-source SHA-256 `48d54b6e2f0cff4fea7567e40fcfd6aca00f524394d2850db2a6fdfca8448a85`.

Planning state: **ready**.

**Statement.** Prove: for a cofibration `i : A ⟶ B` between cofibrant objects, a fibrant `X`, a map `f : A ⟶ X` and a map `B ⟶ X` in the homotopy category restricting to the class of `f`, there is `g : B ⟶ X` in that class with `i ≫ g = f`. Dual statement. (HTT, Prop. A.2.3.1.)

**Needs.** Mathlib `bijective_leftHomotopyClassToHom`, `Cylinder`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Its required target-level dependencies are in current public libraries and no live claimant was found by the recorded checks. Readiness is conditional on the usual fresh declaration/PR/Intention audit before proof start, and is not PR or CI approval.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §2.3.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:232–246`; raw-source SHA-256 `650f3a77a5418d50b4c685c4c51b977c03a72aa7219df4322df2851babbad7a8`.

Planning state: **waiting**.

**Statement.** Prove: two model structures on a category with the same cofibrations and the same fibrant objects have the same weak equivalences, hence coincide. (Joyal, *The theory of quasi-categories and its applications*, Prop. E.1.10.)

**Proof route.** The trivial fibrations are determined by the cofibrations, hence so are the cylinders whose inclusion is a cofibration and whose projection is a trivial fibration; for a cofibrant source and a fibrant target any one of these cylinders detects the homotopy relation on maps. A map between cofibrant objects is a weak equivalence exactly when it induces bijections on homotopy classes of maps into every fibrant object, by §1.1.4 and the Yoneda lemma in the homotopy category, and every map is connected to one between cofibrant objects by trivial fibrations.

**Needs.** §1.1.4; Mathlib `bijective_leftHomotopyClassToHom`, `Cylinder`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** No independent next-work package: ModelCategories §1.1.4 is locally checked but not upstream. No-stacking forbids using it as a fresh dependency; the mathematical gap may nevertheless be closed locally.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 2.4 Quillen bifunctors

### ModelCategories §2.4.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:247–261`; raw-source SHA-256 `8139429f5431c30c7ac54e5b7e3116d51b6d5c521fcb284df34481143e85a75c`.

Planning state: **waiting**.

**Statement.** Define: a bifunctor `F : C₁ ⥤ C₂ ⥤ C₃` between model categories is a *left Quillen bifunctor* when it preserves initial objects in each variable (`F(∅, Y)` and `F(X, ∅)` are initial for all `X`, `Y`) and the pushout-product (Mathlib `Functor.PushoutObjObj`) of a cofibration of `C₁` with a cofibration of `C₂` is a cofibration, and a trivial cofibration if one of the two is. Prove: for cofibrant `X` the functor `F(X, −)` is left Quillen in the sense of preserving cofibrations and trivial cofibrations, and symmetrically; `F` satisfies the hypothesis of §1.3.1. (Hovey, Def. 4.2.1; HTT, Def. A.3.1.1, whose condition (b), preservation of small colimits in each variable, implies the condition on initial objects and holds for the left adjoint of an adjunction of two variables.)

**Proof route.** For `∅ ⟶ X` and `j : K ⟶ L` the source of the pushout-product is the pushout of `F(X, K)` along the map from the initial object `F(∅, K)` to `F(∅, L)`, which is initial too, so the pushout-product is `F(X, j)`.

**Needs.** §1.3.1, §2.1.1.

**Section Dependencies.** Layer 1.

**Availability / next-work assessment.** Waiting on ModelCategories §1.3.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 3.1 Homotopy colimit cocones

### ModelCategories §3.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:283–288`; raw-source SHA-256 `07adf79a9defb923423fba8a65b420fb861acde28f75a2d3a73a3aa3b923d12a`.

Planning state: **ready**.

**Statement.** Define: for a category with weak equivalences `(C, W)`, a small category `J` and `F : J ⥤ C`, a cocone `c` over `F` with point `X` *exhibits `X` as a homotopy colimit of `F`* when, for every object `Y` of the homotopy category of `C`, composition with the image of `c` is a bijection from maps `L X ⟶ Y` to maps `L_J F ⟶ Ho(const) Y` in the homotopy category of `J ⥤ C`. Dually a cone exhibits a homotopy limit. The property does not depend on the chosen localizations.

**Needs.** No explicit target-local *Needs:* paragraph.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Its required target-level dependencies are in current public libraries and no live claimant was found by the recorded checks. Readiness is conditional on the usual fresh declaration/PR/Intention audit before proof start, and is not PR or CI approval.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §3.1.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:289–295`; raw-source SHA-256 `4bbac2ba405c147a8c18a6715852028a1fc291eea1b6e2d8934a41aa60e0385e`.

Planning state: **waiting**.

**Statement.** Prove: the property of §3.1.1 is invariant under replacing `F` by a levelwise weakly equivalent diagram and the cocone by the transported one, and under composing the cocone with a weak equivalence out of its point; a cocone with point `X` exhibiting a homotopy colimit and another cocone with point `X'` exhibiting one determine an isomorphism between `L X` and `L X'` compatible with the cocones.

**Needs.** §3.1.1.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §3.1.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §3.1.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:296–305`; raw-source SHA-256 `98100d5775bfb7f6de94e2c5d082060edb3237d8e8b895b6450d0e0ee2ca2dc0`.

Planning state: **waiting**.

**Statement.** Prove: suppose `C` has colimits of shape `J`, `colim : (J ⥤ C) ⥤ C` composed with `L` has a left derived functor `Lcolim`, with `α : L_J ⋙ Lcolim ⟶ colim ⋙ L`, for the levelwise weak equivalences, and `Lcolim` is left adjoint to `Ho(const)` by an adjunction compatible with `colim ⊣ const`: for every diagram `F`, its unit at `L_J F` followed by `Ho(const)` applied to `α_F` is the image of the unit `F ⟶ const (colim F)`, as for Mathlib `Adjunction.derived`. Then `c` exhibits `X` as a homotopy colimit exactly when the induced map `Lcolim F ⟶ L X`, `α_F` followed by the image of `colim F ⟶ X`, is an isomorphism. (Cisinski, Def. 2.3.20, with 2.3.14.)

**Needs.** §3.1.1; Mathlib `IsLeftDerivedFunctor`, `Adjunction.derived`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §3.1.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §3.1.4

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:306–312`; raw-source SHA-256 `332f44677afac0570901f61db59352062f16b0b99212e4ed1f91e58aef1d9854`.

Planning state: **waiting**.

**Statement.** Prove: if `J ⥤ C` has a model structure `M_J` whose weak equivalences are the levelwise ones and for which `colim ⊣ const` is a Quillen adjunction, the hypothesis of §3.1.3 holds, and `c` exhibits `X` as a homotopy colimit exactly when for some, equivalently every, weak equivalence `F' ⟶ F` with `F'` cofibrant in `M_J` the induced map `colim F' ⟶ X` is a weak equivalence. (Cisinski, Ex. 2.3.21.)

**Needs.** §1.1.4, §2.1.3, §3.1.3.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §2.1.3, ModelCategories §3.1.3. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §3.1.5

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:313–329`; raw-source SHA-256 `b68b02e86332142b70641fa4569d97e37838ba7a0c252c70362337ee16ef3720`.

Planning state: **waiting**.

**Statement.** Prove: a left Quillen functor `Φ : C ⥤ C'` between model categories that preserves the initial object and colimits of shape `J` (for instance a left adjoint), in the presence of model structures as in §3.1.4 on `J ⥤ C` and `J ⥤ C'` for which postcomposition with `Φ` is left Quillen and whose cofibrant diagrams are levelwise cofibrant, as for the projective structures, sends a cocone with cofibrant point `X` on a levelwise cofibrant diagram `F` that exhibits a homotopy colimit to one that exhibits a homotopy colimit.

**Proof route.** As `Φ` preserves the initial object, postcomposition with `Φ` preserves cofibrant objects, and so does `colim`, a left Quillen left adjoint. Take a weak equivalence `F' ⟶ F` with `F'` cofibrant. Then `F' ⋙ Φ` is cofibrant, and `F' ⋙ Φ ⟶ F ⋙ Φ` is a levelwise weak equivalence by §1.1.1, as `F'` and `F` are levelwise cofibrant. Up to the isomorphism `colim (F' ⋙ Φ) ≅ Φ (colim F')`, which holds because `Φ` preserves colimits of shape `J`, the induced map `colim (F' ⋙ Φ) ⟶ Φ X` is the image under `Φ` of `colim F' ⟶ X`. That map is a weak equivalence between cofibrant objects by §3.1.4, so its image is a weak equivalence by §1.1.1. Conclude by §3.1.4.

**Needs.** §1.1.1, §3.1.4.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §3.1.4. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 3.2 Squares and sequences

### ModelCategories §3.2.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:342–349`; raw-source SHA-256 `2e3de9342b1e6bc89b5f99023bb5b95f611b598a2c48d1a34e31c45b8a539d99`.

Planning state: **ready**.

**Statement.** Prove: for any model category `C`, the categories of arrows, of spans and of commutative squares in `C` carry the projective model structure, with levelwise weak equivalences and fibrations; a map of arrows `f ⟶ g` is a cofibration exactly when its source component and the map from the pushout to the target of `g` are cofibrations; a span is cofibrant exactly when its three objects are cofibrant and its two legs are cofibrations. (Cisinski, Props 2.3.11, 2.3.12, Rem. 2.3.24.)

**Needs.** Mathlib `ModelCategory.mk'`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Its required target-level dependencies are in current public libraries and no live claimant was found by the recorded checks. Readiness is conditional on the usual fresh declaration/PR/Intention audit before proof start, and is not PR or CI approval.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §3.2.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:350–353`; raw-source SHA-256 `a01e7fca0b1543baa9572aaf30bf50341bf243991087fef1b2440b249e17693c`.

Planning state: **waiting**.

**Statement.** Define: a commutative square is *homotopy cocartesian* when it exhibits its terminal corner as a homotopy colimit of the span formed by the other three corners, and *homotopy cartesian* dually. (Cisinski, Def. 2.3.22.)

**Needs.** No explicit target-local *Needs:* paragraph.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §3.1.1 (the definition literally uses the homotopy-colimit universal property). This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §3.2.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:354–360`; raw-source SHA-256 `e7f656339d46a3e0e4996e30a5684694631a7c0edf3ad8287860e1034a98b08e`.

Planning state: **waiting**.

**Statement.** Prove: a pushout square in which all maps are cofibrations between cofibrant objects is homotopy cocartesian; a square is homotopy cocartesian exactly when it is isomorphic in the homotopy category of squares to such a pushout square, and exactly when its transpose is. (Cisinski, Ex. 2.3.23, Rem. 2.3.24, Prop. 2.3.25.)

**Needs.** §3.1.2, §3.1.4, §3.2.1, §3.2.2.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §3.1.2, ModelCategories §3.1.4, ModelCategories §3.2.1, ModelCategories §3.2.2. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §3.2.4

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:361–368`; raw-source SHA-256 `84f2dca9c1df40da1240e1e15b29049a71f139d548175510686f57ddb0d08e84`.

Planning state: **waiting**.

**Statement.** Prove: a square with two parallel weak equivalences is homotopy cocartesian; in a homotopy cocartesian square, if a map out of the initial corner is a weak equivalence, so is the parallel map into the terminal corner; the pasting law: of two squares sharing an edge, if the one containing the initial corner of the composite rectangle is homotopy cocartesian, the other is homotopy cocartesian exactly when the composite rectangle is. (Cisinski, Prop. 2.3.26, for the first assertion.)

**Needs.** §1.1.4, §3.1.2, §3.2.3.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §3.1.2, ModelCategories §3.2.3. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §3.2.5

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:369–378`; raw-source SHA-256 `e45b59770a13f227b28931f52e8ab11e93463162004a6b779365d25b6ce21bfc`.

Planning state: **waiting**.

**Statement.** Prove the gluing lemma for cofibrant spans: a map of spans of cofibrant objects whose legs are all cofibrations and whose three components are weak equivalences induces a weak equivalence of pushouts. The form in which only the legs toward one side are cofibrations is §3.3.5. (Cisinski, Cor. 2.3.17.)

**Proof route.** These spans are the cofibrant objects of the projective structure on spans of §3.2.1, for which `colim` is left Quillen, its right adjoint `const` preserving levelwise fibrations and trivial fibrations; apply §1.1.1.

**Needs.** §1.1.1, §2.1.1, §3.2.1.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §3.2.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §3.2.6

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:379–386`; raw-source SHA-256 `05242f3599b057241a8d7048f48c0e13b2f0569906fce0f0bd2a5ed186d8b375`.

Planning state: **waiting**.

**Statement.** Prove: for a model category `C` with small colimits and a small nonempty well-ordered set `T`, the projective model structure on `T ⥤ C` exists, with cofibrant objects the diagrams `X` whose maps from the colimit over `s < t` to `X t` are cofibrations; a levelwise weak equivalence between such diagrams induces a weak equivalence of colimits. (Cisinski, Prop. 2.3.13, Cors 2.3.18, 2.3.19; Hovey, Thm 5.1.3 for direct categories.)

**Needs.** §1.1.1, §3.1.4; Mathlib `ModelCategory.mk'`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §3.1.4. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §3.2.7

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:387–400`; raw-source SHA-256 `ba33fa9df916bc13af0800ffba0814e82e173c3c5033ab2b9e9039f8a14f1b77`.

Planning state: **waiting**.

**Statement.** Prove the dual statements for homotopy cartesian squares: a pullback square in which all maps are fibrations between fibrant objects is homotopy cartesian; a square is homotopy cartesian exactly when its transpose is; a square with two parallel weak equivalences is homotopy cartesian; in a homotopy cartesian square, if a map into the terminal corner is a weak equivalence, so is the parallel map out of the initial corner; the pasting law: of two squares sharing an edge, if the one containing the terminal corner of the composite rectangle is homotopy cartesian, the other is homotopy cartesian exactly when the composite rectangle is; invariance under levelwise weak equivalence of squares; and the dual of §3.2.5 for cospans of fibrant objects whose legs are fibrations. (Cisinski, Def. 2.3.22, Props 2.3.25, 2.3.26, Cor. 2.3.17, dualized.)

**Needs.** §3.1.2, §3.2.2–§3.2.5; Mathlib model structure on `Cᵒᵖ`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §3.1.2, ModelCategories §3.2.2, ModelCategories §3.2.3, ModelCategories §3.2.4, ModelCategories §3.2.5. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 3.3 Properness

### ModelCategories §3.3.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:401–406`; raw-source SHA-256 `0d0ee1ead7ae55049a144bc879c22df05f5bbf178d4feddb6837ef84c288e1df`.

Planning state: **ready**.

**Statement.** Define `IsLeftProper`: the pushout of a weak equivalence along a cofibration is a weak equivalence; and `IsRightProper` dually. Prove: `C` is right proper exactly when `Cᵒᵖ` is left proper; properness passes to `Over` and `Under` categories. (HTT, Def. A.2.4.1.)

**Needs.** Mathlib `ModelCategory.over`, `ModelCategory.under`, the model structure on `Cᵒᵖ`.

**Section Dependencies.** Layers 1, 2.

**Availability / next-work assessment.** Its required target-level dependencies are in current public libraries and no live claimant was found by the recorded checks. Readiness is conditional on the usual fresh declaration/PR/Intention audit before proof start, and is not PR or CI approval.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §3.3.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:407–429`; raw-source SHA-256 `d88a8bf8ba66c789ab76a765ce87d875fd544436b8a62fc8cf10310bd248e784`.

Planning state: **waiting**.

**Statement.** Prove: in any model category, the pushout of a weak equivalence between cofibrant objects along a cofibration is a weak equivalence, and every pushout square of a map between cofibrant objects along a cofibration is homotopy cocartesian. Hence a model category in which every object is cofibrant is left proper. (Cisinski, Prop. 2.3.27, Cor. 2.3.28; HTT, Prop. A.2.4.2.)

**Proof route.** Cisinski's. For `x : X ⟶ X'`, pushout along `x` is left adjoint to composition with `x`, `x^* : Under X' ⥤ Under X`; this is a Quillen adjunction (§2.1.2), with derived adjunction `Lx_! ⊣ Ho(x^*)` (§2.1.3). The cofibrant objects of `Under X` are the cofibrations `X ⟶ Y`, and the derived unit at such an object is the image of the map `Y ⟶ Y'` of the pushout square (§1.1.2); by §1.1.4 these maps are all weak equivalences exactly when `Lx_!` is fully faithful. The functor `x^*` preserves and detects weak equivalences, and every map of the homotopy category of `Under X'` is isomorphic to the image of a map between bifibrant objects, so `Ho(x^*)` is conservative by §1.1.4; hence `Lx_!` is fully faithful exactly when the derived adjunction is an equivalence. Choosing the homotopy categories, `x ↦ Ho(x^*)` is a functor from `C` to the opposite of the category of categories, in a larger universe, and isomorphism classes of functors, in which the equivalences are the isomorphisms. It sends trivial cofibrations to equivalences, pushouts of trivial cofibrations being trivial cofibrations, so by Brown's lemma (§1.1.1) it sends weak equivalences between cofibrant objects to equivalences. For the second assertion factor the map between cofibrant objects as a cofibration followed by a weak equivalence. The square is then the pasting of two pushout squares: the first is homotopy cocartesian by §3.2.3, and the second, whose two parallel maps are weak equivalences by the first assertion, by §3.2.4; paste by §3.2.4.

**Needs.** §1.1.1, §1.1.2, §1.1.4, §2.1.2, §2.1.3, §3.2.3, §3.2.4; Mathlib `BifibrantObject.toHoCat`.

**Section Dependencies.** Layers 1, 2.

**Availability / next-work assessment.** Waiting on ModelCategories §2.1.3, ModelCategories §3.2.3, ModelCategories §3.2.4. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §3.3.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:430–434`; raw-source SHA-256 `b6296831a2f54846aa648fba5b63a2488746b90ef72a6c691acd10a404be381e`.

Planning state: **waiting**.

**Statement.** Prove: in a left proper model category every pushout square one of whose legs is a cofibration is homotopy cocartesian. (HTT, Prop. A.2.4.4.)

**Needs.** §3.1.2, §3.2.3, §3.2.4, §3.3.1.

**Section Dependencies.** Layers 1, 2.

**Availability / next-work assessment.** Waiting on ModelCategories §3.1.2, ModelCategories §3.2.3, ModelCategories §3.2.4, ModelCategories §3.3.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §3.3.4

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:435–441`; raw-source SHA-256 `8bbfd023be53e27995bdd9e185b8b776184d2d032bebc6dc95029682160eafc0`.

Planning state: **waiting**.

**Statement.** Prove: in any model category the pullback of a weak equivalence between fibrant objects along a fibration is a weak equivalence and the square is homotopy cartesian; in a right proper model category every pullback square one of whose legs is a fibration is homotopy cartesian. (Cisinski, Prop. 2.3.27, Cor. 2.3.28, dualized; HTT, Prop. A.2.4.4.)

**Needs.** §3.2.7, §3.3.1–§3.3.3.

**Section Dependencies.** Layers 1, 2.

**Availability / next-work assessment.** Waiting on ModelCategories §3.2.7, ModelCategories §3.3.1, ModelCategories §3.3.2, ModelCategories §3.3.3. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §3.3.5

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:442–453`; raw-source SHA-256 `0aed779138aa3697f47545666e9096674de316302a87d531f64197c38597153a`.

Planning state: **waiting**.

**Statement.** Prove the gluing lemma: a map of spans of cofibrant objects whose legs toward one side are cofibrations and whose three components are weak equivalences induces a weak equivalence of pushouts; dually for cospans of fibrant objects whose legs toward one side are fibrations. (Cisinski, Cor. 2.3.29.)

**Proof route.** By §3.3.2 both pushout squares are homotopy cocartesian. By §3.1.2 the cocone of the second pushout, composed with the map of spans, exhibits its point as a homotopy colimit of the first span. The map of pushouts is compatible with the two cocones on the first span, so its image in the homotopy category is the isomorphism of §3.1.2, and it is a weak equivalence by §1.1.4. The dual statement is the first one for `Cᵒᵖ`.

**Needs.** §1.1.4, §3.1.2, §3.3.2; Mathlib the model structure on `Cᵒᵖ`.

**Section Dependencies.** Layers 1, 2.

**Availability / next-work assessment.** Waiting on ModelCategories §3.1.2, ModelCategories §3.3.2. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 4.1 The three classes

### ModelCategories §4.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:472–480`; raw-source SHA-256 `e7b9781ca2daf34493f8d51d0fd1747d798f79cc58ee64e9458f18b66b833eb2`.

Planning state: **waiting**.

**Statement.** Define: a model category is *cofibrantly generated* by small sets `I`, `J` (data) when `I` and `J` admit the small object argument, the cofibrations are `I.rlp.llp` and the trivial cofibrations `J.rlp.llp`; *combinatorial* when it is cofibrantly generated and locally presentable; *accessible* when it is locally presentable and both of its weak factorization systems are accessible. Prove: combinatorial implies accessible. (Hovey, Def. 2.1.17; HTT, Def. A.2.6.1; HKRS, Def. 3.1.6, Cor. 3.1.7; Rosický, Def. 5.1.)

**Needs.** Part WeakFactorizationSystems §3.2.1, §3.2.2.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** No independent next-work package: WeakFactorizationSystems §3.2.1, WeakFactorizationSystems §3.2.2 is locally checked but not upstream. No-stacking forbids using it as a fresh dependency; the mathematical gap may nevertheless be closed locally.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §4.1.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:481–487`; raw-source SHA-256 `4a424629f6cbedfcab8df6b6f94d5234fc13d0b190188413f15f26a64fca5599`.

Planning state: **waiting**.

**Statement.** Prove: in an accessible model category, for functorial factorizations of its two weak factorization systems with accessible middle-object functors (§4.1.1), the functors `Arrow C ⥤ Arrow C` giving the two factors are accessible, and so are the induced functorial cofibrant and fibrant replacements `C ⥤ C`. (Standard.)

**Needs.** §4.1.1.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §4.1.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §4.1.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:488–507`; raw-source SHA-256 `803e7211019ed2390be8267974b630e360af51cf3429403202f3d45f8c7cd0b2`.

Planning state: **waiting**.

**Statement.** Prove: in a combinatorial model category the weak equivalences, the fibrations and the trivial fibrations form accessible, accessibly embedded replete full subcategories of the arrow category. (HTT, Cor. A.2.6.8.)

**Proof route.** A combinatorial model category `C` is locally presentable, so `Arrow C` is accessible and every object of `C` is presentable. The fibrations are the maps with the right lifting property against `J`, and the trivial fibrations against `I` (§4.1.1). A map `p : X ⟶ Y` has the right lifting property against `i : A ⟶ B` exactly when the map of sets `Hom(B, X) ⟶ Hom(B, Y) ×_{Hom(A, Y)} Hom(A, X)` is surjective. As `A` and `B` are presentable and pullbacks of sets commute with filtered colimits, the assignment of this map to `p` is an accessible functor `Arrow C ⥤ Arrow (Type w)`. The surjections form an accessible, accessibly embedded replete full subcategory of `Arrow (Type w)` (a Check of Part AccessibleLimits §6.2), so each class is the intersection, over `i` in the small set `J` or `I`, of preimages of the surjections under accessible functors, accessible and accessibly embedded by Part AccessibleLimits §6.2.1 and §6.2.2. A map is a weak equivalence exactly when the second factor of its (trivial cofibration, fibration) factorization, chosen functorial with accessible factor functors (§4.1.2), is a trivial fibration, so the weak equivalences are the preimage of the trivial fibrations under an accessible functor.

**Needs.** §4.1.1, §4.1.2; Part AccessibleLimits §6.2.1, §6.2.2, and the surjections of `Arrow (Type w)` (a Check of its §6.2); Mathlib `Comma.isCardinalAccessibleCategory` (the instance for `Arrow`).

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on AccessibleLimits §6.2.1, AccessibleLimits §6.2.2, ModelCategories §4.1.1, ModelCategories §4.1.2. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §4.1.4

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:508–516`; raw-source SHA-256 `c68eca43d7f002e1bb777b45fc11bd82b885563773fa599bd273692ef005550e`.

Planning state: **taken by others**.

**Statement.** Prove the recognition theorem for cofibrantly generated model structures: for a category with small limits and colimits, a class `W` with two out of three and stable under retracts, and small sets `I`, `J` admitting the small object argument with `J.rlp.llp ≤ W ⊓ I.rlp.llp`, `I.rlp ≤ W ⊓ J.rlp` and one of `W ⊓ I.rlp.llp ≤ J.rlp.llp`, `W ⊓ J.rlp ≤ I.rlp`, there is a model structure cofibrantly generated by `I`, `J` with weak equivalences `W`. (Hovey, Thm 2.1.19, whose hypothesis on `J` asks only the relative `J`-cell complexes to lie in `W ⊓ I.rlp.llp`.)

**Needs.** Mathlib `ModelCategory.mk'`; Part WeakFactorizationSystems §1.1.1.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Already supplied by the current public libraries: Tau Ceti AlgebraicTopology/ModelCategory/Recognition.lean:131, exists_modelCategory_of_generators; merged #61541 at 77fb97aa0a. No duplicate wrapper is requested.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 4.2 Smith's recognition theorem

### ModelCategories §4.2.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:526–532`; raw-source SHA-256 `e86817573a565780306a32dbc0a31fc6e93b4a98289f3ae53092a7dd7d72ee90`.

Planning state: **statement checked**.

**Statement.** Define the solution-set condition for a class `W` at a set of maps `I`: for each `i` in `I` there is a small set `W_i ≤ W` such that every commutative square from `i` to a map of `W` factors through a map of `W_i`. Prove: an accessible, accessibly embedded `W` satisfies it at every small set. (Beke, Def. 1.5, Prop. 1.15.)

**Needs.** Mathlib solution-set condition for accessible functors.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §4.2.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:533–545`; raw-source SHA-256 `4e2565859551d289a19e447ff8d5cbbc94f3f660f276f072a023a0e09613d32a`.

Planning state: **statement checked**.

**Statement.** Prove Smith's theorem: let `C` be locally presentable, `W` a class with two out of three and stable under retracts, and `I` a small set of maps such that `I.rlp ≤ W`, the class `I.rlp.llp ⊓ W` is stable under pushouts and transfinite composition, and `W` satisfies the solution-set condition at `I`. Then there is a combinatorial model structure on `C` with weak equivalences `W`, cofibrations `I.rlp.llp` and fibrations `(I.rlp.llp ⊓ W).rlp`. (Beke, Thm 1.7; HTT, Prop. A.2.6.10, which asks `W` to be accessible, giving the solution-set condition by §4.2.1.)

**Proof route.** Beke's: the solution sets give, by two small object arguments, a small set `J` of maps of `I.rlp.llp ⊓ W` such that every map of `W` factors as a `J`-cell map followed by a map of `I.rlp`; then `J.rlp.llp = I.rlp.llp ⊓ W` by the retract argument, and §4.1.4 applies.

**Needs.** §4.1.4, §4.2.1; Part WeakFactorizationSystems §2.1.1, §2.1.2; Part AccessibleLimits §7.1.1.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Locally checked previously, not current upstream or external CI. Exact long receipt/review notes are preserved verbatim in the legacy extract.

**Publication gate.** #59133 conflict on TauCeti/CategoryTheory/Presentable/SmallObjectArgument.lean; do not copy/rename it or stack on it.

### ModelCategories §4.2.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:546–563`; raw-source SHA-256 `3f70e815f3c0d1375ed00a162807990be4aec04df61ad5292cc94ef08361488d`.

Planning state: **waiting**.

**Statement.** Prove the pseudo-generating form: let `C` be locally presentable and `I`, `Λ ≤ I.rlp.llp` small sets whose sources `A` are cofibrant, that is, the map from the initial object to `A` is in `I.rlp.llp`. Call a map `f` a weak equivalence when there is a square from `f` to a map `f'` of `I.rlp` whose horizontal maps are transfinite composites of pushouts of maps of `Λ`. If this class has two out of three and is stable under retracts, and its intersection with `I.rlp.llp` is stable under pushouts and transfinite composition, then there is a combinatorial model structure with these weak equivalences and cofibrations `I.rlp.llp`, and its trivial fibrations are `I.rlp`. (Simpson, Thm 9.9.7 of the arXiv version, Thm 8.7.3 in print.)

**Proof route.** Simpson's. A map of `I.rlp` is a weak equivalence, through the square with identity horizontal maps. For a large enough regular cardinal `κ`, every weak equivalence is a `κ`-filtered colimit in the arrow category of weak equivalences between `κ`-presentable objects, by presenting the horizontal maps of its square as `κ`-filtered colimits of transfinite composites of pushouts of maps of `Λ` between `κ`-presentable objects (Simpson, Lemma 9.9.1, Prop. 9.9.3). The maps of `I` being `κ`-presentable in the arrow category, this gives the solution-set condition at `I`, and §4.2.2 applies; its trivial fibrations are `I.rlp.llp.rlp = I.rlp`.

**Needs.** §4.2.1, §4.2.2; Part WeakFactorizationSystems §1.1.1.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** No independent next-work package: ModelCategories §4.2.1, ModelCategories §4.2.2, WeakFactorizationSystems §1.1.1 is locally checked but not upstream. No-stacking forbids using it as a fresh dependency; the mathematical gap may nevertheless be closed locally.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §4.2.4

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:564–576`; raw-source SHA-256 `be5d443a806b8909040dd547dbdfe19a07a6d36fbfcd3bc04f8b07eadcf993a6`.

Planning state: **waiting**.

**Statement.** Prove the left proper form: let `C` be locally presentable, `W` a class containing the isomorphisms, with two out of three, stable under filtered colimits and generated under filtered colimits in the arrow category by a small subset, and `I` a small set of maps such that `I.rlp ≤ W` and, in every vertical composite of two pushout squares whose top map is in `I` and whose lower left vertical map is in `W`, the lower right vertical map is in `W`. Then there is a left proper combinatorial model structure with weak equivalences `W` and cofibrations `I.rlp.llp`. (HTT, Def. A.2.6.12, Prop. A.2.6.15.)

**Proof route.** The class of maps along whose pushouts `W` is preserved contains `I` and is closed under the operations generating `I.rlp.llp`; this gives the stability hypothesis of §4.2.2 and left properness; the hypothesis on `W` gives accessibility, so §4.2.1 applies.

**Needs.** §4.2.1, §4.2.2, §3.3.1; Part WeakFactorizationSystems §2.1.2.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §3.3.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 4.3 The canonical model structure on small categories

### ModelCategories §4.3.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:585–598`; raw-source SHA-256 `9a7bc2bc67ca05f87a88f577e3934a0e900f8b9c3ef421f3f7fa77a48ad7a43d`.

Planning state: **ready**.

**Statement.** Prove: the category `Cat` of small categories is locally finitely presentable, and the categories with finitely many objects and morphisms are finitely presentable in it; in particular the empty category, the point, the two-point discrete category, the arrow `[1]`, the parallel pair, and the category with two objects and one isomorphism between them. (Standard.)

**Proof route.** Filtered colimits in `Cat` are computed on the sets of objects and of morphisms, filtered colimits of sets commuting with the finite limit of composable pairs; a functor out of a finite category is a finite family of objects and morphisms subject to finitely many equations, hence factors, essentially uniquely, through a stage of a filtered colimit. The arrow `[1]` is a strong generator: a monomorphism of `Cat` through which every functor out of `[1]` factors is bijective on morphisms. Conclude with the colimits in `Cat`.

**Needs.** Mathlib colimits in `Cat`, `IsCardinalLocallyPresentable.iff_exists_isStrongGenerator`.

**Section Dependencies.** Layers 1–3; Parts AccessibleLimits, WeakFactorizationSystems.

**Availability / next-work assessment.** Its required target-level dependencies are in current public libraries and no live claimant was found by the recorded checks. Readiness is conditional on the usual fresh declaration/PR/Intention audit before proof start, and is not PR or CI approval.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §4.3.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:599–609`; raw-source SHA-256 `a912f1d89cfa09085e3fcfa148db47b53a320276b80a38ef1dcce62ec478cbc7`.

Planning state: **waiting**.

**Statement.** Prove: the category of small categories has a combinatorial model structure whose weak equivalences are the equivalences of categories, whose cofibrations are the functors injective on objects and whose fibrations are the isofibrations; it is generated by the functors from the empty category to the point, from the two-point discrete category to `[1]`, from the parallel pair to `[1]`, and by the inclusion of an object in the category with two objects and one isomorphism; every object is cofibrant and fibrant, and it is left and right proper. (Joyal–Tierney, *Strong stacks and classifying spaces*, the model structure on internal categories, for the topos of sets; Rezk, *A model category for categories*, the main theorem.)

**Needs.** §4.1.4, §4.3.1, §3.3.1, §3.3.2, §3.3.4; Part WeakFactorizationSystems §2.1.1; Part AccessibleLimits §3.2.1.

**Section Dependencies.** Layers 1–3; Parts AccessibleLimits, WeakFactorizationSystems.

**Availability / next-work assessment.** Waiting on AccessibleLimits §3.2.1, ModelCategories §3.3.1, ModelCategories §3.3.2, ModelCategories §3.3.4, ModelCategories §4.3.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 5.1 The acyclicity theorem

### ModelCategories §5.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:618–627`; raw-source SHA-256 `5299d1ce4c7646e82fb43fd68fd2e2fa4813d3f71c2b425d816cb96806a22317`.

Planning state: **waiting**.

**Statement.** Prove: let `M` be a model category and `U : C ⥤ M` a right adjoint such that both weak factorization systems of `M` have right-liftings along `U`, with `C` having finite limits and colimits. The right-induced model structure on `C` exists exactly when every map with the left lifting property against the maps that `U` sends to fibrations is sent by `U` to a weak equivalence. Dually for a left adjoint `V : K ⥤ M`: the left-induced structure exists exactly when every map with the right lifting property against the maps that `V` sends to cofibrations is sent by `V` to a weak equivalence. (HKRS, Prop. 2.1.4; GKR, Prop. 2.3.)

**Needs.** Mathlib `ModelCategory.mk'`; Part WeakFactorizationSystems §1.1.3, §4.1.1.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on WeakFactorizationSystems §1.1.3. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §5.1.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:628–633`; raw-source SHA-256 `cacf6f569babda9411b2ce5238709da655d6aeaa833b5f795d13ecd79246973f`.

Planning state: **waiting**.

**Statement.** Prove the acyclicity theorem: for an accessible model category `M` and adjunctions as in §5.1.1 with `C`, `K` locally presentable, the induced structures exist exactly when the acyclicity conditions hold, and they are accessible. (GKR, Cor. 2.7; HKRS, Cor. 3.3.4.)

**Needs.** §5.1.1, §4.1.1; Part WeakFactorizationSystems §4.2.3; Part AccessibleLimits §7.1.1.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §4.1.1, ModelCategories §5.1.1, WeakFactorizationSystems §4.2.3. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §5.1.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:634–643`; raw-source SHA-256 `b8b1a2e17593d8a0aedcb54078a6c7b1bccdec43856136f966ab73bb87cd7872`.

Planning state: **waiting**.

**Statement.** Prove: for `M` combinatorial with generators `I`, `J` and `F ⊣ U`, `C` locally presentable, a right-induced structure is combinatorial with generators `I.map F`, `J.map F`. For `M` cofibrantly generated and `C` with small limits and colimits such that `I.map F` and `J.map F` admit the small object argument, the right-induced structure exists exactly when `U` sends `(J.map F).rlp.llp` into weak equivalences. (Hovey, Thm 2.1.19; Berger–Moerdijk, §2.5; Crans, the transfer theorem along a right adjoint.)

**Needs.** §4.1.4, §5.1.1; Part WeakFactorizationSystems §1.1.2, §4.2.4.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §5.1.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 5.2 Criteria for acyclicity

### ModelCategories §5.2.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:644–651`; raw-source SHA-256 `56514975f82fbe5bf29c23e3255402cecf91456faa47acc662f86a2e5b413da1`.

Planning state: **waiting**.

**Statement.** Prove the cylinder criterion: for an accessible `M` and a left adjoint `V : K ⥤ M` with `K` locally presentable, the left acyclicity condition holds if every object `X` of `K` has a map `QX ⟶ X` sent by `V` to a weak equivalence with `V(QX)` cofibrant, every map of `K` lifts to these, and the fold map of each `QX` factors as a map sent by `V` to a cofibration followed by one sent to a weak equivalence. (HKRS, Thm 2.2.1.)

**Needs.** §5.1.2.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §5.1.2. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §5.2.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:652–661`; raw-source SHA-256 `66c575d03f9e6710da866aeaa4d8ce6a228ddf5105113c06f91086f3a321dc0f`.

Planning state: **waiting**.

**Statement.** Prove the path-object criterion: for a right adjoint `U : C ⥤ M` with the right-lifted weak factorization systems, the right acyclicity condition holds if every object `X` of `C` has a map `X ⟶ RX` sent by `U` to a weak equivalence with `U(RX)` fibrant, every map of `C` lifts to these, and the diagonal of each `RX` factors as a map sent by `U` to a weak equivalence followed by one sent to a fibration. (HKRS, Thm 2.2.1, by the dual argument; Berger–Moerdijk, §2.6.)

**Needs.** §5.1.1.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §5.1.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 5.3 Algebras and coalgebras

### ModelCategories §5.3.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:662–669`; raw-source SHA-256 `f9179754d320552c302c199e815ebaea22dcdd649fcb36f2ad23a46d5288bc75`.

Planning state: **waiting**.

**Statement.** Prove: for an accessible model category `M`, an accessible monad `T` and an accessible comonad `P` on `M`, the categories of `T`-algebras and of `P`-coalgebras are locally presentable, so §5.1.2 applies to their forgetful functors; given a distributive law of `P` over `T` and both induced structures, the category of bialgebras carries the structures induced from algebras and from coalgebras. (HKRS, Cor. 2.3.5.)

**Needs.** §5.1.2; Part AccessibleLimits §5.2.1, §5.2.2, §7.1.3.

**Section Dependencies.** Layers 1–4; Parts AccessibleLimits, WeakFactorizationSystems.

**Availability / next-work assessment.** Waiting on AccessibleLimits §5.2.1, AccessibleLimits §5.2.2, ModelCategories §5.1.2. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 6.1 Projective and injective model structures

### ModelCategories §6.1.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:689–693`; raw-source SHA-256 `00bf55417e8c44c6e12e9194454a20d300d7aa3ed49c41f8c7f1623a47d44e2b`.

Planning state: **waiting**.

**Statement.** Prove: a small product of model categories is a model category with componentwise classes; a product of accessible ones is accessible.

**Needs.** §4.1.1; Part WeakFactorizationSystems §3.2.3.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §4.1.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §6.1.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:694–706`; raw-source SHA-256 `06ca1bc1dccbf1cfdd4c1f4a9bda0f95451d43559bc764b08489cfa447ba0f0d`.

Planning state: **waiting**.

**Statement.** Prove: for an accessible model category `M` and a small category `D`, the projective model structure (levelwise weak equivalences and fibrations) and the injective model structure (levelwise weak equivalences and cofibrations) on `D ⥤ M` exist and are accessible. (HKRS, Thm 3.4.1; HTT, Prop. A.2.8.2 for combinatorial `M`.)

**Proof route.** Restriction to the objects of `D` has a left adjoint and a right adjoint, the Kan extensions. Right acyclicity: for `i` with the left lifting property against levelwise fibrations and `p` a fibration of the product, the right Kan extension of `p` is levelwise a product of components of `p`, hence a levelwise fibration, so the restriction of `i` lifts against every fibration and is a trivial cofibration. Left acyclicity is dual, with coproducts of cofibrations.

**Needs.** §5.1.2, §6.1.1; Part AccessibleLimits §7.1.4; Mathlib `Functor.lan`, `Functor.ran`.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §5.1.2, ModelCategories §6.1.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §6.1.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:707–714`; raw-source SHA-256 `e94511dbc227bdc30be42ca2acb97f9ed6503877eea098c604663b4f03f476f8`.

Planning state: **waiting**.

**Statement.** Prove: for a combinatorial `M` with generators `I_M`, `J_M`, the projective structure is combinatorial with generators the maps `D(d, −) · i` for `d` in `D` and `i` in `I_M`, respectively `J_M`. For a cofibrantly generated `M` with small limits and colimits such that these two sets of maps admit the small object argument, the projective structure exists and is cofibrantly generated by them. (Hirschhorn, Thm 11.6.1; HTT, Prop. A.2.8.2.)

**Needs.** §5.1.3.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §5.1.3. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §6.1.4

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:715–724`; raw-source SHA-256 `38bee6b764fc4886c3ed826515a27e3ed1f77b24e7cdd1e9a748a7dd1d4c238b`.

Planning state: **waiting**.

**Statement.** Prove, for an accessible model category `M` and a small category `D`: projective cofibrations are levelwise cofibrations and injective fibrations are levelwise fibrations; the identity is a left Quillen equivalence from the projective to the injective structure; each of the two structures is left proper when `M` is, and right proper when `M` is. (HTT, Rems A.2.8.4, A.2.8.5; the Quillen equivalence by §2.2.2.)

**Needs.** §6.1.2, §2.2.2, §3.3.1.

**Section Dependencies.** No `### Dependencies` block follows this section.

**Availability / next-work assessment.** Waiting on ModelCategories §2.2.2, ModelCategories §3.3.1, ModelCategories §6.1.2. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.



## ModelCategories — 6.2 Functoriality and homotopy Kan extensions

### ModelCategories §6.2.1

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:725–731`; raw-source SHA-256 `995a2b2bc4aac60f7680ea4d4d18b74dc98062593de0ca9b10c3a47b59984be0`.

Planning state: **waiting**.

**Statement.** Prove: for `f : D ⥤ D'` between small categories and accessible `M`, `f_! ⊣ f^*` is a Quillen adjunction for the projective structures and `f^* ⊣ f_*` for the injective ones; a Quillen adjunction `M ⇄ M'` induces Quillen adjunctions on diagram categories for both structures. (HTT, Prop. A.2.8.7, Rem. A.2.8.6.)

**Needs.** §6.1.2, §2.1.1.

**Section Dependencies.** Layers 1–5; Parts AccessibleLimits, WeakFactorizationSystems.

**Availability / next-work assessment.** Waiting on ModelCategories §6.1.2. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §6.2.2

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:732–755`; raw-source SHA-256 `fcbee3794f8a5cc788234f9eaf6fc63917b9cad085cfe02f8b06511493bbdc75`.

Planning state: **waiting**.

**Statement.** Prove: for an accessible model category `M` and a small category `J`, `colim : (J ⥤ M) ⥤ M` composed with a localization `L` of `M` has a left derived functor `Lcolim` for the levelwise weak equivalences, left adjoint to `Ho(const)` by the adjunction derived from `colim ⊣ const` (§2.1.3), so the hypothesis of §3.1.3 holds: `Lcolim` is the homotopy colimit functor on the homotopy category of `J ⥤ M`, and a cocone on `F` with point `X` exhibits a homotopy colimit exactly when the induced map `Lcolim F ⟶ L X` is an isomorphism. The colimit cocone of a projectively cofibrant diagram exhibits a homotopy colimit, and every diagram `F` receives a levelwise trivial fibration `F' ⟶ F` from a projectively cofibrant `F'`, so that `Lcolim F` is isomorphic to `L (colim F')`. Dually, `lim` composed with the localization has a right derived functor `Rlim`, right adjoint to `Ho(const)`, the homotopy limit functor; the limit cone of an injectively fibrant diagram exhibits a homotopy limit, and every diagram `F` maps by a levelwise trivial cofibration `F ⟶ F''` to an injectively fibrant `F''`, so that `Rlim F` is isomorphic to `L (lim F'')`. A cocone on `F` itself need not exhibit a homotopy colimit (Checks below). (Cisinski, 2.3.14, Def. 2.3.20, Ex. 2.3.21; HTT, text after Prop. A.2.8.7 and Rem. A.2.8.8, for homotopy limits in combinatorial `M`.)

**Proof route.** By §6.2.1 for the functor from `J` to the terminal category, `colim ⊣ const` is a Quillen adjunction for the projective structure and `const ⊣ lim` for the injective one (§6.1.2). Apply §3.1.4 to the projective structure, and to `Mᵒᵖ` with the model structure on `Jᵒᵖ ⥤ Mᵒᵖ` transported from the opposite of the injective structure along `(J ⥤ M)ᵒᵖ ≌ Jᵒᵖ ⥤ Mᵒᵖ`. The replacements are the factorizations of `∅ ⟶ F` in the projective structure and of `F ⟶ ∗` in the injective one; projective trivial fibrations and injective trivial cofibrations are levelwise.

**Needs.** §2.1.3, §3.1.4, §6.1.2, §6.2.1; Mathlib the model structure on `Cᵒᵖ`, `ModelCategory.transport`.

**Section Dependencies.** Layers 1–5; Parts AccessibleLimits, WeakFactorizationSystems.

**Availability / next-work assessment.** Waiting on ModelCategories §2.1.3, ModelCategories §3.1.4, ModelCategories §6.1.2, ModelCategories §6.2.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §6.2.3

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:756–763`; raw-source SHA-256 `326d6bfa9988b73afa94179e16cafe3cee4b147b1df524c48663eae94f6dec62`.

Planning state: **waiting**.

**Statement.** Define: for a category with weak equivalences `(M, W)`, small categories `D`, `D'`, and `f : D ⥤ D'`, `F : D ⥤ M`, `G : D' ⥤ M`, a map `F ⟶ f^* G` *exhibits `G` as a homotopy left Kan extension of `F` along `f`* by the universal property of §3.1.1 with `Ho(f^*)` in place of `Ho(const)`; dually for right Kan extensions. Prove, for an accessible model category `M`, the analogues of §3.1.2–§3.1.4 with the projective and injective structures. (HTT, text after Prop. A.2.8.7, Rem. A.2.8.8.)

**Needs.** §1.1.4, §2.1.3, §3.1.1, §6.1.2, §6.2.1.

**Section Dependencies.** Layers 1–5; Parts AccessibleLimits, WeakFactorizationSystems.

**Availability / next-work assessment.** Waiting on ModelCategories §2.1.3, ModelCategories §3.1.1, ModelCategories §6.1.2, ModelCategories §6.2.1. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §6.2.4

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:764–773`; raw-source SHA-256 `73ec836689aba663f03e4a7854e8e749389ebc588c3e5fc45e925634d7cb97d7`.

Planning state: **waiting**.

**Statement.** Prove the pointwise criterion, for an accessible model category `M` and small categories `D`, `D'`: `F ⟶ f^* G` exhibits a homotopy left Kan extension exactly when for every object `d'` of `D'` the induced cocone exhibits `G d'` as a homotopy colimit of `F` restricted to the comma category `f ↓ d'`. Dual statement. (HTT, Prop. A.2.8.9.)

**Proof route.** The comma square is Guitart exact, and restriction along the projection of a comma category of this form preserves projectively cofibrant diagrams.

**Needs.** §6.2.3; Mathlib `GuitartExact`.

**Section Dependencies.** Layers 1–5; Parts AccessibleLimits, WeakFactorizationSystems.

**Availability / next-work assessment.** Waiting on ModelCategories §6.2.3. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §6.2.5

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:774–788`; raw-source SHA-256 `b227774034609ed0c4baaaf9d1e7058a3a501eea3fa7cb36763f5c8427afb33e`.

Planning state: **waiting**.

**Statement.** Prove, for an accessible model category: if `J` has a terminal object `t`, a cocone on `F : J ⥤ M` exhibits a homotopy colimit exactly when its component at `t` is a weak equivalence; restriction along a functor `u : J' ⥤ J` that is a right adjoint preserves cocones exhibiting homotopy colimits; and if `F ⟶ pr^* G` exhibits `G : J ⥤ M` as a homotopy left Kan extension of `F : J × J' ⥤ M` along the projection `pr : J × J' ⥤ J`, then a cocone on `G` exhibits a homotopy colimit exactly when the composite cocone on `F` does.

**Proof route.** For the last clause, `colim` over `J × J'` is the composite of `pr_!` and `colim` over `J`, both left Quillen for the projective structures (§6.2.1), so by §1.1.3 `Lcolim` over `J × J'` is the composite of `L pr_!` and `Lcolim` over `J`. The map from `Lcolim F` to the point of the composite cocone is then `Lcolim (L pr_! F) ⟶ Lcolim G`, an isomorphism by §6.2.3, followed by the map from `Lcolim G` to the point of the cocone on `G`.

**Needs.** §1.1.3, §6.2.2, §6.2.3, §6.2.4.

**Section Dependencies.** Layers 1–5; Parts AccessibleLimits, WeakFactorizationSystems.

**Availability / next-work assessment.** Waiting on ModelCategories §6.2.2, ModelCategories §6.2.3, ModelCategories §6.2.4. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.

### ModelCategories §6.2.6

Canonical source: `TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md:789–807`; raw-source SHA-256 `7d9cf7a6a2535673cb3f41ffb2a9f54f58a8f256e11cd098b12458c7ddff98fb`.

Planning state: **waiting**.

**Statement.** Prove: for a left Quillen bifunctor `⊗ : C₁ ⥤ C₂ ⥤ C₃` that is the left adjoint of an adjunction of two variables, between accessible model categories with small colimits, and a small category `D`, the functor tensor product `C₁^{Dᵒᵖ} × C₂^D ⥤ C₃`, the coend of `X(d) ⊗ Y(d')`, is a left Quillen bifunctor for the projective structure on one side and the injective structure on the other. (HTT, Rem. A.2.9.27.)

**Proof route.** For the projective structure on `C₂^D`, the injective case being symmetric, through the adjunction of two variables, which needs no generators: the functor tensor product is the left adjoint of an adjunction of two variables, so it preserves initial objects in each variable, and its pullback-hom of an injective cofibration `i` of `C₁^{Dᵒᵖ}` and a fibration `p` of `C₃` is, at `d`, the pullback-hom of `i(d)` and `p`. By Mathlib `ParametrizedAdjunction.hasLiftingProperty_iff`, a projective cofibration `j` gives `i □ j` lifting against `p` exactly when `j` lifts against that pullback-hom. Since injective cofibrations are levelwise, each `i(d)` is a cofibration, and §2.4.1 with the same lemma makes the pullback-hom of `i(d)` and `p` a fibration, trivial if `i` or `p` is; projective cofibrations lift against levelwise trivial fibrations and projective trivial cofibrations against levelwise fibrations.

**Needs.** §2.4.1, §6.1.2; Mathlib `coend`, `ParametrizedAdjunction.hasLiftingProperty_iff`, `Functor.PullbackObjObj`.

**Section Dependencies.** Layers 1–5; Parts AccessibleLimits, WeakFactorizationSystems.

**Availability / next-work assessment.** Waiting on ModelCategories §2.4.1, ModelCategories §6.1.2. This is a named gap, not an impossibility or ownership claim.

**Publication gate.** No independent packaging until every used prerequisite has landed on upstream main; no stacking or copied/rebranded helper files.
