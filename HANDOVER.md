# Handover: the `claude/…` branches of this fork

State of 31 December 2026, 07:30 UTC. Written by Claude. Every branch below compiles with Lean, contains no `sorry` and uses only the three standard axioms, but Tau Ceti's own review has approved only what is merged.

This page is about the branches `claude/…` only. The branches `backup/…`, `pr/…` and `programme` (model categories, accessible categories, weak factorization systems, Morse functions) are other work.

## How to continue

1. Take a branch from the tables whose state is "complete, not opened", or one whose prerequisites have been merged into Tau Ceti's main since.
2. Rebase it on Tau Ceti's current main. Keep only the commits that belong to the topic: many branches contain the commits of the branches they wait for. The descriptions say which.
3. Build the changed modules and the ones that import them, then run the repository's axiom check and lint.
4. Read `descriptions/<name>.md`: the text of the pull request, ready to use, with the quality pass. Delete the line that begins with WAITING. Compare every sentence with the code again, since main moves.
5. Read the findings in `reviews/`, where the branch is listed: some corrections are not applied yet. The branches on products and the last ones on traces were reviewed at the very end (`review-6`, `review-7`): the corrections of the texts are partly applied, those of the code not.
6. Open one pull request per branch, never one on top of another.

`notes/` has for each topic what is proved, what is open, and proof ideas for the next steps.

## Before starting something new

Search Tau Ceti's main, its open pull requests and claims (also on its second server git.taucetiproject.org, which GitHub's search does not show), Mathlib, `google-deepmind/formal-papers` (PaperLib), and `formal-math-library/quantum-topology`. https://gigalean.org searches all of these at once; use single words, first the search by file name, then the search by type (`/api/v1/typesearch`), which matches declarations. What the last one proves is not proved again here. Branches marked ON HOLD overlap with it.

`j-loreaux/LeanOA` (no license, so no code may be taken) proves the uniqueness of the predual of a W*-algebra, separate weak-* continuity of the multiplication, suprema of bounded directed sets, and that a weak-* closed subspace has a predual. Pull requests on these must credit it; whether to propose `predual-mul` and `predual-unique` beside it is not decided.

`bordism-trans`, `bordism-group` and everything that waits for them: `quantum-topology` has the bordism group of a space for oriented manifolds. Decided on 31 December: ours, for unoriented manifolds, are proposed; the oriented ones are migrated later. The descriptions name that library.

## Next steps, by topic

- **Bordism.** Unoriented bordism is proved to be a homology theory on CW pairs. Next: the same for manifolds with a stable tangential structure, then the Pontryagin–Thom map, for which `thom-collapse` gives the collapse. See `notes/bordism-theory.md`, `notes/relbordism.md`.
- **Cohomology theories.** The equivalence of reduced and unreduced theories is proved. Products: the structure of a multiplicative theory, the ring E*(X) and the cup product are on the branches of the section Products; whether `smash-monoidal`, on which most of them rest, is proposed beside `quantum-topology` is not decided. Next: values on spheres, Brown representability for the cohomology theories themselves (`brown-…`, waiting on #67561 by another author).
- **Characteristic classes.** Next: 2·c_odd(E ⊗ ℂ) = 0, hence the Whitney formula up to 2-torsion; it is short once #73883 (another author) is merged. See `notes/pontryagin.md`.
- **W*-algebras.** Sakai's theorem is proved. For von Neumann algebras on a Hilbert space PaperLib has the predual, (M_*)* = M, and that normal equals completely additive (`PaperLib/Analysis/VonNeumannAlgebra/Predual*.lean`): `von-neumann-predual` must name it, and the last one need not be proved from scratch. See `notes/sakai.md`, `notes/traceduality.md`.
- **Thom spaces.** Next: independence of the collapse from the tube, the duality map. See `notes/thom.md`.
- **Traces.** Radon measures give traces on C₀(X), and conversely (`radon-trace-riesz`). Next: the closed domain of the trace on B(H) is K(H). See `notes/lsc-traces.md`.

## The branches

### Bordism (TangentialBordism; claim TauCetiRoadmap#8535)

| Branch `claude/…` | Head | Content | State |
|---|---|---|---|
| bordism-compact-support | dc9b0b3c60 | compact supports in unoriented bordism | waits for rel-bordism-group |
| bordism-disjoint-union | f61837e279 | unoriented bordism of disjoint unions | waits for bordism-compact-support, bordism-pair-isomorphism, rel-bordism-excision, rel-bordism-triple |
| bordism-group-small | 0069f4b9c8 | the bordism groups are small and independent of the universe | waits for bordism-group, #76294 |
| bordism-group | 54e73936d2 | define the unoriented bordism groups of a space | waits for bordism-trans |
| bordism-pair-isomorphism | c25c13a051 | maps of pairs that induce isomorphisms of bordism groups | waits for rel-bordism-exact |
| bordism-subcomplexes | 119820f777 | excision in unoriented bordism for subcomplexes | waits for rel-bordism-excision, bordism-pair-isomorphism |
| bordism-trans | e16e4b0857 | compose bordisms and define the bordism relation | complete, not opened |
| bordism-zero | e15fae99d0 | unoriented bordism in dimension zero | waits for bordism-group |
| boundary-orientation-local-diffeomorphism | 3a5a44b6fb | boundary orientations under local diffeomorphisms | open, #76300 |
| codim-zero-embedding | e6459881e3 | extend functions along smooth embeddings of codimension zero | complete, not opened |
| collar-extend | a312206e13 | extend maps prescribed on a collar | complete, not opened |
| glue-regular-value | 0822e93fcb | glue functions with a regular value along a boundary diffeomorphism | complete, not opened |
| homology-theory-nonnegative | e1431167d4 | homology theories that vanish in negative degrees | waits for unreduced-homology |
| orientation-disjoint-union | 52a929356a | the orientation of a disjoint union of manifolds | open, #76299 |
| rel-bordism-basic | 4fdab10a16 | define relative cycles and relative bordisms | complete, not opened |
| rel-bordism-boundary | f7708938f6 | the free face of a relative bordism | waits for rel-bordism-trans, bordism-trans |
| rel-bordism-cut | a17097539f | cut relative cycles and relative bordisms | waits for rel-bordism-trans, sublevel-embedding |
| rel-bordism-cylinder | 44c0c51db5 | homotopic relative cycles are relatively bordant | waits for rel-bordism-sublevel, collar-extend, codim-zero-embedding, glue-regular-value |
| rel-bordism-end | 51e20e665f | prepare an end of a relative bordism for gluing | waits for rel-bordism-basic, collar-extend, codim-zero-embedding |
| rel-bordism-exact | 1a666717c7 | the exact unoriented bordism sequence of a pair | waits for rel-bordism-group, rel-bordism-boundary |
| rel-bordism-excision | aef86ef6b4 | excision for unoriented bordism | waits for rel-bordism-group, rel-bordism-cut |
| rel-bordism-group | b2e2916e8e | define the unoriented bordism groups of a pair | waits for rel-bordism-trans, bordism-group |
| rel-bordism-mayer-vietoris | 0de76c907e | the Mayer–Vietoris sequence for unoriented bordism | waits for rel-bordism-exact, rel-bordism-excision |
| rel-bordism-small | e4acf25412 | the bordism groups of a pair are small | waits for rel-bordism-group, bordism-group-small |
| rel-bordism-sublevel | dee0a56aee | regular sublevels as relative bordisms | waits for rel-bordism-basic |
| rel-bordism-trans | ca7d909317 | relative bordism is an equivalence relation | waits for rel-bordism-cylinder, rel-bordism-end |
| rel-bordism-triple | e91487dd4a | the exact unoriented bordism sequence of a triple | waits for rel-bordism-exact |
| rel-bordism-zero | 8125c30365 | unoriented bordism of pairs in dimension zero | waits for rel-bordism-exact, bordism-zero |
| singular-manifold-small | 90feaa7706 | diffeomorphism classes of manifolds over a space are small | open, #76294 |
| sublevel-embedding | 86f9811359 | the inclusion of a regular sublevel is a smooth embedding | complete, not opened |
| unoriented-bordism-theory | 517a66612d | unoriented bordism is a homology theory on CW pairs | waits for bordism-disjoint-union, bordism-subcomplexes, homology-theory-nonnegative |

### Characteristic classes

| Branch `claude/…` | Head | Content | State |
|---|---|---|---|
| complexification-euler-class | 3420300f39 | the Euler class of a complexification | open, #76752 |
| complexification-metric | 357db81e7f | the Hermitian metric on the complexification of a vector bundle | open, #76751 |
| integral-stiefel-whitney-reduction | 783a6ef343 | integral Stiefel–Whitney classes mod 2 | ON HOLD, overlap with quantum-topology: depends on ring-bockstein-cup |
| integral-stiefel-whitney | 2cbb842bb2 | integral Stiefel–Whitney classes | waits for ring-bockstein |
| pontryagin-classes | 70c98cd9b8 | Pontryagin classes | waits for complexification-metric |
| pontryagin-euler-class | 06d3701ab1 | the top Pontryagin class is the square of the Euler class | waits for pontryagin-classes, complexification-euler-class |
| pontryagin-mod-two | aa6908e85d | Pontryagin classes mod 2 | waits for pontryagin-classes |
| ring-bockstein-cup | 619572ff9e | the reduced Bockstein homomorphism is a derivation | ON HOLD, overlap with quantum-topology: Sq¹ and the Cartan formula mod 2 (ours: any coefficient ring) |
| ring-bockstein | a7e8a9e240 | the Bockstein homomorphism of a quotient of the coefficient ring | open, #76750 |

### Thom spaces (claim #10545)

| Branch `claude/…` | Head | Content | State |
|---|---|---|---|
| thom-collapse | 8fb34df9ec | the collapse map onto a Thom space | open, #76683 |
| thom-map | 314d6ba1a9 | the universal property and functoriality of Thom spaces | open, #76682 |
| thom-norm | 58fd2d3c38 | the Thom space does not depend on the fibre norm | waits for thom-map |
| thom-one-point | a2cb7d3d1c | the Thom space over a compact base is a one-point compactification | waits for thom-map |
| thom-smash | cfe6054697 | smash products and the Thom space of an external direct sum | waits for thom-map |
| thom-suspension | 08a74bbfa9 | the Thom space of a bundle plus a trivial bundle is a suspension | waits for thom-map |

### Principal bundles (claim #10546)

| Branch `claude/…` | Head | Content | State |
|---|---|---|---|
| contractible-fibre | 3901aeed54 | numerable bundles with contractible fibre are homotopy equivalences | open, #76713 |
| equivariant-extension-cw | b5e424d144 | equivariant maps out of principal bundles over relative CW complexes | ON HOLD, overlap with quantum-topology: equivariant maps out of principal bundles over CW complexes (ours: also relative to any base) |
| milnor-classifying-map | 65e0182672 | the classifying map of a numerated principal bundle | ON HOLD, overlap with quantum-topology: classifying maps of principal bundles |
| milnor-classifying-prod | 1732b82503 | Milnor's classifying space of a product of groups | ON HOLD, overlap with quantum-topology: depends on the classification of principal bundles |
| milnor-equivariant-homotopy | 4ce786ecea | equivariant maps to Milnor's join are unique up to homotopy | open, #76292 |
| numerable-principal-classes | 9c01849fe7 | isomorphism classes of numerable principal bundles | ON HOLD, overlap with quantum-topology: classification of principal bundles |
| principal-bundles-cw | 0353399fab | the classification of principal bundles over CW complexes | ON HOLD, overlap with quantum-topology: classification of principal bundles |
| principal-classification | c6b939ef29 | the classification of numerable principal bundles | ON HOLD, overlap with quantum-topology: classification of principal bundles |
| principal-homotopy-invariance | f1e416be9e | homotopy invariance of numerable principal bundles | ON HOLD, overlap with quantum-topology: covering homotopy theorem over paracompact bases (ours: any base, numerable bundles) |
| universal-cw-recognition | 74073c97c9 | recognition of universal principal bundles over CW complexes | ON HOLD, overlap with quantum-topology: depends on equivariant-extension-cw |
| universal-principal-bundles | 6d25b7fa1a | numerable principal bundles with contractible total space are universal | ON HOLD, overlap with quantum-topology: classification of principal bundles |

### Traces on C*-algebras

| Branch `claude/…` | Head | Content | State |
|---|---|---|---|
| canonical-trace | 52b38ba66c | the canonical trace on bounded and on compact operators | open, #76764 |
| radon-trace-gns | a65f312b51 | the GNS space of the trace of a measure is L² | waits for radon-trace; changes in review-6 |
| radon-trace-riesz | 9f6cae7398 | densely defined lower semicontinuous traces on C₀(X) are Radon measures | waits for radon-trace, trace-pedersen |
| radon-trace | 1438401c08 | the trace on C₀(X) given by a measure | needs a rebase and the changes in review-6 |
| trace-closed-domain | 4c48062ed2 | reduction of a trace to its closed domain | superseded: merged by another author on 31 December (#24132 on their second server); only the last theorem, on lower semicontinuity of the restriction, is new |
| trace-gns-bounded | 3b817c209a | the GNS space of a bounded trace | open, #76765 |
| trace-gns-kernel | 7b472ca9f7 | a semifinite trace is faithful iff its GNS representation is injective | waits for #76757, whose lemma `gnsNonUnitalStarAlgHom_eq_zero_iff` replaces one of this branch |
| trace-hilbert-algebra | 0f877ad280 | Hilbert algebras, and the Hilbert algebra of a trace | open, #76757 |
| trace-ideal-correspondence | 0fde7f6328 | traces as densely defined traces on closed ideals | waits for trace-ideal-extension; adapt to `IsTrace.closedDomain` of main |
| trace-ideal-extension | 3fb0af3b99 | extension by infinity of a trace on a closed ideal | needs a rebase and the small changes in review-6 |
| trace-pedersen | c0b2067b17 | traces on the Pedersen ideal | open, #76756 |
| trace-regularization | eea2e6fda4 | the lower semicontinuous regularization of a trace | open, #76763 |

### Preduals and W*-algebras (claims #8538, #10547)

| Branch `claude/…` | Head | Content | State |
|---|---|---|---|
| predual-jordan | 4050a9c96a | positive functionals in the predual of a von Neumann algebra | superseded by wstar-jordan |
| predual-mul | 28de257cf5 | multiplication in a W⋆-algebra is separately weak-⋆ continuous | waits for predual-star, #76631, #74043, projections-span, #76632 |
| predual-order | f5d5c4c4c1 | the order of a C⋆-algebra with a predual | open, #76631 |
| predual-separable | 0dce59cc09 | von Neumann algebras with separable predual | waits for von-neumann-predual, trace-class-duality, predual-weak-star-closed, ultraweak-weak-star |
| predual-star | 99b4442b9e | the star and positivity in a C⋆-algebra with a predual | waits for predual-order, #76631, dixmier-ng, #74043 |
| predual-transport | ca6b9fc816 | preduals of retracts and of conjugate spaces | open, #76293 |
| predual-unique | 29adad6b27 | the predual of a W⋆-algebra is unique | waits for predual-mul, predual-star, #76631, #76632, #74043 |
| predual-weak-star-closed | a526ea6f26 | preduals of weak-* closed subspaces | open, #76681 |
| projections-span | b73628b036 | projections span a monotone σ-complete C⋆-algebra | open, #76632 |
| sakai | c094683eb8 | Sakai's theorem on W⋆-algebras | waits for predual-mul, predual-star, #76631, #76632, #74043 |
| separable-representation | 928b886f48 | W⋆-algebras with separable predual | waits for sakai, predual-mul, predual-star, #76631, #76632, #74043 |
| trace-class-duality | 1a2ce62765 | the dual of the trace class is the space of bounded operators | open, #76712 |
| ultraweak-weak-star | c6a7d690e9 | the ultraweak topology is the weak-* topology of the trace class | waits for trace-class-duality |
| von-neumann-predual | eaff643eb8 | the predual of a von Neumann algebra | waits for trace-class-duality, predual-weak-star-closed, ultraweak-weak-star |
| wstar-jordan | 9687708c1c | Jordan decomposition in the predual of a W⋆-algebra | waits for predual-star, #76631, #74043 |

### Q-systems and C*-categories (claim #8538)

| Branch `claude/…` | Head | Content | State |
|---|---|---|---|
| cstar-direct-sum | 45a89c8f31 | direct sums of arbitrary families in C⋆-categories | open, #76487 |
| dagger-bicategory | 4b8abf14b8 | dagger bicategories and dagger pseudofunctors | open, #76422 |
| hilbert-splittings | e275cd0b1b | Unitary splittings in the categories of Hilbert spaces | open, #76515 |
| qsystem-bicategory | aa3c92f69b | the bicategory of Q-systems | open, #76425 |
| qsystem-bimod-completion | 87eff58e45 | orthogonal sums and splittings of bimodules | open, #76423 |
| qsystem-bimod-cstar | 651a82c6de | the C*-category of dagger Frobenius bimodules | open, #76424 |
| qsystem-bimod-frobenius | d67308e540 | Frobenius equations of a bimodule from coisometric actions | open, #76513 |
| qsystem-dagger-functor | 683d7ac392 | Q-systems and their bimodules under dagger tensor functors | open, #76514 |

### Modular categories

| Branch `claude/…` | Head | Content | State |
|---|---|---|---|
| smatrix-transparent | 17e0680d98 | a braided fusion category is modular iff only the unit is transparent | ON HOLD, overlap with quantum-topology: modularity criterion |

### Products (claim #8537)

| Branch `claude/…` | Head | Content | State |
|---|---|---|---|
| cup-products | 1d94f076da | cup products and cross products on the cohomology of CW complexes | waits for internal-products |
| internal-products | ac74975cba | internal products and the coefficient ring of a multiplicative theory | waits for multiplicative-theory |
| multiplicative-theory | f043edb290 | multiplicative reduced cohomology theories | waits for smash-suspension |
| smash-comparison | 6cb6a6fd15 | the two topologies on the smash product of based spaces | waits for smash-product, thom-smash |
| smash-monoidal | c61dc88dd8 | the pointed homotopy category of CW complexes is symmetric monoidal | ON HOLD, overlap with quantum-topology: symmetric monoidal smash product of based k-spaces (ours: pointed CW complexes up to homotopy) |
| smash-product | 6f263e1156 | the smash product of pointed CW complexes | complete, not opened |
| smash-suspension | 095afe5731 | suspension coordinates in smash products | waits for smash-monoidal |

### Cohomology theories, Brown representability (claims #8537, #10420)

| Branch `claude/…` | Head | Content | State |
|---|---|---|---|
| based-cellular-approximation | 96f11e29db | cellular approximation relative to a subcomplex carried into the 0-skeleton | open, #76493 |
| brown-cohomology-theory | b3f1d8077e | reduced cohomology theories are representable on connected complexes | waits for brown-representability, brown-mayer-vietoris |
| brown-connected-cw | 3932811c50 | spheres detect isomorphisms of connected pointed CW complexes | open, #76489 |
| brown-half-exact | 076ba0841b | Brown representability for half-exact functors | open, #76488 |
| brown-mayer-vietoris | 7a32fc3f85 | the Mayer–Vietoris property of reduced cohomology theories | waits for pair-connecting, cw-mapping-cylinder, brown-connected-cw, mayer-vietoris-ladder, #75772 |
| brown-representability | 7e64d5edbc | Brown representability on connected pointed CW complexes | waits for brown-half-exact, reduced-telescope, brown-connected-cw, cw-triad, cw-mapping-cylinder |
| cone-cw-pair | f8845a7538 | the cone on a pointed CW complex as a CW pair | waits for reduced-to-unreduced, reduced-mapping-cone-cw, cw-pair-boundary |
| connecting-map-right-cup | 4f60612a21 | the connecting morphism of a pair and the cup product on the right | open, #76297 |
| cw-mapping-cylinder | 6535a2ddc0 | the mapping cylinder of a cellular map is a CW complex | complete, not opened |
| cw-pair-boundary | 1a9a99d651 | the boundary map of a CW pair | waits for pair-mapping-cone, cw-pair-quotient, #76512 |
| cw-pair-quotient-iso | f9b587ae86 | the relative groups of a CW pair are those of its quotient | waits for unreduced-homology, cw-pair-quotient, subcomplex-cone |
| cw-pair-quotient | 6d6fd6c75b | the pointed quotient of a CW pair | waits for unreduced-cohomology, #68840, pointed-quotient-adjunction |
| cw-pushout-subcomplex | 0da2ed1282 | the base of a cellular pushout is a subcomplex | open, #76349 |
| cw-range-subcomplex | b89a0f2ecf | the range of a map carrying cells onto cells is a subcomplex | open, #76492 |
| cw-triad | c70b516c80 | homotopy pushouts of pointed CW complexes as unions of subcomplexes | waits for cw-mapping-cylinder, #76349 |
| cylinder-pair-cohomology | 958d2b3b98 | the relative cohomology of a cylinder modulo its ends | open, #76298 |
| exact-braid | 9d7e6b3cc8 | the braid lemma, and the exact sequence of a triple from it | open, #76679 |
| mayer-vietoris-ladder | 39460c0ef3 | the Mayer–Vietoris sequence of a ladder in an abelian category | open, #76494 |
| pair-connecting | 0f6ec9e663 | the mapping cone of a cofibration and the connecting morphism of a CW pair | open, #76512 |
| pair-mapping-cone | ec54a9f4f6 | the mapping cone of a pair of spaces | waits for #76680, #76512 |
| pointed-cw-subcomplex-inclusions | eb40e229ac | inclusions between subcomplexes in the pointed CW homotopy category | open, #76490 |
| pointed-quotient-adjunction | c9168497df | the based quotient of a pair as a left adjoint | open, #76680 |
| quotient-excision | 14a3440fd1 | excision for the quotient of a pair of spaces | open, #76753 |
| reduced-homology-spheres | dfa6a82786 | the reduced homology of spheres | open, #76295 |
| reduced-mapping-cone-cw | 6ca6b46c31 | the CW structure on the reduced mapping cone of a cellular map | waits for reduced-mapping-cone-pushout |
| reduced-mapping-cone-pushout | 22a062392b | the reduced mapping cone as a pushout | open, #76296 |
| reduced-pair-sequence | 16a46835de | the exact sequence of a CW pair in a reduced theory | waits for #76512, #76296, #76349, reduced-mapping-cone-cw, #68840 |
| reduced-telescope | a6a0287021 | the reduced mapping telescope as a weak colimit of pointed CW complexes | open, #76491 |
| reduced-to-unreduced | a1a266eac5 | the unreduced cohomology theory of a reduced one | waits for reduced-pair-sequence, cw-pair-boundary, quotient-excision, #68840 |
| reduced-unreduced-equivalence | 7cf54dc01a | reduced and unreduced cohomology theories are equivalent | waits for unreduced-to-reduced |
| reduced-unreduced-homology | d5b0a08892 | reduced and unreduced homology theories are equivalent | waits for reduced-unreduced-equivalence, unreduced-homology |
| relative-cylinder | 2fbc3f8a58 | the relative cylinder of a based CW complex | open, #76350 |
| subcomplex-cone | b93d512e5d | attaching a cone to a CW complex along a subcomplex | waits for unreduced-cohomology, #68840 |
| unreduced-homology-mayer-vietoris | 7c61a15b70 | the Mayer–Vietoris sequence in unreduced homology | waits for unreduced-mayer-vietoris, unreduced-homology |
| unreduced-homology-splitting | 03060a1d4b | the split augmentation in unreduced homology | waits for unreduced-homology |
| unreduced-homology-triple | 8c6e2f1323 | the exact sequence of a triple in unreduced homology | waits for unreduced-homology, unreduced-triple |
| unreduced-homology | 97bab036fc | unreduced homology theories on CW pairs | waits for unreduced-cohomology, #68840 |
| unreduced-mayer-vietoris | 2bc4442be1 | the Mayer–Vietoris sequence in unreduced cohomology | ON HOLD, overlap with quantum-topology: Mayer–Vietoris for a cohomology theory, in part |
| unreduced-to-reduced | c135e726cb | the reduced cohomology theory of an unreduced one | waits for reduced-to-unreduced, cone-cw-pair, unreduced-triple, cw-pair-quotient-iso |
| unreduced-triple | 7e699bfc3a | the exact sequence of a triple in unreduced cohomology | waits for unreduced-cohomology, #68840, exact-braid |
