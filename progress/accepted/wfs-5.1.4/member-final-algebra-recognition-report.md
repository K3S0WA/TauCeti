# Final original algebra recognition

## Result

`src/FinalStrictRecognition.lean` proves, for the original `Presentation P` and
`Q := P.topComposition H V U`, with no additional premise:

- `comparisonVertical_top_id_raw`: the requested raw comparison equation for
  `VerticalArrow.id X` and `Q.id (U.obj X)`;
- `comparisonVertical_top_comp_raw`: the requested raw comparison equation for every
  original `f`, `g` and `Q.vcomp`;
- `topStrictDoubleIso`: a genuine
  `StrictDoubleIso D (AlgebraicWFS.doubleCategory Q.toAlgebraicWFS)`;
- `topStrictDoubleIso_hom_comp_forgetful`: `hom.comp forgetful = U`;
- `topStrictDoubleIso_hom_obj`: `hom.obj a = a`, and
  `topStrictDoubleIso_inv_obj`: `inv.obj a = a`.

`topForwardVertical_id` and `topForwardVertical_comp` specialize precisely the accepted
`forwardVertical_id_of_comparison` and `forwardVertical_comp_of_comparison`. There are no
`hid` or `hcomp` inputs to the final construction.

## Proof outline

1. On an identity ordinary arrow, a full Prop 4 algebra is canonical. Thus `U.vMap_id`,
   `canonicalIdentityAlgebra_unique`, and `composition_identity_eq` prove raw identity.
2. Composite monad-iso transport lemmas reduce `originalAlgebra` of a raw comparison algebra
   to the original strict EM comparison algebra.
3. The new generic strictness lemma `algebra_eq_of_arrow_iso_boundary_casts` shows that an
   arrow-algebra iso with equality-cast components transports along an actual arrow equality.
   Applied to `originalCompositeIso` and its two boundary formulas, this proves the strict
   equality `originalComposite = comparison precomposite`.
4. Strict comparison-inverse object laws and vertical pasting congruence identify the
   `precomposite` of the comparison algebras of `f` and `g` with `edgeComp V f g`.
5. Transport along `originalMonadIsoTopRightMonad` gives the complete-monad-algebra comparison
   for `normalizedComposite`. `U.vMap_comp` and the accepted heterogeneous Prop 4 algebra
   adapter then give the exact raw binary equation.
6. The accepted forward adapters and `strictDoubleIsoOfVerticalLaws` produce the final strict
   iso, preserving the accepted horizontal/cell, inverse, forgetful, and object equations.

## Integration and verification

The accepted normalized and comparison branches both exported three identical helper names.
`src/StrictIsoComparisonJoined.lean` explicitly imports normalized `VerticalCells` and reuses
those same declarations; its only other delta imports no new mathematics and retains every
other declaration of accepted `StrictIsoComparison.lean`. The accepted original copies remain
byte-identical. Compiling the normalized tail from its accepted `progress/...` paths also keeps
its anonymous private-instance names distinct from the comparison branch.

Run `bash verify-final.sh` in this directory. The final ordinary-import consumer exercises all
exported helper and final theorem signatures, both strict inverse laws, both raw equations, and
all final recovery equations.

The clean replay passed:

- exact actual import closure: **34 sources, 8901 lines**, dependency-first, no Probes;
- pinned Tau Ceti wrapper/Lake environment and warning-as-error compilation;
- fresh hashes before and after, identical;
- all source files within line/width caps and no forbidden constructs;
- **8 axiom reports**, each exactly `propext`, `Classical.choice`, `Quot.sound`;
- no PR-sized, CI, or receipt claim (the full closure exceeds the PR cap).

Current hashes:

- final source: `a21eb5d0820f79808333bafe23197552d09d689dc02c8703be818d46d0e6979d`;
- joined adapter: `59060dcde15b7683a33f5885e21d19e5c0e52999fa14b94cd4365b36185a9c09`;
- ordinary consumer: `245eec618676f5f328f50ab63ffdd7c5b34f03b219f6a15f9ab5e7448051265e`.

Logs are in `logs/final-replay.log`, `logs/final/`, and the before/after hash files there.
