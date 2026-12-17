# Target A — ModelCategories §2.1.1 (Quillen functors)

## Deliverable

- Lean file: `.ultramath/smxre905c/m1/Quillen.lean`
- SHA-256: `0078cf5363312ca9b78f4af4fe4a2551804d3fa2ec76b4e31ae864b4302c18aa`
- No main-checkout, dependency, branch, or toolchain file was edited. No PR, issue, or comment was created.

The declarations are in `HomotopicalAlgebra`, matching the existing model-category API, except that the predicate on an adjunction and its dot-notation API are in `CategoryTheory.Adjunction`.

## Source fidelity

The two functor classes reproduce `Suggested.lean` exactly. In particular, `IsRightQuillen.trivialFibrations_le` uses `trivialFibrations D ≤ (trivialFibrations C).inverseImage G`, as in the roadmap file (the `D` in the prompt's copied field was treated as a transcription typo, following the authoritative suggestion and the mathematical definition).

The required central statement is exactly:

```lean
theorem HomotopicalAlgebra.isLeftQuillen_iff_isRightQuillen
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    IsLeftQuillen F ↔ IsRightQuillen G
```

with `[Category C] [ModelCategory C] [Category D] [ModelCategory D]` implicit section parameters and independent universe parameters. `#check` confirmed that there are no additional parameters.

The additional class required by README §2.1.1 is:

```lean
class CategoryTheory.Adjunction.IsQuillen (adj : F ⊣ G) : Prop where
  isLeftQuillen : IsLeftQuillen F
```

Both equivalent formulations are supplied for this class:

```lean
adj.IsQuillen ↔ IsRightQuillen G

adj.IsQuillen ↔
  cofibrations C ≤ (cofibrations D).inverseImage F ∧
    fibrations D ≤ (fibrations C).inverseImage G
```

The mixed formulation is also supplied directly for `IsLeftQuillen F`. No roadmap hypothesis or conclusion was weakened, omitted, or strengthened.

## Exact declaration names

- `HomotopicalAlgebra.IsLeftQuillen`
- `HomotopicalAlgebra.IsRightQuillen`
- `HomotopicalAlgebra.IsLeftQuillen.of`
- `HomotopicalAlgebra.IsLeftQuillen.map_cofibration`
- `HomotopicalAlgebra.IsLeftQuillen.map_trivialCofibration`
- `HomotopicalAlgebra.IsRightQuillen.of`
- `HomotopicalAlgebra.IsRightQuillen.map_fibration`
- `HomotopicalAlgebra.IsRightQuillen.map_trivialFibration`
- `CategoryTheory.Adjunction.cofibrations_le_inverseImage_iff_trivialFibrations_le_inverseImage`
- `CategoryTheory.Adjunction.trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage`
- `HomotopicalAlgebra.isLeftQuillen_iff_isRightQuillen`
- `HomotopicalAlgebra.isLeftQuillen_iff_cofibrations_le_and_fibrations_le`
- `CategoryTheory.Adjunction.IsQuillen`
- `CategoryTheory.Adjunction.instIsQuillen`
- `CategoryTheory.Adjunction.isLeftQuillen`
- `CategoryTheory.Adjunction.isRightQuillen`
- `CategoryTheory.Adjunction.isQuillen_iff_isLeftQuillen`
- `CategoryTheory.Adjunction.isQuillen_iff_isRightQuillen`
- `CategoryTheory.Adjunction.isQuillen_iff_cofibrations_le_and_fibrations_le`

There is also one anonymous, kernel-checked nonvacuity example for the identity functor and identity adjunction.

The two lifting-transfer lemmas respectively use `(cofibrations, trivialFibrations)` and `(trivialCofibrations, fibrations)` as weak factorization systems. All four implications go through `CategoryTheory.Adjunction.hasLiftingProperty_iff`, with `hasLiftingProperty_of_wfs` discharging the model-category lifting obligations. The principal equivalences then assemble these two transfers without further mathematical assumptions.

## Checks actually run

From the main checkout, using Lean `4.37.0` (`8ace68f13a4e75a6379035dc8cb6366221ca8c1d`):

```text
python3 .skill/tauceti-contribute/scripts/tauceti.py lake env lean .ultramath/smxre905c/m1/Quillen.lean
```

passed after the complete definitions and proofs were in place.

Temporary `#print axioms` and `#check` commands were appended to that same file and checked with the same command. They were subsequently removed. The output is saved in `.ultramath/smxre905c/m1/check-output.txt`. Every one of the 19 named declarations above reported exactly:

```text
[propext, Classical.choice, Quot.sound]
```

The `#check` output confirmed the central signatures and universes quoted above and the instance signature for `instIsQuillen`.

The final cleaned file was then checked directly with the required environment and warnings as errors:

```text
PATH=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/.cache/open-math-skills/tauceti/elan/bin:$PATH \
  env -u LEAN_PATH lake env lean -DwarningAsError=true \
  .ultramath/smxre905c/m1/Quillen.lean
```

It exited with status 0 and no output.

A token scan found no `sorry`, `axiom`, `native_decide`, `set_option`, `unsafe`, `meta`, `#print`, or `#check` in the final source. All proof bodies are below 50 lines; the longest are the two 13-line lifting-transfer proofs.

## Duplication, hypotheses, and nonvacuity

- Searched pinned Mathlib and local Tau Ceti for Quillen names, `hasLiftingProperty_iff`, inverse-image/lifting formulations, and the model-category weak-factorization equalities. No existing Quillen-functor definition or target equivalence was found. The proof reuses the existing lifting and weak-factorization APIs rather than introducing parallel square machinery.
- Read-only GitHub API searches of open Tau Ceti PRs returned zero matches for both `"IsLeftQuillen"` and `"Roadmap: ModelCategories"`. A broader open-PR search for `"Quillen"` returned seven unrelated PRs. This was metadata search, not a source audit of every open PR.
- The identity functor on any model category satisfies both preservation definitions, and the identity adjunction satisfies `IsQuillen`; the file checks all three facts in its anonymous example. A concrete Mathlib specialization is the identity adjunction on bounded-below cochain complexes over an abelian category with enough injectives, under the scoped `CochainComplex.Plus.modelCategoryQuillen` instance.
- The model-category instances in the central declarations are exactly those required by the roadmap. The extra lifting lemmas expose the two precise preservation equivalences used to assemble that target. No unused section parameter appeared in the inspected principal signatures.

## Remaining uncertainty / checks not run

There is no known mathematical or elaboration gap. The intended eventual repository path would be `TauCeti/AlgebraicTopology/ModelCategory/Quillen.lean`; that path was not created because this run is restricted to the member directory. The API name `CategoryTheory.Adjunction.IsQuillen` is the natural dot-notation choice but is a local design decision not fixed by `Suggested.lean`.

A full Tau Ceti build, full lint suite, and the helper's live `check` command were not run. The build was outside this task's permitted scope, and the live helper would fetch/write caches outside this member's directory. No success is claimed for those checks.
