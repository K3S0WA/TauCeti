# Recovery records

## AL §5.1.1: recovered inserter-equivalence formulation failures

**Current state: recovered, not blocked.** The proof candidate was accepted in `smxs1a9no` and
integrated as `TauCeti/CategoryTheory/Inserter/Algebra.lean`; no mathematical or Lean step remains
missing. This entry records earlier failures as required by Stage 2 rule 18. It is not a request for
new mathematical help and does not mark the target complete before its remaining reviews/checks.

### Mathematical proof in words

An algebra `(A,a)` is already an object of `Inserter T (𝟭 C)` by taking `a` as the inserter arrow.
The algebra morphism and inserter morphism conditions are definitionally the same. Dually a
coalgebra `(V,s)` belongs to `Inserter (𝟭 C) T`, and the inserter square is the symmetry of the
coalgebra morphism equation. Use the same carrier, structure arrow and morphism in both directions.
The object round trips are then definitional identities, so the unit and counit can be `Iso.refl`.
All four comparisons with the forgetful/projection functors to the base are likewise definitional.

### Why two formulations failed

1. `NatIso.ofComponents` with default naturality automation, then `cat_disch`, did not apply the
   new algebra/coalgebra/inserter structure extensionality lemmas at the required projections.
2. Building components with `Endofunctor.Algebra.isoMk`, `Endofunctor.Coalgebra.isoMk`, and
   `Inserter.mkIso` introduced projection and dependent-transparency goals instead of using the
   definitional object round trips. Further rewriting of those goals was the wrong repair.

Exact contemporary outputs are saved on `wip` under `stage2/AL-5.1.1/logs/compile-draft-2.log`
through `compile-draft-8.log`, with the proof author's recovered-failure note under
`stage2/AL-5.1.1/progress/HELP.md`.

### Compiling historical outline with the missing step

This fenced Lean code deliberately contains a proof hole; it is not an accepted proof. It was
elaborated with pinned Lean 4.37.0 and produced only the intentional `declaration uses 'sorry'`
warning. The exact file and output are saved on `wip` as
`stage2/AL-5.1.1/RecoveredOutline.lean` and `stage2/AL-5.1.1/recovered-outline.log`.

```lean
import TauCeti.CategoryTheory.Inserter.Algebra

open CategoryTheory

namespace RecoveredInserterOutline

universe v u

variable {C : Type u} [Category.{v} C]

open Endofunctor

def algebraUnitOutline (T : C ⥤ C) :
    𝟭 (Algebra T) ≅ Algebra.toInserter T ⋙ Algebra.ofInserter T :=
  NatIso.ofComponents (fun A ↦ Iso.refl A) (fun {X Y} f ↦ by
    apply Algebra.Hom.ext
    simp only [Algebra.comp_f]
    sorry)

end RecoveredInserterOutline
```

### Recovery

The final construction chooses identity-on-data functors from the start. Every unit/counit
component is then `Iso.refl`; naturality and triangle proofs first expose composition projections,
then use `Hom.ext`/`Inserter.hom_ext` and category identity laws. Coalgebra maps use exactly
`f.h.symm` and `f.comm.symm`. The final file has no hole, transport, `erw`, `HEq`, or added premise.
