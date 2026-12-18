# Coalgebra direction: verified partial implementation and exact block

## Outcome

This is genuine, sorry-free **partial progress**, not a completed WFS §5.1.3 implementation.
The missing theorem is

```lean
(CoalgebraArrow.compOperation A f g).CoherentSelf
```

Consequently there is no full vertical composition, vertical `Category`, `StrictDoubleCategory`,
`StrictDoubleFunctor`, cell pasting/interchange construction, or composition-with-vertical-identity
computation yet. These absences are deliberate: none has been replaced by weaker cloven data or an
extra premise. Board finding `f8` is the requested HELP / stated-block note. The two preserved
formulation failures are `.scratch/comp-coherence-attempt-02.log` and
`.scratch/comp-coherence-attempt-03.log`.

## Verified mathematics delivered

`TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraDouble.lean`

- `CoalgebraArrow A X Y`: an exact `hom : X ⟶ Y`, an `Arrow.mk hom` comonad structure, full counit
  and coassociativity; exact EM/copointed conversions and endpoint computations, no transports.
- `CoalgebraArrow.Hom`: ordinary commutative-square data with actual coalgebra compatibility and a
  conversion to an EM coalgebra morphism. `homId` gives identity cells.
- Canonical structured lifts, both naturality statements, and free-algebra recovery of the section.
- `LiftOperation`: fillers, both triangles, and naturality in full monad-algebra morphisms.
- Self-coherence reconstruction `LiftOperation.toCoalgebra` **proves full coassociativity**, not
  just copointed data. `coherentSelf_ofCoalgebraArrow` proves the converse for canonical operations.
- GKR identity operation (choosing the square's top map) and full `identityCoalgebra`.
- Full cofree `firstFactorCoalgebra` on every exact first factor.
- GKR `compFirstSquare`/`compSecondSquare` and `compOperation`, with both triangle formulas,
  projection formulas, and naturality through both steps. This operation is not claimed to have the
  unproved higher coherence needed for vertical composition.

`TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraDoubleChecks.lean` verifies generic
ordinary-import consumers and concrete identity-left witnesses using
`AccessibleWFSChecks.boolUnitArrow`: the full cofree coalgebra on `id_Bool`, its identity square,
its full vertical identity, computations of underlying maps/sections, and its two-step operation.

## Q1–Q5

- **Q1 Source:** PASS for the implemented fragment. WFS README §5.1.3 lines 347–349, GKR §3.2,
  and §4.2 were read. Vertical data carries full comonad coassociativity; operation composition is
  exactly `ψ(φ(u,vg),v)`, with identity choosing `u`. Full target: BLOCKED as stated above.
- **Q2 Hypotheses:** PASS. Inputs are only `[Category C]` and the existing full 16-field AWFS.
  There is no `IsWFS`, accessibility, cardinal, LP-class, or choice-of-diagonal premise.
- **Q3 Counterexample/declined reason:** DECLINED premise-omission proof because no source premise
  was omitted; the missing coherence proof is reported, not declared unnecessary. As a concrete
  incidence rejection, the existing `boolUnit_not_leftClass` proves `Bool ⟶ PUnit` is not a left
  coalgebra map for the identity-left system, so arbitrary maps/retracts cannot be substituted for
  the required full vertical class. Nor does its copointed two-step operation discharge the distinct
  full-coherence equation shown in the failure logs.
- **Q4 Incidence:** PARTIAL. Indexed vertical sources/targets and compatible-square incidence are
  exact and definitional. Object/horizontal identity on C and the strict-double/functor incidence
  cannot be claimed while vertical composition is absent.
- **Q5 Sizing:** PASS. 578 and 117 lines, both below the 1000-line new-file ceiling; line checker is
  clean. Only `universe v u`, with `Category.{v} C`. Final available disk is 46 GiB (>20 GiB).

## Validation actually run

Toolchain: Lean 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. Task basis named
`ca42647f97`; final read-only HEAD observation was `cf8d78ff76e94ab537319b649fc23094b1baacae`
(canonical work by others was not changed or pinned). Only focused DoubleCategory dependencies were
built/unpacked. No broad build, cache deletion, canonical edit, push, PR, or coordinator verification
was performed.

Successful focused commands (all logs empty on the final runs):

```sh
python3 .skill/tauceti-contribute/scripts/tauceti.py lake env lean \
  .ultramath/smxt8b2qm/m2/TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraDouble.lean

# `LP` is the non-empty output of `tauceti.py lake env printenv LEAN_PATH`.
python3 .skill/tauceti-contribute/scripts/tauceti.py lake env env \
  LEAN_PATH="$PWD/.ultramath/smxt8b2qm/m2/outputs/lib/lean:$LP" \
  lean --root=.ultramath/smxt8b2qm/m2 \
  -o .ultramath/smxt8b2qm/m2/outputs/lib/lean/TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraDouble.olean \
  .ultramath/smxt8b2qm/m2/TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraDouble.lean

# Same overlay/root invocation for AlgebraicCoalgebraDoubleChecks.lean.
python3 .scratch/tauceti-scripts-b4xbh4av/long_lines.py \
  TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraDouble.lean \
  TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraDoubleChecks.lean
```

The member-owned output root symlinks missing canonical artifacts solely to let Lean keep imports in
one `TauCeti` package root; no canonical artifact was overwritten. Final logs:
`.scratch/final-main-direct.log`, `final-main-overlay.log`, `final-consumer-02.log`,
`final-long-lines.log`, and `final-axioms-02.log`.

The external axiom script `.scratch/AxiomsCoalgebra.lean` imports the ordinary checks and audits all
principal structures, constructors, reconstructions, operation formulas, naturality proofs, and
concrete witnesses. Every listed declaration depends only on `propext`, `Classical.choice`, and
`Quot.sound`. The forbidden-construct source audit found no `sorry`, custom axiom, native decision,
`eqToHom`, `HEq`, `erw`, `set_option`, library `#print/#check/#eval`, or added WFS/accessibility
premise. This was a focused audit, not an unscoped canonical-library audit.

## Hashes and files intended for integration

```text
c474bde955db90658fdfd7d5e1a3aa3f24ea891d3830f4dcd3c65a2eaee0e113  AlgebraicCoalgebraDouble.lean
43ca983d8eba7687065fe379fdd55fb76da97825b3afe8d5c4999619c3c8aa7d  AlgebraicCoalgebraDoubleChecks.lean
```

Integration candidates are the two same-named files under
`.ultramath/smxt8b2qm/m2/TauCeti/CategoryTheory/MorphismProperty/`. Main imports
`AlgebraicUnderlying`, `DoubleCategory.Functor`, and `DoubleCategory.CommutativeSquares`; checks add
`AlgebraicIdentity`. Output artifacts in `outputs/` and audit/failure files in `.scratch/` are not
integration sources. Coordinator-owned productization and full-target verification remain open.
