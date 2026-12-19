# WFS §5.1.3 integration: independent source-fidelity audit

## Verdict and scope

Direction 6 **passes the final D1–D5 mathematical source-fidelity scope on the exact sources in this member tree**. Both full indexed vertical categories, both strict double categories, both unconditional forgetful strict double functors, and the joint arbitrary-AWFS/Bool consumer have the structures, quantifiers, composition order, cell boundaries, orientation, and underlying-square behavior required by Bourke–Garner §§2.7–2.8 and the integration brief.

This verdict is not inferred from earlier pass logs. I read the primary downloaded text and the current declarations, copied the hash-posted final sources into the m6-owned tree, replayed them, and compiled independent projections. No mathematical fidelity gap remains in this final bundle. The module-graph owner was separately asked to rebind its older umbrella `f500bcf9…` to the corrected final `2cd90da1…`; see the review history below.

Primary source used: `.scratch/bg-source/algebraic-wfs-I.txt`, §2.3, Lemma 1/(2.9) in §2.7, and (2.10) plus the double-category/forgetful-functor paragraph in §2.8.

## Exact audited source identities

All hashes below are SHA256 after the final compilation; `logs/final-chain/final-source-manifest.sha256` and `final-source-manifest-after.sha256` are byte-for-byte identical.

| Declaration/source | SHA256 |
|---|---|
| `AlgebraicCoalgebraDouble.lean` | `1f78416f51eb2a0a760c3aa9bab935798ea300a7a083bd89724667a853fe419e` |
| `AlgebraicCoalgebraDoubleComposition.lean` | `34f187cf66dc7675cdc28165c149ca4f11c2b3da6af52cb89a93072dea5ad041` |
| `AlgebraicCoalgebraDoubleReconstruction.lean` | `6abc8f3d8f1539c70498c1cbac56a42d3d6fd58c2331e9c2e5ffa3133d2c89fa` |
| `AlgebraicCoalgebraDoubleCells.lean` | `4500fb42598eb29ddb7cfebb9deaa3fb79878c026d05d0100051777f78a46468` |
| `AlgebraicCoalgebraDoublePasting.lean` | `59b621eb2b3aa2b21a49054abc04798810b9e5a0c89d92ecd937f5a9efd372b7` |
| `AlgebraicCoalgebraDoubleAssembly.lean` | `53dcb24696e865a8917152c9152df9e2a06cc13e4e1dacd83aa91e73c234d83d` |
| `AlgebraicCoalgebraDoubleCategory.lean` | `d0380e11e1d0392d8a6aacb2e10f362dd6cd0be2cdc2eb0e5e9eb9c17f359110` |
| `AlgebraicCoalgebraDoubleForgetful.lean` | `7f544bfb0575638f85cd085a4513bbaa0c03df7d92d79d74fb842945bef1d19c` |
| `UnderlyingSquares.lean` | `980f35dc0da4f30870a6ba8027027bd2a8627f77d48aee36169bfff69a31392e` |
| `AlgebraicAlgebraDouble.lean` | `f1dc8ea43257fd8a6afb654691be7e24efc44f334da03e09aa94e900de484d75` |
| `AlgebraicAlgebraComposition.lean` | `bac104564389ed7607911f9fc0676143c347fd5dbb3c5ca6196e01fe576ec300` |
| `AlgebraicAlgebraLaws.lean` | `c458beee3bf084262da8b94b8b19de6b54daa28db82fca0e7e73223e7129cefc` |
| `AlgebraicAlgebraDoubleCells.lean` | `ca9b3c9350850c60a881409a7a702d2be5476fad707311970bc3584433f9cdf7` |
| `AlgebraicAlgebraDoubleCategory.lean` | `354904f7aad2d09931951f9bc02800bd98e02daeb205985dc0e4f8be41fc3c10` |
| `AlgebraicAlgebraDoubleForgetful.lean` | `0e69e437f3da1c0a984dba5dc916ce37a704cdbc137a20ec8cda547fd413d5a2` |
| `AlgebraicDoubleGlobalChecks.lean` | `2cd90da10d60da6f22385085ef54fff0a3e4818cc375429cc474af4972658649` |
| `audit/SourceFidelityProjections.lean` | `052837f8aa57e67629a08c4c525aa80f101e8617ec4bf4b9c5585658f8cfc5bd` |
| `audit/GlobalWitnessAxioms.lean` | `6f9da01a869a6d6006b5acaf312742186b5b0036d08aba199217b8d3a6767f02` |

`replay-audit.sh` is `7bd478881ce02e032bdb989861e748279cd3c8d0bfeb2bfdd2e0ed8ec7122ab9`.

The accepted m2 prefix and composition hashes are preserved exactly. The final reconstruction and cells differ from accepted m4/current m6 sources only by replacing the short-Base import with the full-prefix import; direct diffs found no statement or proof changes. No short `AlgebraicCoalgebraDoubleBase` source or import occurs in this tree. The current algebra category is the required `354904f7…`, not the stale manifested `899dbe7e…`; the corrected algebra forgetful source is `0e69e437…`, not the failing early `e6fd606e…`.

## Statement-by-statement source comparison

### Full vertical structures

`CoalgebraArrow` contains an exact indexed ordinary arrow `f`, a structure square `f ⟶ L f`, the counit law, and the coassociativity law. `VerticalAlgebra`/`AlgebraOn` contains an exact indexed ordinary arrow `g`, a structure square `R g ⟶ g`, the unit law, and the monad associativity law. The `toCopointedCoalgebra` and `toClovR` declarations are projections used in proofs; neither is a final vertical-object surrogate.

The independent consumer rechecks all four higher-law fields. Arbitrary first-factor coalgebras and free algebras provide full EM witnesses in the joint consumer.

### Binary and nullary composition

For algebras `f : X ⟶ Y` and `g : Y ⟶ Z`, the underlying composite is `f.hom ≫ g.hom`. The operation first lifts against `g` on the square with top `u ≫ f.hom`, uses that lift as the bottom of a square against `f`, and then lifts against `f`. This is exactly the displayed (2.10) order, expressed in Lean's diagrammatic composition convention. The identity operation chooses the square's bottom map. Unit and associativity equalities are proved for the actual reconstructed full algebras, not only their retraction components.

Coalgebra composition is the dual two-step operation: first lift against `f`, then against `g`, again on underlying `f.hom ≫ g.hom`; its identity operation chooses the top map. The final composite roundtrip is the accepted operation/coalgebra reconstruction, and the independent consumer computes

`LiftOperation.ofCoalgebraArrow A (CoalgebraArrow.comp A f g) = CoalgebraArrow.compOperation A f g`.

The algebra analogue is checked by `VerticalAlgebra.ofAlgebra_comp`. No arbitrary replacement lifting operation is used as a composite.

### Cells, pasting, and boundaries

For top `p : a ⟶ b`, bottom `q : c ⟶ d`, left vertical `l : a ⟶ c`, and right vertical `r : b ⟶ d`, the original square is `p ≫ r.hom = l.hom ≫ q`.

- `AlgebraCell` contains an actual arrow morphism, component identifications, and the algebra-map law `R.map square ≫ r.str = l.str ≫ square`. Its `w` already has the original `CommSq` orientation.
- `CoalgebraArrow.Cell.w` is stored in the reverse orientation `l.hom ≫ q = p ≫ r.hom`; its `h` is the coalgebra-map law. Its forgetful cell therefore correctly uses `w.symm`.
- `AlgebraCell.vComp` and `CoalgebraArrow.Cell.vComp` use the genuine reconstructed composites on both vertical boundaries. Horizontal and vertical pastings preserve structure compatibility rather than merely producing a raw commuting square.

The vertical categories have full structured hom-types and the actual reconstructed id/comp. Both double categories have the actual cell types and hId/vId/hComp/vComp operations. Coalgebra cells are proof-only after fixed boundaries; algebra-cell uniqueness is proved by arrow-morphism extensionality. Thus strict laws follow from fixed-boundary cell uniqueness without falsely assuming that morphism types in `C` are subsingletons. The umbrella checks actual unit/interchange equations with `Cell.cast`.

### Original forgetful double functors

The final types are definitionally:

- `CoalgebraArrow.forgetful A : StrictDoubleFunctor (CoalgebraArrow.doubleCategory A) (commutativeSquares C)`;
- `AlgebraicWFS.forgetful A : StrictDoubleFunctor (AlgebraicWFS.doubleCategory A) (commutativeSquares C)`.

Both have identity object and horizontal maps, use `f.hom` on vertical maps, and recover the original `CommSq p l.hom r.hom q` on cells. Their source types are the final actual double categories. `ofUnderlyingSquares` uses the actual source vertical composition in `vHom_comp`; it does not select a replacement category. The generic helper's four map-preservation equations contain the library's genuine boundary casts.

The independent projection `audit/SourceFidelityProjections.lean` compiles all four explicit `map_hId`, `map_vId`, `map_hComp`, and `map_vComp` equations for **both** functors, their original cell formulas, and representative cast laws. The joint umbrella independently exercises these plus `map_cast`, object/horizontal/vertical identity and composition, arbitrary AWFS data, concrete original-square maps, and both concrete horizontal and vertical pastings.

## Quantifier and trust audit

The six printed signatures for the final vertical categories, double categories, and forgetful functors contain only `C`, its existing `Category` instance, `L`, `R`, and `A : AlgebraicWFS L R`. No final export has a `self`, `id_comp`, `comp_id`, `assoc`, or `roundtrip` binder. There is no accessibility, cardinal, local-presentability, extra WFS, or independent Choice premise.

The final audit parsed 25 reports: eight for the main structures and actual vertical pastings, and seventeen for all named concrete Bool witnesses/computation theorems in the final umbrella. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`. No prohibited proof holes/options or new axioms occur in the audited target sources. The concrete Bool witnesses have actual full coalgebra/algebra/cell/pasting types, as their printed definitions confirm.

## Independent rerun evidence

From `.ultramath/smxtrqfn9/m6`, run:

```sh
./replay-audit.sh
```

The script checks the exact source manifest, uses the coordinator-specified pinned `tauceti.py --repo ROOT lake env env` wrapper with warning-as-error and the m6-owned LEAN_PATH overlay, builds in dependency order, rechecks hashes after compilation, and parses every axiom report. It never writes canonical targets. The unchanged canonical `Cloven.lean` dependency is compiled only into the member overlay.

Final result in `logs/independent-replay-run.log`: **19 PASS lines** (16 target source files, two independent audit consumers, and the Cloven dependency). Clean per-module logs are in `logs/independent-replay/clean/`; any failed rerun would be separated under `logs/independent-replay/failed/`. `logs/independent-replay/axiom-summary.txt` records the parsed 8+17 reports. The final source bound is 776 lines; the joint consumer is 395 lines; every file is below 1250 lines. There was at least 43 GiB free disk during final integration.

## Q1–Q5 and resolved review comments

- **Q1 duplicates:** the short/full coalgebra base collision was eliminated by one spine. The initial umbrella omitted all coalgebra-forgetful uses and was corrected. Its exported `boolUnit_not_leftClass_global` merely repeated the existing negative-control theorem; final `2cd90da1…` replaces it with an anonymous `example`. No remaining duplicate public negative-control alias exists.
- **Q2 provenance:** used the supplied primary download and the recovery brief's existing collision audit; no new novelty or literature-coverage claim is made.
- **Q3 premise removal:** `declined` as inapplicable to the structural constructors. The base category and AWFS are the data from which these types are formed, not optional proof hypotheses; removing either changes the declaration's type. All conditional assembly proof inputs are eliminated by proved theorems. The nonidentity `Bool ⟶ PUnit` negative control remains a genuine non-vacuity/incidence check, not a claim that a required type-forming input is optional.
- **Q4 binders:** checked by printed signatures, with no surplus universe, mathematical, or helper-proof premises.
- **Q5 bounds:** actual `wc -l` results are in `logs/final-chain/final-source-lines.txt`; maximum 776 lines.

The early `e6fd…` algebra-wrapper hash in an intermediate board note was stale; the actual successful replay and this report bind `0e69e437…`. D8 was notified that its earlier final replay used umbrella `f500bcf9…` and should adopt the exact corrected `2cd90da1…` audited here.

No unproved converse, arbitrary-lifting equivalence, faithfulness theorem, or additional §2.8 result is claimed beyond the mandated structured categories, strict double categories, forgetful functors, and consumers.
