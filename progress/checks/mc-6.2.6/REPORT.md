# MC §6.2.6 implementation report

## Result

Implemented the functor tensor product and its left-Quillen theorem at exact committed HEAD
`7a2d5384fad2206cd77eb8a66eee2391487411ab` on branch `mc/functor-tensor`, based on
`42bc9abaeb9a58d7a92ad2c1a71b0890caed0832`. The working tree is clean. The target diff is three
`TauCeti/` files, **+849 / −5**. Commit author is the required
`K3S0WA <40498367+K3S0WA@users.noreply.github.com>`.

For `f : i ⟶ j`, the construction uses the coend of
`K(i,j) = (F.obj (X.obj i)).obj (Y.obj j)` and the cowedge equation
`(K.map f.op).app i ≫ ι i = (K.obj (op j)).map f ≫ ι j`.
The main theorem places the accessible projective structure on `Dᵒᵖ ⥤ C₁` and the accessible
injective structure on `D ⥤ C₂`. `adjG` supplies one fixed-variable left adjoint; `adjH` supplies
the other and is used in all three pushout-product lifting tests.

## Changed files

* `TauCeti/CategoryTheory/Limits/Shapes/Coend/Tensor.lean`: named coend diagram/tensor,
  universal-property and map API, initial coends, direct pointwise homs, general coend/nat-trans
  equivalences, both parametrized adjunctions and hom formulas, evaluated corners, and generic
  levelwise lifting.
* `TauCeti/AlgebraicTopology/ModelCategory/QuillenBifunctor.lean`: explicit flip theorem and three
  general right-transpose class lemmas. Five lines also repair pre-existing uses of nonexistent
  `IsLeftQuillen.of` and `IsLeftQuillen.map_trivialCofibration`, confirmed by an external replay of
  the exact base file.
* `TauCeti/AlgebraicTopology/ModelCategory/FunctorTensor.lean`:
  `isLeftQuillenBifunctor_coendTensor` with exactly small `D`, accessible `C₁` and `C₂`, and
  `HasColimitsOfSize C₃`. No accessibility of `C₃`, monoidal structure, or cofibrant generation is
  assumed.

## Ordinary consumers

* `FiniteConsumer.lean` uses `D = Fin 2`, checks the descendant equation, all four public hom
  formulas, and the main left-Quillen theorem.
* `EmptyConsumer.lean` uses `D = PEmpty.{1}`, proves the empty tensor initial with
  `isInitialCoend`, checks coend and initial-object hom extensionality, and applies the main theorem.

Both use the public empty-generator model on `Type 0`, the existing `constantInitial` bifunctor,
and concrete constant-terminal parametrized adjoints obtained from initial/terminal hom
uniqueness. Both replay with `-DwarningAsError=true` (`final-consumers.log`).

## Verification

All Lean/Lake commands used the required wrapper and `TMPDIR=$R/.scratch`. Disk before builds: 38
GiB free (`disk.log`).

| Check | Exact command/scope | Result/log |
|---|---|---|
| Focused build | `lake build Tensor QuillenBifunctor FunctorTensor QuillenBifunctorConsumer --wfail` | 3406 jobs, pass; `final-build.log` |
| Changed source replay | `lake env lean <each changed file> -DwarningAsError=true` | all three pass; `final-replay.log` |
| External consumers | `lake env lean <Finite/EmptyConsumer> -DwarningAsError=true` | both pass; `final-consumers.log` |
| Scoped lint | `lake lint -- --base 42bc9abaeb9a58d7a92ad2c1a71b0890caed0832` | 3 modules, 150 declarations, 18 doc checks, 13 environment linters, pass; `final-lint.log` |
| Native LocalAxioms | cached native checker on `modules.txt` and the three build artifacts | 151 declarations, 0 violations; `final-native-axioms.log` |
| Module system | `lake env lean --run ModuleSystemFocused.lean` | all 3 changed artifacts have `isModule = true`; `final-module-system.log` |
| Public signatures/axioms | ordinary-import `PublicAudit.lean` | 56 reports, only `propext`, `Classical.choice`, `Quot.sound`; `final-public-axioms.log` |
| Line lengths | TauCetiTools `long_lines.py` on changed sources and both consumers | pass; `final-long-lines.log` |
| Declaration spans | `review.py` plus explicit span count in `QUALITY.md` | all ≤50 lines, no long local steps; `review-candidate-3.log` |
| Whitespace | `git diff --check <base>..HEAD` | pass; `final-diff-check.log` |
| Candidate inventory | `review.py 7a2d5384fad… <base>` with all repository variables | nonempty expected 3-file inventory; `review-candidate-3.log` |

The actual pre-existing direct importer set after the import changes was
`TauCeti.AlgebraicTopology.ModelCategory.QuillenBifunctorConsumer`; it was built with the three
changed modules. `FunctorTensor.lean` is the new direct importer of the other two modules. No
other direct importer was found by the repository import search.

## Review and quality

`REVIEW-DISPOSITIONS.md` records all three candidate rounds and every remaining script lead.
`SELF-REVIEW.md` records the full per-criterion review. `QUALITY.md` gives Q1–Q5 for all 61 new or
changed declarations. `reuse-candidate.log` supplements the initial reuse/open-PR search with all
new declarations and substantial proof steps. Q3 is explicitly `declined` for adjunction,
model-class, and global-pullback weakenings where no valid counterexample was constructed.

## Limitations

`lake test -- --base …` passed its changed-module native axiom audit, then ran an unscoped
module-system audit and failed on missing `.olean` artifacts elsewhere in the library
(`test-candidate-1.log`). No full-library build or verifier was run, as required. The focused
module-system audit of the three changed artifacts passes. No push, PR, issue, comment, or
publication was performed. There are no other unverified implementation claims.
