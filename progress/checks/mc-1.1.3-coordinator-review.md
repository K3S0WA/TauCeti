# MC §1.1.3 coordinator review

## Target and source fidelity

The roadmapped left result is supplied: for three model categories and locally presentable/localized
intermediate homotopy categories, composing the total left derived functors of F and F' is compatible
with composing F⋙F'. Both F and F' preserve cofibrant objects and turn trivial cofibrations between
cofibrant objects into weak equivalences. The new file keeps exactly these four hypotheses; it does
not strengthen one to a Quillen class, to full cofibration preservation, or to a hidden total-derived
existence premise.

`leftDerivedCompCounit` is an actual named natural transformation from
`L₁ ⋙ (LF ⋙ LF')` to `(F ⋙ F') ⋙ L₃`, with normalized app formula
`LF'.map (α.app X) ≫ α'.app (F.obj X)`. The generic theorem handles arbitrary derived pairs and
`isLeftDerivedFunctor_totalLeftDerived_comp_of_preserves` specializes the actual canonical
`totalLeftDerived` functors and `totalLeftDerivedCounit` values. The two HasLeftDerivedFunctor facts
inside the corollary are constructed from Brown and pointwise existence, not admitted as extra
premises. `_hF'_obj` remains explicitly required by the declared source scope, with an honest Q3
`declined` disposition rather than an invented necessity argument. Identity-functor examples use
the original generic hypotheses, not a stronger Quillen-input substitute.

The right supporting generalization uses β : G₁ ⋙ L₂ ⟶ L₁ ⋙ RG and
β' : G₂ ⋙ L₃ ⟶ L₂ ⋙ RG' and produces `(G₁ ⋙ G₂) ⋙ L₃ ⟶ L₁ ⋙ (RG ⋙ RG')`. Its
normalized component is therefore `β'.app (G₁.obj X) ≫ RG'.map (β.app X)`, which is both
type-correct and direction-correct for these units. An earlier coordinator schematic expectation
`RG'.map (β.app X) ≫ β'.app (G₁.obj X)` was wrong: the latter expression reverses the composable
edges. The earlier informal `G₁ ⋙ L₁`/`G₂ ⋙ L₂` binder labels were also not valid with these
indices. The actual implementation, not that informal wording, is the theorem being checked.
This is a coordinator specification error fixed by auditing actual types, not a weakened proof
target or an alternative composite. Canonical corollaries use actual totalRightDerived/Unit values
and compute both existence instances in the result. `_hG₂obj` is also retained with `declined`,
rather than dropped because it is unused in this stronger existence statement. No conclusion of
the supporting dual is used alone to certify the required left roadmap theorem.

These comparisons to README §1.1.3, the actual F/G functor types and the public signatures are a
coordinator source-fidelity check. No fresh independent semantic audit is claimed from the aborted
extra semantic launch: that returned eight slots rather than the expected two and was stopped before
using any results. Source correspondence and compilation are reported separately below.

## Candidate replay and commits

Exact candidates were checked at hashes `fdab4fd7...` (before the attribute-only correction) and
`4c0d112189...` (right). Independent coordinator replay of each direct source, focused 1,942-job
build, ordinary-import consumer, and exact signature/#print axiom report passed. Canonical replay
then bundled all declarations in one receipt; no principal declaration needs other than `propext`,
`Classical.choice`, or `Quot.sound`.

Left canonical commit: `9a3dd4c2173839c5fc9fbf4a6038f1a3dc3c0785`.
Right canonical commit: `2a7dcbf1c8cf1c6f214cfd344e0e7d6fbda2d7cf`.
Canonical replay tested ordinary public-import component calculations and both generic and
canonical-total results, including the genuine original cofibrant/fibrant hypotheses. The receipt
uses the real Brown dependency and excludes Quillen, which is not required by this generic input.
The original `LeftDerived`/`RightDerived` modules are not necessary transitive imports here.

A first isolated verifier at `b60e4c6e095ab52292ad4140763b16fe57d30c12` passed both caches,
build/test, and 18 declaration checks with zero violations, including the generic `IsLeft...comp`
and `IsRight...comp` hypotheses. It failed scoped Lint on an automatically generated
`leftDerivedCompCounit_app_assoc` simplification rule. That failed receipt is kept in
`mc-1.1.3-lint-failed-receipt.json`, its [lint log](mc-1.1.3-lint-failed.log), and
[full failed output](mc-1.1.3-lint-failed-verify.log).

The correction in canonical commit `2583e84ca969675c8fbeda24e57e6fdcaa98459d` removes exactly the
`@[reassoc (attr := simp)]` attribute, not any equality, hypothesis, data or proof step. The new
left hash is `5aadcd661d41fc80dde8ecdc76b6fb72fd3aadc96fdffc064f74504a585190e7`; the original
component lemma remains useful through named use and proves the same formula in ordinary consumers.
No linter exception or `set_option` was introduced.

A subsequent scope guard expected the pre-corrected total 536 rather than the actual 535, and stopped
before invoking any verifier. That is a metadata error, not a third proof failure. The final exact
numstat is 144 Brown + 189 new-left + 202 new-right = **535 additions**. Corrected faster source
repricing did not cause another inaccurate guard to be treated as a Lean failure.

## Passing receipt and scope

The [passing receipt](mc-1.1.3-receipt.json), [verifier log](mc-1.1.3-verify.log), and
[coordinator replay](mc-1.1.3-replay.log) certify the isolated commit
`24ed7de55e427e98476c3ba749bcf00c660d66a9` against base
`1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`. It has exactly the real three-module dependency
closure and **535 additions**, and every full path agrees with the current canonical source commits.
The receipt has `ok:true`, `complete:true`, `dirty:false`, and all six steps passing at Lean 4.37.0
and Mathlib `b19a33db3379...`. Precheck, both caches, build (46s), test (39s) and lint (199s) pass.
Seventeen compiled declarations have zero axiom violations; local-sources and the 74,480-entry
module-system check pass. The reduction from 18 to 17 is the deleted redundant generated
simplification lemma, not removal of a mathematical declaration.

This is local scoped verification at those exact hashes and pins, not external CI or upstream review.
There is no pull request and no modification to any older immutable listed branch. Copying this
isolated artifact into `pr/`-shaped worktrees did not alter any listed branch pointer.
