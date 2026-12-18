# MC §1.1.2 coordinator review

## Completion topology

The left/cofibrant and right/fibrant halves were proved, but their only accepted swarm result is
the corrected right candidate. The left member's exact three public theorems compiled on
independent replay, but its claim was rejected because it rebuilt the same Brown-to-Derives
fact in each proof; it could not resume after budget exhaustion. The coordinator then performed
the mechanical consolidation into a documented private helper, retaining all three exported
left statements and examples. It is not counted as an accepted second swarm solution or a second
full proof run. The full four-module scoped verifier now covers both halves and their actual
dependencies.

## Left/cofibrant results and consolidation

`LeftDerived.lean` (140 lines, source hash
`eea4ea50b15eb1670af3905015c63826bcbbcc1b57788caf7791a36592d76c3e`) proves the exact
Suggested signatures `hasLeftDerivedFunctor_of_isLeftQuillen`,
`isLeftDerivedFunctor_iff_isIso_app_of_isCofibrant`, and
`isLeftDerivedFunctor_comp_of_isLeftQuillen`. The private
`derives_comp_of_isLeftQuillen` is the sole construction of the Brown derivability fact. It
supplies actual restricted left-Quillen trivial-cofibration preservation via the existing
`map_trivialCofibration` and membership bridge. Existence applies actual pointwise-to-total
construction; the characterization installs the Prop-class inputs and uses the actual cofibrant
object wrappers, not a generic underlying-object assumption. Postcomposition has the source
counit `(Functor.associator LC LF G).inv ≫ Functor.whiskerRight α G`, via the existing generic
`Derives.isLeftDerivedFunctor_comp` rather than a duplicated general postcomposition proof.
No derived adjunction, later target or weaker pointwise-only result is advertised.

The original reviewed m1 statement/binder span was preserved byte-for-byte in the coordinator
refactor. Its source build, all-three-arity public import consumer and identity/canonical-Q
example, and exact signature/axiom checks were rerun after the refactor and repeated after
canonical integration. Left target commit: `7a02a0710c6329576d72019154ec13e1d3c121a1`.

## Right/fibrant results and accepted member correction

The initial right candidate at 105 lines was rejected for the analogous duplication despite all
statements and compilation succeeding. Its resubmitted 108-line version has one documented
private `fibrantObject_derives_comp_of_isRightQuillen` lemma and exactly three uses. Source SHA:
`f7f3714e55a4aed30221341e62029e8cc1c85b429982a4f01483fdc62df8e000`. This revised m2
candidate is the accepted result of `smxtjc31z`.

It proves real total `HasRightDerivedFunctor`, the unit-direction
`β : G ⋙ LC ⟶ LD ⋙ RG` characterization on fibrant objects, and absolute postcomposition with
`Functor.whiskerRight β H ≫ (Functor.associator LD RG H).hom`, not the left inverse associator.
The helper transports genuine `IsRightQuillen.map_trivialFibration`; no global synthesized
preservation instance is invented. The identity right-Quillen fields are built explicitly and
applied to canonical Q in the ordinary-import consumer. The coordinator independently reran
final direct source, focused build (2156 jobs), full-arities consumer and exact signature/axiom
outputs. Right target commit: `4c25b118a5a8a0d214b6c50319e401dc3ff0b694`.
The exact canonical replay output for both halves is in [the replay log](mc-1.1.2-replay.log).

## Dependency closure and complete verification

The generic `TauCeti/CategoryTheory/Localization/DerivabilityStructure/Derives.lean` is already in
upstream `1d6a8ac64b...`; it is not silently added as a new helper. Brown and Quillen are genuine
programme dependencies missing upstream. The isolated scope therefore has exactly four files:
Brown (144 additions), LeftDerived (140), Quillen (387), RightDerived (108), **779 additions**.
This is a dependency-closed scope with no dropped proof or example.

The [complete receipt](mc-1.1.2-receipt.json) and [verifier log](mc-1.1.2-verify.log), parsed from
the actual verification output's cache path, have head
`72c3f5662cc7f0daf56faa01c7feb336b7a75a40` against upstream base
`1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`. All six steps pass at the fixed Lean 4.37.0/Mathlib
pins, and `ok:true`, `complete:true`, `dirty:false`. Local axioms cover 64 declarations
(52 Quillen, four LeftDerived, four RightDerived, four Brown) with zero violations; all 74,481
module-system declarations opt in. A direct Git comparison confirms the exact same four source
paths at canonical right target HEAD and the verifier head. These are scoped local tests, not
external CI or upstream acceptance.

The current verifier invocation completed in the foreground rather than the repeatedly intended
background scheduling, an explicitly recorded configuration mistake. Its actual full output and
successful exit/status were read and validated; no job id is claimed.

## Accepted independent semantics

The corrected run `smxtk7f5c` ended solved with both reports accepted. [The left
report](mc-1.1.2-interpretation-left.md) independently reconstructs all three exact Suggested left
statements, their actual total/pointwise distinction, the sole Brown bridge, object wrapper beta
conversions and inverse-associator counit. Its initial test error omitted a required existence instance
in the example only; its final public API exposes totalLeftDerived/Counit correctly. [The right
report](mc-1.1.2-interpretation-right.md) independently reconstructs real total right existence,
correct unit/fibrant directions and the genuine generic absolutely derived right postcomposition
theorem. It does not confuse this with an adjoint-restricted Mathlib postcomposition instance, and
honestly keeps its identity/Q examples outside the canonical module.

Both reports keep No-new-adjoint hypothesis/no extra model-category premise, source universe
independence and honest Q2/Q3 limits. All private common-helper declarations are used and none is a
prohibited public alias. These semantic checks are distinct from the complete canonical scoped receipt.
