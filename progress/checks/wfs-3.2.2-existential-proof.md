# WFS §3.2.2 — existential-constructor candidate

## Outcome and files

The complete candidate is
`overlay/TauCeti/CategoryTheory/MorphismProperty/Accessible.lean`.
`Accessible.patch` is the 50-line minimal diff against the unchanged programme-base file.
It adds exactly two public imports and two public theorems; no supporting source file changes.

The generic proof uses the assigned existential constructor:

```lean
theorem isAccessibleWFS_of_isSmall [IsLocallyPresentable.{w} C] (I : MorphismProperty C)
    [I.IsSmall.{w}] : IsAccessibleWFS.{w} I.rlp.llp I.rlp := by
  let _ : HasSmallObjectArgument.{w} I :=
    hasSmallObjectArgument_of_isLocallyPresentable I
  exact IsAccessibleWFS.mk inferInstance
    (isWeakFactorizationSystem_of_hasSmallObjectArgument I)
    (exists_llp_rlpFactorizationData_isAccessibleZ I)
```

The named public non-vacuity corollary is
`isAccessibleWFS_emptyToUnitMorphismProperty`, with result

```lean
IsAccessibleWFS.{w} emptyToUnitMorphismProperty.{w}.rlp.llp
  emptyToUnitMorphismProperty.{w}.rlp
```

It has no premises beyond its universe parameter. Its proof-local smallness instance is the
existing named declaration `emptyToUnitMorphismProperty_isSmall.{w}`. That declaration is
exported, but its `local instance` registration is not exported, as confirmed in
`logs/InspectLocalInstances.log`. Installing it with `let _` therefore reuses exactly the
accepted proof data without adding a global instance or relying on a synthesis workaround.

## Q1 — source alignment and duplication

The local primary sources were checked directly: README lines 188–200 state §3.2.1–§3.2.2,
and Suggested.lean lines 42–43 give exactly the binder order and conclusion used above.
The existing accepted definition has precisely the three clauses of §3.2.1:

1. `IsLocallyPresentable.{w} C`;
2. `IsWeakFactorizationSystem L R`;
3. `∃ F : FunctorialFactorizationData L R, F.Z.IsAccessible.{w}`.

The result uses the generated classes `I.rlp.llp` and `I.rlp`, not `I` or an rlp-only class.
There is no factorization parameter, cardinal parameter/equality, AWFS structure, endofunctor
identification, or relocated assumption.

At coordinator main `29f3df25f8ea30b06c34d3f8eeb97136f1b83b55`, `git grep` found no
`IsAccessibleWFS`, `isAccessibleWFS`, or `isAccessibleWFS_of_isSmall` declaration. The accessible
file itself is introduced on the programme base, whose checked HEAD is
`b0a1546d74e811fc1ba7b1a5678e1a7f89491236`. A separate search of canonical `TauCeti/`
on that base found neither new theorem name. Thus this is not a duplicate on either revision.

## Q2 — construction and API audit

Neither proposed small-object import (nor its Tau Ceti dependencies) imports
`MorphismProperty.Accessible`; a global Tau Ceti import search found no reverse import, so the
proposed import change creates no cycle.

The weak factorization proof and middle-functor accessibility are separate constructor inputs.
`isWeakFactorizationSystem_of_hasSmallObjectArgument I` supplies only the WFS clause. The local
`let` derives its `HasSmallObjectArgument` premise from the two hypotheses already in the target;
it is not a new premise or global instance.

`exists_llp_rlpFactorizationData_isAccessibleZ` is itself the explicit pair

```lean
⟨llpRlpFactorizationData I, llp_rlpFactorizationData_Z_isAccessible I⟩
```

in the accepted source. Hence the short existential proof has an actual named factorization
witness before it, and creates no new hidden choice/data object. The accessibility predicate is
on the actual `F.Z` field (see the fully applied signatures in `Checks.log`), not on `lFun`,
`rFun`, or either factor endofunctor.

The top-level theorem uses only `I.IsSmall.{w}`; it does not identify a regular cardinal with
`I.smallObjectκ`. Regular-cardinal choice, uniform endpoint-presentability, and their separation
from `I.smallObjectκ` remain inside the existing accepted accessibility theorem. No such
structural premise leaks into the new statement.

The concrete generator is a non-empty singleton `ofHoms` family indexed by `PUnit`, consisting
of the unique map `PEmpty ⟶ PUnit`. The empty type is the map's source, not an empty generating
morphism class. The ordinary-import `Checks.lean` proves the concrete result with no `import all`.

## Q3 — non-small generator counterexample: declined

No counterexample for arbitrary non-small `I` is asserted. Constructing one requires an
independent locally presentable category with a non-accessible generated orthogonality/
injectivity class; failure of `I.IsSmall` alone does not supply non-accessibility, and no such
non-accessibility theorem exists in the APIs used here. Accordingly, this audit does not claim
that smallness is logically necessary in an optimal converse. It is necessary for this proof:
both the small-object-argument theorem and accessible-middle-functor theorem explicitly consume
it.

Local presentability is not optional for the exact result: it is the first conjunct of
`IsAccessibleWFS`. For example, a non-locally-presentable category cannot satisfy the conclusion
regardless of the generated WFS. Adding a different premise or changing that definition would
change §3.2.1, so neither was done.

## Q4 — binder and hypothesis audit

The focused `#check @isAccessibleWFS_of_isSmall` output in `Checks.log` has only:

- `{C : Type u}` and `[Category.{v} C]`;
- `[IsLocallyPresentable.{w} C]`;
- `(I : MorphismProperty C)` and `[I.IsSmall.{w}]`.

It has exactly result `IsAccessibleWFS.{w} I.rlp.llp I.rlp`. The fully printed declaration shows
universe parameters `{w, v, u}`. No regularity fact, endpoint-presentability family, factorization,
cardinal-uniformity, or AWFS binder is inferred from use.

`#print isAccessibleWFS_emptyToUnitMorphismProperty` shows exactly universe parameter `{w}` and
no term premises. Its named proof-local smallness instance and the generic theorem's existing
category/local-presentability instances for `Type w` are sufficient. The two supporting existential
and named-data signatures are also printed in `Checks.log` and have only the expected premises.

## Q5 — style and focused verification

The generic declaration/proof is seven lines (108–114); the concrete declaration/proof is seven
lines including its explanatory comment (119–125). Both have mathematical public docstrings.
The module and `public import` headers are standard; there is no roadmap-process docstring.
Every candidate line is at most 100 columns. No definition or data object is added, so no new
intro/elimination API is required. There is no `sorry`, `admit`, new axiom, `native_decide`,
`set_option`, `unsafe`, compatibility alias, meta code, `HEq`, `erw`, or `eqToHom` in the
candidate. The only `axioms` matches in `Checks.lean` are the requested print commands.

`Checks.lean` imports only `TauCeti.CategoryTheory.MorphismProperty.Accessible` from the overlay.
It typechecks an ordinary downstream use of the concrete theorem. Actual axiom output:

```text
'CategoryTheory.MorphismProperty.isAccessibleWFS_of_isSmall' depends on axioms: [propext, Classical.choice, Quot.sound]
'CategoryTheory.MorphismProperty.isAccessibleWFS_emptyToUnitMorphismProperty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The full copied candidate compiled with
exit status 0; `logs/Accessible.candidate.localProof.build.log` is its empty success log.
`Checks.lean` also compiled with exit status 0 and produced `Checks.log`. A final repeated run,
including `git apply --check Accessible.patch`, candidate elaboration, and all downstream checks,
is recorded with three PASS markers in `logs/final-consistency.log`.

All Lean invocations used the pinned Tau Ceti wrapper at the pinned `v4.37.0` toolchain. Since
the new dependencies had no cached `.olean`, only four unchanged Tau Ceti dependencies and the
candidate were compiled into the member overlay. Their source copies were checked byte-identical
with `cmp`. The commands used `lake env env LEAN_PATH=<overlay>:<pinned-paths> lean`, never bare
system Lean. No `lake build`, full check, test, lint, cache refresh, or full-import session was
run. This is a focused receipt, not a full-project passing receipt. No canonical file changed;
47 GiB remained free at the final audit.

## Failure history

- `ProbeExpectedCore.log`: the supplied short core failed at the WFS argument with
  `failed to synthesize instance ... I.HasSmallObjectArgument`. The proof-local `let` fixes this
  without a new hypothesis.
- `logs/Accessible.candidate.build.log`: cross-module
  `unfold emptyToUnitMorphismProperty` failed because its definition is not exposed.
- `logs/Accessible.candidate.inferInstance.build.log`: direct `infer_instance` also failed.
- `logs/ProbeSmallness.log`: an explicit `isSmall_ofHoms` term worked only in a legacy-mode probe.
  `logs/ProbeSmallnessModule.log` and
  `logs/Accessible.candidate.explicitOfHoms.build.log` preserve its failure in the real `module`
  setting, including opacity/universe diagnostics. That non-candidate route was rejected.
- `logs/InspectLocalInstances.log` then established that the existing named proof is exported
  even though its instance registration is local. The final `let _` uses that public declaration
  directly and compiles.

The first default-cache import also reported missing `.olean` files for the new small-object
modules. This was an environment/order failure, not a proof result; the member-local overlay
avoided canonical build outputs and unrelated module compilation.
