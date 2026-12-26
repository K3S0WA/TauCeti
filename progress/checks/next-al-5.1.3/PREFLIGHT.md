# AL §5.1.3 preflight and launch specification

## Exact target and supplier state

Roadmap `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md` §5.1.3: all six
forgetful functors are faithful, conservative isofibrations; coalgebra-side forgetful functors
create the colimits that exist in the base, and algebra-side forgetful functors create the limits
(GKR, proof of Lemma 2.11, p. 7).

Use integrated AL §3.2.2 head `5c005618f7316a2c7386a3b654613db259a6def4`, which contains
isofibrations for all six forgetful functors, strict-pullback base change, and the strict/pseudo
equivalence. Do not reprove any isofibration or strict-pullback result. This is local work on
unmerged suppliers, not a stacked PR.

Existing pinned APIs checked before allocation:

- `Endofunctor.Algebra.forget_reflects_iso`, `forget_faithful`, and coalgebra counterparts.
- `Monad.forget_reflects_iso`, `forget_faithful`, `forgetCreatesLimits`, and Comonad duals.
- `Monad.forgetCreatesLimits` (all base limits); Comonad creation of base colimits.
- The new pointed/copointed isofibration instances from AL §3.2.1.

The genuinely new work is therefore:

1. **Algebra side:** `Endofunctor.Algebra` and `PointedEndofunctor.Algebra` create all base
   limits, and the pointed forgetful functor is faithful and reflects isomorphisms. Worktree
   `verify-al-isofibrations`, new branch `al/algebra-forgetful-limits`. Use a canonical new file
   `TauCeti/CategoryTheory/Endofunctor/Algebra/Limits.lean` (and only that file unless a canonical
   missing API elsewhere is essential).
2. **Coalgebra side:** `Endofunctor.Coalgebra` and `CopointedEndofunctor.Coalgebra` create all base
   colimits, and the copointed forgetful functor is faithful and reflects isomorphisms. Worktree
   `verify-pointed-isofibrations`, new branch `al/coalgebra-forgetful-colimits`. Use a canonical new
   file `TauCeti/CategoryTheory/Endofunctor/Coalgebra/Limits.lean` (and only that file unless a
   canonical missing API elsewhere is essential).

For pointed algebras, construct the limit cone on the underlying objects: `R.map` and each algebra
structure induce a map `R X ⟶ X`, and naturality of `η` plus each original unit law proves the
pointed unit law. For copointed coalgebras, dualize with a colimit-induced map `X ⟶ L X` and
counit naturality. Underlying endofunctor algebras/coalgebras need no preservation hypothesis:
limits/colimits are constructed using the limit/colimit universal property itself, not an assumed
`R`/`L` colimit/limit preservation instance. Use `Hom.ext`/an appropriate `isoMk` for faithful and
conservative results. Do not add parallel category structures or weaken `CreatesLimitsOfSize` /
`CreatesColimitsOfSize` to preservation.

Each direction commits and reports exact head/files/checks. Coordinator independently verifies,
integrates both modules on `integrated/al-isofibration-suppliers`, and reruns the combined gate.
Consumers must cover all six faithful/conservative/isofibration instances, infer the new creation
instances and the existing Monad/Comonad creation instances, and check at least one genuine
finite-limit and finite-colimit witness in an ordinary category such as `Type 0` or `Cat`.

## Q1–Q5 and constraints

- Q1/Q2: distinguish the existing standard instances from the genuinely new pointed and underlying
  endofunctor creation instances; search exact names on main and open PRs at acceptance. No wrapper
  that merely restates an existing class constructor or field.
- Q3: no preservation hypothesis may be added to the underlying endofunctor constructions. Any
  retained logical premise not backed by a counterexample must be marked declined. Faithfulness,
  conservativity and isofibrancy remain separate claims.
- Q4: preserve category universes and avoid section-variable leakage. Use ordinary imports, not
  `import all`, to expose public creation APIs.
- Q5: declaration spans <=50, source lines <=100, each new file <1250.

No MC §4.2.3, Reedy, collars, gluing, push, PR, issue, comment, supplier/immutable-ref edit, sorry,
new axiom, native_decide, set_option, library Consumer/Checks/Examples or anonymous example. Use
the pinned wrapper with absolute worktree and consumer paths; existing pinned packages are linked.
Require exact-head changed-module `--wfail` build, every changed-source warning-fatal replay,
exact-base lint, native LocalAxioms, ordinary-import consumers and principal standard-only axiom
reports. Disk >=15 GiB before every build/replay and never below 10; one build per worktree and a
proper background job or explicit long timeout. Read progress/RULES.md and the recurring rules in
`next-al-3.2.1/LAUNCH.md` before editing. Launch only with `members=2`, `member_steps=400`,
`minutes=720`, `moonshotai/kimi-k3.1-pro`, maximum reasoning. No full verifier, external CI or
public action is claimed by this preflight.
