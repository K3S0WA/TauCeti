# MC §6.1.1 preflight — products of model categories

- **Target.** For a family `C : I → Type u` with a model category on every component, construct the
  model category on `∀ i, C i` whose cofibrations, fibrations and weak equivalences are the
  componentwise `MorphismProperty.pi` classes. For `[Small.{w} I]` and components satisfying the
  canonical `IsAccessibleModel.{w}`, prove `IsAccessibleModel.{w} (∀ i, C i)`.
- **Named API.** Provide a named model-structure construction (an instance or instance-reducible
  definition as appropriate) and public equalities identifying all three classes, not merely an
  existential `∃ M : ModelCategory ...`. Include the trivial-class consequences where useful.
  Preserve the canonical §4.1.1 `IsAccessibleModel`; do not define a parallel accessibility class.
- **Existing prerequisites.** Use `MorphismProperty.piFactorizationData`,
  `isWeakFactorizationSystem_pi_of_piFactorizationData` and `isAccessibleWFS_pi` from
  `TauCeti/CategoryTheory/MorphismProperty/Accessible/Pi.lean`, plus `ModelCategory.mk'`, pointwise
  finite limits/colimits and `IsAccessibleModel.of_isAccessibleWFS`. Do not duplicate the WFS
  product construction. TauCeti#66093 is an open public implementation of that prerequisite;
  any publication remains unstacked and waits for the actual prerequisite to land upstream.
- **Direction A.** In `../verify-transfinite-projective` on `pr/model-category-products`, install
  the three componentwise category-with-class structures and use `ModelCategory.mk'` with the two
  existing product WFS results. Prove componentwise two-out-of-three, identify the classes, then
  derive accessibility through the two `isAccessibleWFS_pi` results and
  `IsAccessibleModel.of_isAccessibleWFS`.
- **Direction B.** In `../verify-transfinite-projective-alt` on `al/model-category-products`,
  independently construct the original CM1–CM5 `ModelCategory` fields directly: pointwise finite
  limits/colimits, two-out-of-three and retract stability, componentwise lifting, and factorization
  through `piFactorizationData`. Derive the accessible structure directly from explicit product
  factorization data and local presentability, without calling A's `mk'` or WFS-packaging route.
- **Consumers.** Ordinary-import consumers must check the named model structure, all three
  componentwise class equalities and the accessible-product theorem. Include a nonempty `Fin 2`
  family of `Type w` using the public `AccessibleModelConsumer.typeModelCategory`, with a concrete
  nonidentity map and an accessible-model witness. An empty-family check is optional and cannot
  replace the nonempty witness. No anonymous examples.
- **Limits.** Files below 1,250 lines, declarations at most 50 conservative lines, total below
  3,000. No `sorry`, new axioms, `native_decide`, metaprogramming, `set_option`, or edits outside
  `TauCeti/`. Use small helper lemmas instead of duplicating the same argument.
- **Ownership/readiness.** Canonical roadmap `2301c1f8cd05c1bf9fef1d89bfe6b9055fe5f007`,
  `ModelCategoryTheory/ModelCategories/README.md` §6.1.1, preserves the statement and Needs;
  `Suggested.lean` fixes no product signature. Exact open-PR searches for product model categories
  and accessible-model products returned zero with `incomplete_results=false`. A broader
  `ModelCategory pi` search found only #66093 (the WFS prerequisite above) and unrelated #66336.
  Intention search found only our #7256, whose body explicitly lists ModelCategories §6.1.1.
  Newest fetched upstream `5d07c806703200990c3b7c9d464524d2cb4528f6` has no product model
  module or declaration. ReedyCategories #8241 and TauCetiRoadmap #285 remain excluded.
- **Allocated base.** Both worktrees are clean at
  `d410f13a2af3de4de245090da163127f7a2a03c4`. Lean 4.38.0-rc2, Mathlib
  `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, 16 GiB free. Accepted §4.1.2 A/B heads and the
  integrated head are in the verified safety bundle before this allocation.
- **Checks.** Exact commit/hashes, named builds, warning-fatal replays, actual `long_lines.py`,
  exact-base lint, native LocalAxioms, focused isModule, declaration spans and ordinary-import
  signature/axiom checks. Use `tauceti.py --repo ABSOLUTE_WORKTREE` and absolute consumer paths.
  Check `df` before every build/replay: 15 GiB to start and never below 10 GiB. No full verifier,
  push, PR, issue or comment.
