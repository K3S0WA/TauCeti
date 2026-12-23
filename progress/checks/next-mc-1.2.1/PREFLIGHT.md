# ModelCategories §1.2.1 preflight — independence of the model structure

Canonical `ModelCategoryTheory/ModelCategories/README.md:129–140`, fetched at roadmap commit
`3447151dfdd449edaeffc55114ed3048dfce6f99`, requires for two terms `MC MC' : ModelCategory C`
with equal weak equivalences and `F : C ⥤ E` satisfying Brown's §1.1.1 hypothesis:

1. a left derived pair `(LF, α)` of `F ⋙ L_E` computed with `MC` is also a left derived pair for
   the weak equivalences of `MC'`;
2. when `F` satisfies the hypothesis for both structures, two such derived pairs agree by a unique
   natural isomorphism **compatible with their counits**;
3. both derived counits are invertible at every object cofibrant under **either** structure.

The proof route explicitly says that `IsLeftDerivedFunctor` mentions only the weak equivalences and
uses uniqueness of right Kan extensions. The target is README-only: there is no corresponding open
`Suggested.lean` signature, so the failed `@131` selector is not completion evidence. Do not replace
the result with a mere `LF ≅ LF'`, an existential isomorphism without uniqueness/counit compatibility,
or an iso check only on cofibrant objects for one structure. Do not strengthen Brown's hypothesis to
`IsLeftQuillen F`; the source allows any `F` sending trivial cofibrations between cofibrant objects
into `W_E`, with `W_E` containing identities and satisfying two-out-of-three.

Available accepted dependencies are Brown's `CofibrantObject.localizerMorphism_derives_comp`, the
`LocalizerMorphism.Derives` pointwise/cofibrant criteria, and Mathlib's
`Functor.leftDerivedUnique`/right-Kan-extension uniqueness API. Model structures are explicit terms;
the weak-equivalence equality must not erase their distinct cofibrant predicates.

Current integrated base is `74ac7c0b6028f730c02c5a0bb15e23dcabb85ea6`, containing upstream
`5bfb6b7ff5fb7804c4e02463a0f4598899a7fdb2` and accepted local MC §1.1.1–1.1.2 results.
Lean is 4.38.0-rc2 and Mathlib is `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
Local declaration scans found no model-structure-independence theorem.

Fresh primary API evidence under `api/` found:

- zero open PRs for `leftDerivedUnique` or `IsLeftDerivedFunctor` + `ModelCategory`;
- one broad derived/model-structure PR, #64598, whose body targets DerivedModuleAlgebra derived
  tensor products and whose 30 files do not touch ModelCategories;
- no model-structure-independence Intention;
- own #7256 is the only ModelCategoryTheory Intention, assigned to K3S0WA, and its body explicitly
  lists Part ModelCategories §1.2.1. This is ownership confirmation, not a collision.

No external write was made. Allocated with shared rc2 packages and no full-cache setup:

- Direction A: `pr/model-structure-independence`, `../verify-model-structure-independence`:
  direct weak-equivalence transport, `Functor.leftDerivedUnique`, and Brown/Derives criteria
  separately under each model structure;
- Direction B: `al/model-structure-independence`, `../verify-model-structure-independence-alt`:
  a generic right-Kan-extension/`leftDerived_ext` uniqueness argument rather than invoking
  `leftDerivedUnique`, then the same required model-specific cofibrant criteria.

Both must expose all three conclusions and compile an ordinary-import consumer applying them to a
concrete model category with `MC = MC'` and actual canonical derived pairs, not merely `#check` or
variables standing in for a non-vacuity witness. Changed files stay under `TauCeti/`; run the named
build, actual `long_lines.py`, exact-base scoped lint, native axiom checker and principal axiom
reports. No full verifier, push, PR, issue or comment is authorized in the run. Disk after allocation
is 53 GiB free; the 15/10 GiB small-build start/floor rules apply.
