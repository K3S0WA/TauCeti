# Failed checks and repairs

No mathematical formulation of either equifier failed, and no target statement was changed.
These were localized Lean API/elaboration failures in the examples.

1. `Equifier.draft.path-error.log`: the first invocation used a path relative to
   the member directory, while the contribution wrapper runs Lake from the
   repository root. Reissued with the explicit `.ultramath/...` path.
2. `Equifier.draft.naturality-default-error.log`: the default `cat_disch`
   search did not prove naturality of the structure-map transformation. Its
   remaining goal was exactly the algebra morphism compatibility equation.
   Supplying `f.h` was the mathematical repair, not a new hypothesis.
3. `Equifier.draft.naturality-field-error.log`: `fun f ↦ f.h` bound the first
   implicit object rather than the morphism. The field was written
   `fun _ _ f ↦ f.h`, after which the entire `sorry` outline elaborated with
   only the expected placeholder warnings (`Equifier.draft.log`).
4. `Equifier.fixed-point-error.log` and `Equifier.bundled-hom-error.log`:
   `congrFun`/`funext` do not directly apply to this Mathlib's bundled
   `TypeCat.Hom`. Replaced them with existing `ConcreteCategory.congr_hom`
   and `ConcreteCategory.hom_ext`. The one required component `change` has an
   explanatory comment in the final source.
5. `Equifier.id-apply-error.log`: the more general `CategoryTheory.id_apply`
   simplification did not match the explicit `ConcreteCategory.hom` form.
   Used the exact field lemma `ConcreteCategory.id_apply` instead.
6. `Equifier.id-category-error.log`: typeclass inference guessed the algebra
   category for `ConcreteCategory.id_apply`. Made the legitimate category
   parameter explicit as `(C := Type u)`; no instance was added or changed.
7. `Equifier.iota-explicit-error.log`: `ObjectProperty.ι_obj` has an explicit
   property argument. Supplied its inferred `_` argument in the inclusion
   example.

8. `Equifier.downstream.path-error.log`: `lake env` supplies the checkout's
   build library path and replaced the externally set private module path.
   Prepended the member-private API directory *inside* the Lake environment.
   The downstream module then imported successfully with empty output; no
   artifact was written to the main build directory.

All final failures above were repaired and the final clean, audit, lint,
standalone module, and downstream logs were rerun after the last source edit.
The intermediate draft is retained only as the required compiling `sorry`
outline; it is not a deliverable proof and is never used by the clean
integration candidate.
