# Retained failures and resolutions

This target succeeded; no HELP request or blocked two-formulation report is needed. There were
no failed mathematical formulations and no false mathematical proof ideas. The retained failures
were interface/elaboration issues, not reasons to change the mathematics.

1. The first wrapper invocation used a member-relative source path, but the wrapper invokes Lean
   from the repository root. The exact `no such file or directory` diagnostic and corrected path
   are in `logs/outline-path-failure.log`. The successful sorry-outline is `Outline.lean`, with
   its exact expected warnings in `logs/outline.log`.
2. `logs/compile-1.log` records that exported `rfl` formulas could not unfold the ordinary public
   definitions under the module system. Adding `@[expose]` to exactly `lFun`, `rFun`, `copoint`,
   and `point` fixed this. This is intentional consumer-facing computational transparency, not a
   transparency or typeclass-synthesis workaround for the proofs.
3. The same log records initial invalid named arguments for the concrete example. `Check.lean`
   and `logs/check.log` establish the actual binders: the range factorization has only its
   universe-polymorphic type inferred, and `Arrow.mk` names its category parameter `T`, not `C`.
4. `logs/compile-2.log` records that a bare function was not elaborated as a morphism in
   `Type 0`. The final examples use Mathlib's existing `↾` concrete-hom constructor. No casts,
   `eqToHom`, `erw`, `HEq`, global instances, or instance tricks were introduced.
5. The initial candidate marked the whole-object formulas as simp lemmas as well as their
   projections. The final source leaves `lFun_obj`/`rFun_obj` explicit but non-simp to avoid
   competing dependent rewrites; the left/right/hom and map/component formulas remain simp.

No `sorry`, added axiom, `native_decide`, `set_option`, `nolint`, meta declaration, or global
instance is present in the final source. No PR-scoped verify command was run.
