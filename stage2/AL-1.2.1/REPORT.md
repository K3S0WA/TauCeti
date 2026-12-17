# AL §1.2.1 — final member report

## Integration candidate

`Equifier.lean` is the clean source intended for the canonical module
`TauCeti/CategoryTheory/Presentable/Equifier.lean`. It declares the operations
in `CategoryTheory`, not in a roadmap namespace. No main checkout source,
progress file, git reference, worktree, or other member file was modified.

The source hash is
`c7b551561ff569fd6448ffc4b70b0c8f47035cf50ab3e23d923ba21ce06e3e06`.
The final visible programme revision was `acd2ccd9d2ba964f3c555637b01648a6adf7759c`;
`git status -- TauCeti` and `git diff --name-only` were empty for my work.
The file imports only pinned Mathlib, so the coordinator's revision advance
did not change any imported TauCeti artifact.

## Exact target coverage

1. **Single equifier:** `CategoryTheory.equifier` has exactly the carrier
   `fun X ↦ φ.app X = ψ.app X` for `φ ψ : F ⟶ G` and `F G : K ⥤ L`.
2. **Joint equifier:** `CategoryTheory.jointEquifier` uses arbitrary `ι`,
   families `F G : ι → K ⥤ L`, and `φ ψ : ∀ i, F i ⟶ G i`, with carrier
   `fun X ↦ ∀ i, (φ i).app X = (ψ i).app X`. This permits different parallel
   pairs at different indices and adds no cardinal-smallness premise.
3. **Public APIs:** `mem_equifier_iff`, `mem_equifier`,
   `eq_of_mem_equifier`, `mem_jointEquifier_iff`, `mem_jointEquifier`, and
   `app_eq_of_mem_jointEquifier` provide the requested characterizations,
   introduction, and elimination with `X` outside the equations and the index
   universally quantified.
4. **Full subcategories:** the module documentation explains that objects
   carry an underlying object and membership proof, morphisms are ambient
   morphisms via `ObjectProperty.homMk`, and inclusion is `ObjectProperty.ι`.
   A compiled identity example constructs such an object and applies `ι`,
   recovering the original object by `ObjectProperty.ι_obj`.
5. **Elementary identifications:** `equifier_self` and `jointEquifier_self`
   prove the top-property results. `jointEquifier_unit` identifies a constant
   singleton-indexed joint equifier with `equifier φ ψ`.
6. **Required non-vacuity:** a compiled example instantiates
   `F = G = 𝟭 K`, `φ = ψ = 𝟙` and proves the equifier is `⊤`. Separate
   compiled examples witness the full-subcategory API and a constant identity
   joint family.
7. **Sets with an endomorphism:** a compiled example uses
   `Endofunctor.Algebra (𝟭 (Type u))`. The structure-map natural
   transformation has naturality exactly `f.h`; comparing it to the identity,
   equifier membership is equivalent to `∀ x : A.a, A.str x = x`. Thus every
   point is fixed and the chosen endomorphism is the identity. No false
   product/equalizer-of-categories claim is made.

Every new definition therefore has public introduction/elimination APIs and
compiled concrete non-vacuity evidence.

## Verification actually run

From `.ultramath/smxrwra8q/m2/`, using the required wrapper with
`--repo ../../.. lake env lean FILE`:

- `Equifier.lean`: pinned elaboration exited 0 and produced **empty output**;
  `Equifier.clean.log` is zero bytes, with no errors or warnings.
- `Equifier.audit.lean`: identical declaration text plus `#check @...` and
  `#print axioms` for all eleven named declarations. It exited 0 with no
  error/warning. Every axiom report is exactly the allowed set
  `[propext, Classical.choice, Quot.sound]`; see `Equifier.audit.log`.
- `Equifier.lint.lean`: identical declaration text plus a current-file
  `#lint only simpNF docBlame unusedArguments synTaut` audit. It reported
  `Found 0 errors in 11 declarations ... All linting checks passed!`; see
  `Equifier.lint.log`.
- A standalone `lean -R ... -o ...` invocation compiled a byte-identical copy
  to `api/TauCeti/CategoryTheory/Presentable/Equifier.olean` inside this
  member directory with empty output (`Equifier.module-build.log`).
  `Equifier.downstream.lean` then imported that module and used all four
  membership/elimination lemmas, the singleton identification, and the
  identity `FullSubcategory` constructor. It exited 0 with empty output
  (`Equifier.downstream.log`), confirming that the public API remains usable
  across an actual module import without unfolding either new definition.
- `Toolchain.log` confirms Lean 4.37.0. The Lake manifest pins Mathlib
  `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.
- The audit file differs from clean source only by the check/print commands;
  their hashes are respectively
  `1234629b736445c674be95d59206df1bfd2b41c0f0da1beb687f396c8cd29b99`
  and the clean hash above. No source line exceeds 100 characters.

These are standalone elaboration, standalone `.olean`, and current-file
lint/import checks, **not** a repository `lake build`, full downstream
repository build, or scoped PR verification. No such scoped verification is
claimed; coordinator integration must supply it.

## Quality and evidence records

- `ORDINARY_MATH.md`: mathematical definitions and proof plan.
- `Equifier.draft.lean` plus `Equifier.draft.log`: the required compiling
  `sorry` outline, retained only as an intermediate draft.
- `FAILURES.md` and the named error logs: exact failed outputs and localized
  Lean API repairs. No mathematical formulation failed and no HELP blocker is
  claimed.
- `RESEARCH.md`: Mathlib/TauCeti content comparison, local history, live
  current-main confirmation, and open PR/Intention checks with source links.
- `QUALITY.md`: Q1–Q5, full-binder audit, forbidden-feature scan, and actual
  non-vacuity evidence.

## Explicit remaining deferrals and gaps

- Repleteness/isomorphism closure is **not proved**; it belongs to AL §1.2.2.
- Limit/colimit closure is **not proved**; it also belongs to AL §1.2.2.
- Factorization through presentable equifier objects and ranked accessibility
  are **not proved**; they belong to AL §§1.2.3–1.2.4.
- Ranked joint-equifier accessibility is **not proved**; it belongs to AL
  §1.2.5. The present target has no smallness premise and proves no
  accessibility corollary.
- There are no uncompiled countermodels: Q3 has no retained nonstructural
  premise requiring one. There is no other optional roadmap check left
  uncompiled for §1.2.1.
