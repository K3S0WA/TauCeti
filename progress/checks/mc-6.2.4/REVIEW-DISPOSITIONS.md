# Review rounds and dispositions

## Base wiring check

`review-initial.log` was run with `TC_REPO=$WT`, `TC_MAIN=tauceti/main`,
`ML_REPO=$WT/.lake/packages/mathlib`, and `ML_REV=HEAD`, at the exact base on both arguments.
Its `## Files` section is empty by design and is not candidate evidence.

## Pre-candidate integration and mechanical review

Found the same-universe restriction, missing arbitrary-localization declarations, duplicate
accessibility binding, long lines, and declarations over 50 lines. Implemented independent
universes using canonical `ULiftHom` shapes, both localization forms, proof factoring, line/span
cleanup, consumers, and direct-importer builds. The first candidate was committed only after the
complete focused gate and independent span check passed.

## Round 1 — `cb5df17954badb3ec2ee4baeec995bc4b605fd8c`

`review-round1.log` has the expected nonempty four-file inventory.

* **Public declarations without docstring:** `costructuredArrowProj_app` and
  `structuredArrowProj_app`. **Fixed** with accurate docstrings.
* **Unused-import lead:** `Mathlib.CategoryTheory.MorphismProperty.LiftingProperty`.
  **Fixed** by deleting it and rebuilding the comma module with `--wfail`.
* **Exposed-body lead:** both `projFiber` definitions lacked the intended public object/map API.
  **Fixed** by adding object equations and general map equations. Exposure was retained with an
  explicit explanation because those statements need included values; removing exposure was
  tested and correctly rejected by Lean.
* **Silent-unfolding leads:** private computation `rfl`s and the final reindexing `rfl`.
  **Fixed** using `:= (rfl)` where appropriate and explanatory comments elsewhere.
* **Guitart-exactness/use lead:** pointwise-existence declarations were only recorded.
  **Fixed** by using them explicitly to supply the global pointwise instances in both main helper
  proofs while retaining the raw (co)limit instances they require.
* **Public declarations used only in their own file or unused on branch:** main criteria and
  localization forms are intended public results and are exercised by external consumers;
  characteristic equations and strict-fiber equations are exercised in `Consumers.lean`.
  **Accepted**, not made private.
* **Private-declaration leads:** PUnit and fiber witnesses are specific to the exactness and
  initial/final proofs. **Accepted** as private scaffolding.
* **Repeated-block leads:** these are parallel left/right signatures and replacement criteria, not
  a pasted proof that should be abstracted further. **Accepted** after checking the shared helper
  factoring.
* **Long-line/declaration-span findings:** repaired before committing; all final spans are ≤50
  and all lines ≤100 characters.

The repairs were committed in `639fc8ebbc8db54474e649f2e7d3450acd321ad4`.

## Round 2 — `639fc8ebbc8db54474e649f2e7d3450acd321ad4`

`review-round2.log` confirms no missing docstrings and no unused-import lead.

* **Two remaining silent `rfl`s:** generalized discrete-morphism proofs. **Fixed** with comments
  explaining that strict-fiber inclusion sends the discrete identity to the identity.
* **Public declarations used only in their own file:** the same intentional public results and
  computation rules. **Accepted** for the reasons above; the new fiber equations are now covered
  by bare-`simp` consumers.
* **Exposed bodies:** retained only with the documented object/map need. **Accepted**.
* **Repeated blocks:** checked again; they are dual statements and replacement calls, not hidden
  duplicated reasoning. **Accepted**.
* **Words in comments:** “ordinary Kan comparison” is mathematical terminology, not roadmap or
  process text. **Accepted**.

The comment repair was committed in `a9bd1025b3d11cf379d0083f94408e05590bc306`.

## Round 3 — `a9bd1025b3d11cf379d0083f94408e05590bc306`

`review-round3.log` has no unused-import, missing-docstring, silent-unfolding, long-proof, or
long-step findings. Remaining leads are intentional public API, private proof-specific witnesses,
justified exposure, and dual statement structure. No defect remained.

## Final combined-diff review — same exact HEAD

After the final focused build, all source/consumer replays, public and native axiom checks,
module-system check, actual long-line check, declaration-span check, and exact-base scoped lint,
`review-final.log` was generated at the same exact HEAD. It again has the expected four-file scope
and no unresolved defect. No post-review source edit was needed.

## Procedural dispositions

* No full-library build, full verifier, push, PR, issue, comment, or publication was performed,
  exactly as required.
* Open-PR reuse searching was **declined** under the no-PR-activity boundary. Full local TauCeti
  and pinned Mathlib searching was performed and logged.
* Consumers and reports remain in `.scratch/mc-6.2.4-continuation/`; they were not committed into
  the library.
* `AccessibleConsumer` was built only to supply the existing concrete `Type 0` accessibility
  instance for the external consumer; its own informational linter output is pre-existing and was
  not treated as candidate evidence.
