# MC §1.1.1 coordinator review

## Accepted source and mathematics

`HomotopicalAlgebra.map_mem_of_weakEquivalence_of_isCofibrant` and its fibrant dual are the exact
arbitrary-target-class preservation statements from `Suggested.lean`, including the restricted
hypothesis on trivial cofibrations/fibrations between appropriate objects. The proofs use the
existing `CofibrantBrownFactorization`/`FibrantBrownFactorization`; no factorization is rebuilt.
The intermediate Brown object is cofibrant/fibrant as needed, and the two cancellation directions
are respectively precomposition and postcomposition.

The remaining two public results are genuine inclusion-localizer
`(CofibrantObject/FibrantObject.localizerMorphism C).Derives (F ⋙ L_E)` consequences, with explicit
`W_E`, localization and restricted preservation hypotheses. They do not state the separate
§1.1.2 pointwise/absolute derived-functor conclusions. Ordinary full-subcategory inclusion maps
are identified by explicitly commented `change` steps. All public signatures and documentation
were read against the roadmap and Suggested.lean.

## Independent replay and correction

The candidate from accepted `smxthn80f/m1` had source hash
`9557ffc6efa16269f3bc4b2e8a7ec4d270f42efd8d49dc9979bf16ffb55cdadd`. Coordinator independently
ran its pinned direct source check, focused module build (1936 jobs), arbitrary-universe
public-import consumer and exact full signatures/all four axiom reports. Canonical integration
repeated the ordinary consumer and axiom audit; every axiom list is exactly `propext`,
`Classical.choice`, `Quot.sound`. All four import removals fail at the intended missing
Brown/localizer/Derives APIs rather than exposing redundant imports.

The first complete isolated verifier at `666ff3057008...` passed build/test and all four axiom
checks but failed scoped `unusedArguments` lint: the two Derives theorems retain the source's
identity/two-out-of-three premises on `W_E` although those premises occur only in the common
source setting, not as constructors needed by the proof. No linter suppression, deleted premise
or artificial use was introduced. Naming them `_hWEtwoOutOfThree`/`_hWEcontainsIdentities`
explicitly retains every mathematical source premise. The [failed receipt](mc-1.1.1-lint-failed-receipt.json),
[lint log](mc-1.1.1-lint-failed.log), and [full output](mc-1.1.1-lint-failed-verify.log) are kept.
Corrected source hash is `688368ccd49234509b5f6b718ee8831cb4ac4ef31d9fdfffedc68794398d9cf3`.
Canonical corrected build/consumer/signature outputs are in [the replay log](mc-1.1.1-replay.log).

Source commits are `15edc81977be6ae5fc2366dbdd1668069cd0af46`, followed by the explicitly
targeted binder-name correction `1c91698f5b64eb77cfb55bf49e54e6824e62c188`.

## Full isolated scoped receipt

The [complete receipt](mc-1.1.1-receipt.json) and [verifier output](mc-1.1.1-verify.log) have head
`4c66091853b2fad4ac53f0aca0f5031e189362ae` and base
`1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`, with `ok:true`, `complete:true`, `dirty:false`.
The exact one-file scope has 144 additions. Precheck, the two cache stages, build (44s), test
(40s) and lint (188s) all pass. Local axiom checks cover all four declarations with zero
violations; all 74,478 module-system declarations opt in. Lean 4.37.0 and Mathlib
`b19a33db3379...` remain unchanged.

These are local scoped checks, not external CI, merge-queue or review results. No PR was opened
or old listed branch modified.

The independent [mathematical interpretation](mc-1.1.1-interpretation.md) from `smxtipvxa/m1` has
been accepted after the coordinator checked its full reconstruction. It finds no semantic
discrepancy and confirms all four signatures, both cancellation directions, actual inclusion-
`Derives` conclusions, and the distinction between §1.1.1 and §1.1.2 derived-functor existence.
Its hypothesis audit explicitly rejects
an invalid empty-W identity counterexample: restricted hF already yields the needed image
identities. Retention of those source-mandated structural premises is accurately marked `declined`,
not attributed a false necessity counterexample. Statement fidelity and compilation are distinct
checks; this interpretation itself does not claim a fresh canonical build.
