# Coordinator review — WeakFactorizationSystems §1.1.3, Direction A

## Result and exact candidate

Accepted locally on 2026-12-21 as a complete direct element-wise proof and retained as a local
alternative. Branch `pr/wfs-op-slices-products`, commit
`b1f7a4e774cada65a6a842ba6f66eb42534f71f8`, base
`08f33bc6416fc0dd0d21d5d737bf199d45341239`. Only
`TauCeti/CategoryTheory/MorphismProperty/WeakFactorizationSystem.lean` changed, +274/-2 (304 lines).
Source SHA-256 is `d474b5828fe35298cf5bb3d40aff1750ca4d2cc3ca74ceebaed031d910170f22`;
consumer SHA-256 is `f4846b8e25290ae8389cc30f29e3ccd323d5c9a0dc2195487f5080b82be6f293`.
The worktree was clean and the historical unmerged `Factorization.lean` was not used.

## Statement and proof audit

The candidate covers every component of README §1.1.3. The opposite WFS reverses the classes and
lifts by reversing the square. Over/Under factorizations use the explicit intermediate objects
`Over.mk (p ≫ B.hom)` and `Under.mk (A.hom ≫ i)`, with the required triangle equations and classes
created by forgetful functors. The product uses two independent WFS inputs, componentwise
factorizations and paired diagonal lifts, not merely `C × C`.

`leftMaps` and `rightMaps` are the strict `ofHoms` ranges of the actual
`FunctorialFactorizationData.i` and `.p`. The two class equalities use explicit
`RetractArrow.ofLeftLiftingProperty` and `.ofRightLiftingProperty` witnesses from `data.fac_app`.
The reverse inclusions use retract closure. `realizes_unique` compares two WFS realizations of the
same raw factorization and proves both class equalities. There are no model-category, smallness,
accessibility or local-presentability hypotheses.

## Independent checks

At Lean 4.38.0-rc2/Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, a hash-pinned copied source
passed warning-fatal whole-file elaboration and copied-module compilation. The selected named build
passed **1838 jobs**. The ordinary public consumer imported the fresh coordinator artifact first on
`LEAN_PATH` and passed every construction, both retract equalities, uniqueness, morphism-level
slice/product equations and explicit retract witnesses. Seven principal `#print axioms` reports
contain only `propext`, `Classical.choice`, `Quot.sound`. The official native checker on fresh
coordinator artifacts passed **32 declarations, zero violations**. Evidence:
`wfs-1.1.3-a-coordinator-{replay,consumer,axioms,hashes}.log`.

No full verifier was run for A and no such receipt or external result is claimed. B was selected for
delivery because B states its class-valued WFS constructions as instances, whereas A states them as
lemmas. The two candidates edit the same module path and have overlapping declarations, so they are
alternatives and must not be stacked. A's proof is accepted locally; only B receives the delivery
package and full receipt.
