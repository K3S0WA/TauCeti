# GT1.5.01 Direction A — counterexample acceptance

Candidate `abe436b36975502de028e14cfe7b347070055944` on `pr/tubular-uniqueness`, base
`4439b07132087ce79efeeea6c9398909eb6a6baf`, adds 336 lines across
`TauCeti/Geometry/Manifold/TubularNeighborhood/Uniqueness.lean` and its ordinary `Examples`
consumer. Source SHA-256 values are
`e52d0526407846e5d311a0c07615be7bc661cb0ef1fed742d4d653d1e3229ba2` and
`a485637b9f92ae369f5637bf70e33486f315ac3c130923f41d0a0d13ffac0a28`.

The candidate constructs full `IsTubularNeighborhood` identity and reflection models on the trivial
real line over `PUnit`. Its main theorem proves that no continuous slice-injective family on any
open time-dependent domain can have those literal maps as endpoints on a common right interval,
while fixing zero. The local-orientation/clopen argument is valid after arbitrary shrinking and
does not rely on a fixed domain. The consumer verifies both genuine structures and their distinct
identifications. This is a counterexample to the coordinator's overly strict statement, not a
positive uniqueness theorem.

Independent replay of both exact sources passed warning-fatal, the named build passed **4,072
jobs**, every principal/consumer axiom report contains only propext/Classical.choice/Quot.sound,
and native LocalAxioms passed **31 declarations, zero violations**. Independent Q5 maximum
declaration span is 48 and maximum proof measure 35; all declarations are below 50 lines and all
source lines below 100 columns. Source hashes and clean worktree match.

Primary-source check: Reinhard Schultz, *The Isotopy Extension Theorem*, pp. 5–6,
https://math.ucr.edu/~res/math260s10/isotopyextension.pdf, explicitly gives the reflection
obstruction and states uniqueness with `g = Φ H_1` for a smooth vector-bundle isomorphism `Φ`.
The corrected target must retain that linear comparison (or an identity-component hypothesis).
Direction B independently confirms the same obstruction. No positive delivery or full verifier is
claimed.
