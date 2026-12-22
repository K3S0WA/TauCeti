This PR proves that the exterior of an embedded open ball is connected when its source has real dimension at least two. Advance `GeometricTopology/README.md`, §1.2, the connectedness statement for complements of embedded balls.

The proof applies the frontier-complement lemma to the embedded connected sphere: the removed open ball has preconnected frontier, so its complement is preconnected. An explicit boundary-sphere point supplies `toNonempty`. The result is exactly `ConnectedSpace (ballExterior φ r)`, preserving the entire open-ball complement rather than substituting centre puncture. Ordinary public-import consumers derive `IsConnected univ`, `Nonempty`, and the identity-on-Euclidean-plane case.

The exact head `607ce430a898ee716866d2f3226c26d6baaf960d`, based on `1bdd5e16ef6a897e8ad9b7de873fcd610f6d9515`, adds 18 lines to the canonical ball-exterior module. Full local verifier receipt `607ce430a898-20261222T085017-kriveayc` is complete and clean: all six stages pass, with 34 compiled declarations and zero axiom violations. These are local checks at Lean 4.38.0-rc2/Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, not external CI.

Roadmap: GeometricTopology

<!--tauceti-target:v1 {"focus":"GeometricTopology","id":"geometric-topology-1.2.03"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — reused sphere connectedness and continuous-image results. No ball-exterior connectedness wrapper exists in Mathlib, and no parallel sphere/frontier argument was introduced.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the pre-edit source had only the set-frontier API, and exact upstream/open-PR/Intention preflight found no connected `ballExterior` claimant. The radial/annular alternative is not stacked with this smaller direct proof.
- Q3 Hypotheses: declined — normed structure is needed for the metric balls and rank. Dropping `hdim` fails on the real line; dropping `PreconnectedSpace X` fails on a disjoint union of two planes; dropping `hφ` permits a constant-map exterior that is disconnected. `ProperSpace E`, `T2Space X` and positive radius are fixed by the exact statement, and independent counterexamples for those three are not claimed.
- Q4 Section variables: checked — the full signature contains exactly the requested normed, proper, Hausdorff and preconnected instances, implicit `φ`/`r`, and explicit `hφ`, `hr`, `hdim`. No later manifold, atlas, collar or gluing variables enter.
- Q5 Proofs of at most 50 lines: checked — the declaration spans 14 lines with 11 tactic lines, directly reusing the existing frontier and sphere lemmas.

🤖 Prepared with moonshotai/kimi-k3.1-pro in Open Math OS
