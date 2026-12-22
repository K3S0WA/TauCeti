This PR constructs excellent Morse functions on every compact triad, with exact endpoint fibres, no critical points on a boundary neighbourhood, nondegenerate interior critical points, and pairwise-distinct critical values. Advance `GeometricTopology/README.md`, §1.3.1, the existence statement for compact triads.

An explicit interpolation of a global boundary-defining function supplies the initial triad germ. New interior chart lemmas identify criticality, nondegeneracy and smoothness with their ambient counterparts. Relative Morse approximation on a compact region away from the boundary uses compact-open tolerance to keep values in `(0,1)`, and its compactly supported difference extends smoothly by zero. The landed critical-value separation theorem finishes the excellent function. The empty-boundary case transports the landed rescaled boundaryless construction, and a separate corollary exposes finiteness of the critical set.

The exact head `fa7de6dd90371dcb0b26cc6a5452951f24a5df99`, based on `f9802ec39baeab2b2ea2a70fd4ddd52bf02e3cae`, adds two modules and 690 lines. Full local verifier receipt `fa7de6dd9037-20261222T055948-r_duutl3` is complete and clean: all six stages pass, with 45 compiled declarations and zero axiom violations across the selected modules. An ordinary public-import consumer checks the general and empty cases and finiteness. These are local checks at Lean 4.38.0-rc2/Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, not external CI.

Roadmap: GeometricTopology

<!--tauceti-target:v1 {"focus":"GeometricTopology","id":"geometric-topology-1.3.1.02"}-->

Quality pass:
- Q1 Mathlib duplicates: checked — reused boundary-defining functions, the interior/model-transport APIs, relative Morse approximation and the landed `IsTriadFunction.exists_isTriadFunction_isExcellent` separation theorem. The new work is the initial function, interior approximation and support-controlled extension, not a duplicate of the landed separation or empty-boundary transport.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — the reviewed base has no full existence declaration for every compact triad. Exact searches for excellent Morse functions, pairwise-distinct critical values and `exists_isMorseOn` found no open competing PR or Intention. The direct alternative was rejected on Q5 and is not stacked with this package; no collar or full-boundary-gluing declaration was added.
- Q3 Hypotheses: declined — the final statement keeps exactly compactness, the standard half-space manifold structure, Hausdorffness, closed endpoint sets, disjointness and the boundary-union equation. Nonempty overlap would force `0=1`, and the closed sets are required by the smooth cutoff. No boundaryless, second-countability or normal-space premise was added. Exhaustive minimality of every typeclass hypothesis was not established and is not claimed.
- Q4 Section variables: checked — full signatures were inspected, unnecessary hypotheses are explicitly omitted where possible, and the exact two modules pass warning-fatal replay and the complete scoped lint stage.
- Q5 Proofs of at most 50 lines: checked — after splitting the protected approximation, value bound, global-Morse step and extension into private documented helpers, all 33 declarations in `Existence.lean` have span at most 48 lines; the eight declarations in `Interior.lean` have span at most 15 lines. The rejected 90-line shared-scope version is not part of this head.

🤖 Prepared with moonshotai/kimi-k3.1-pro in Open Math OS
