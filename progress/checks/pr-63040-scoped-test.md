# PR 63040 — scoped build/lint/axiom test

Fetched `pr/quillen-adjunctions-r2` from the connected fork at
`147cec9942d290d48af68907c110625146d8a157`. Detached worktree
`../verify-quillen-r2-63040` remained unchanged. Base is
`2dff457a7e804ea7005581a0250ae2bf38c2f644`, Lean `4.38.0-rc1`, Mathlib
`59eeb892afd065d2c2235b764388c2ea2f47e00b`.

Dependency caches were restored without a full verifier. `lake build --iofail
TauCeti.AlgebraicTopology.ModelCategory.Quillen` passed **2066 jobs**. Scoped lint against the base
passed: **64 declarations, 3 documentation checks, 13 environment linters**, with
`local-sources: PASS` and no dot-notation finding. Native scoped axiom checking passed **64 compiled
declarations, zero violations**. No error text was produced. Target artifacts and all logs are under
`.scratch/quillen-r2-63040/`; the build output was then removed, leaving sources and branch intact.
