# SUPERSEDED — statement-fidelity correction 2026-12-26

`claude-notes` `6abcd908ccb` (section E) shows that the `I.map F` formulation is nearly
empty: isomorphism closure makes the generators proper classes in ordinary large categories,
and the `max w uC` locally-presentable universe forces a preorder by Freyd's theorem. The two
small-object criteria have the same defect. The compilation evidence below is preserved, but
this is **not an accepted solution of MC §5.1.3**. Restatement with `I.strictMap F` and
`J.strictMap F` in universe `w` is required before use, and MC §6.1.3 is blocked meanwhile.

# MC §5.1.3 and cleaned inserter adaptation — integrated review

Integrated head: `96e01e121d6bd56d136dd72b24604d352b8621b9`, comprising the cleaned
inserter adaptation `2b0e126c2afbbd4f311e9e1562786ffac020b140` and the accepted MC
§5.1.3 proof cherry-picked without source changes. Base for the seven-file review:
`c3dc57640f70d92d91bc4283d414645ad3a7d7ed`.

The cleaned `Inserter/Accessible.lean` is byte-identical to the separately verified submission.
`AccessibleLimits.lean` differs only by restoring `Mathlib.CategoryTheory.Inserter.Limits`
as a public import. Initial integrated builds showed that the private import removed
colimit instances from downstream modules. The other adaptations use the correct
`Inserter.Accessible` namespace and explicit `change` steps for the Bool-indexed projection
functors; no removed wrapper declaration was reintroduced.

## Combined exact-head checks

- Exact clean detached head, seven-file scope, source hashes and accepted-file comparison.
- Named seven-module `--wfail` build: **2,982 jobs, pass**.
- All seven exact-source warning-fatal replays: pass.
- Native LocalAxioms: **131 declarations, zero violations**.
- Exact-base scoped lint: **129 declarations, 13 environment linters, no findings**.
- Actual `long_lines.py`, forbidden-construct scan and `git diff --check`: pass.

An earlier root `--wfail` attempt built the candidate leaves but failed on replayed
pre-existing Mathlib bibliography warnings. The final gate used a clean checkout with the
known-good pinned package cache and passed without that harness issue. A separate root lint
failure was a missing `Batteries.Tactic.Lint.olean`; explicitly building that pinned dependency
made the Lean-only lint pass before the combined replay.

No full verifier, external CI, push, PR, issue or comment is claimed.
