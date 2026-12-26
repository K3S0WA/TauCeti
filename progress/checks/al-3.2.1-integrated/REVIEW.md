# AL §3.2.1 — integrated coordinator acceptance

Supplier base: `a3c6037c97d1f85e43d58f67dcae961b285d3654` (public #70400 `5a134a36e7…` plus
approved/staged #67569 `d60f5d6…`). Integrated head:
`8dafcc8b55e1dce6f82840bb8ed213d55039bb2d`.

Accepted direction heads, preserved on their own branches:

- `al/isofibration-base-change`: `e4cd744727c820c7c15a6a10d68f7802df558942`, replayed as
  `99bfa6244af2bfd8412bd0801dc2e1cde790723b`;
- `al/pointed-isofibrations`: `b2b2942a24c53fb1f27d382fce1114983de3ee6f`, replayed as
  `8dafcc8b55e1dce6f82840bb8ed213d55039bb2d`.

`StrictCategoricalPullback.isIsofibration_π₁` proves base change along the second functor without
claiming the arbitrary other projection is an isofibration. Its strict object equality is used
directly, with both lifted morphism directions and componentwise inverse laws. The pointed and
copointed forgetful instances transport structure by naturality and the original unit/counit laws,
then use `Hom.ext` for the lifted isomorphism identities. No extra hypotheses or duplicate #67569
instances were introduced.

Independent direction gates:

- Base change: **2,162-job build**, source replay and consumers, native **85/0**, exact-base lint
  **85 declarations/13 linters/no findings**, spans at most **34**.
- Pointed/copointed: **2,164-job build**, source replay and identity/`Type 1` consumers, native
  **122/0**, exact-base lint **122 declarations/13 linters/no findings**, spans at most **17**.

Integrated exact-head gate:

- Two files, **+64/−3** against the supplier base; clean tree and source hashes verified.
- Two-module `--wfail` build: **2,166 jobs, pass**.
- Both exact-source warning-fatal replays: pass.
- Base-change, pointed/copointed identity and combined ordinary-import consumers: pass.
- Six principal axiom reports: exactly `propext`, `Classical.choice`, `Quot.sound`.
- Native LocalAxioms: **207 declarations, zero violations**.
- Exact-supplier-base lint: **207 declarations, 13 environment linters, no findings**.
- Actual long lines and declaration spans at most **34**: pass.

Evidence is in `.scratch/coordinator-review-smy4t4k8f-m1/`,
`.scratch/coordinator-review-smy4t4k8f-m2/`, and `.scratch/al-3.2.1-integrated/`.
No full verifier, full-library build, external CI, push, PR, issue or comment is claimed. This is a
local result on unmerged supplier PRs, not a stacked submission branch. AL §3.2.2 may now use it.
