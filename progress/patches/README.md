# Unpublished branch patch packages

Each entry is a locally generated patch with an independently reviewed complete local receipt.
These are not claims that the candidate branch exists publicly. A direct ordinary programme push
is attempted separately after each entry is committed, then the actual public ref is read. If that
push fails, only Quillen's patch and quality report are printed in chat as requested; other branch
patches remain preserved locally. The old direct new-branch pushes are not retried.

## `pr/quillen-adjunctions-r1`

- Patch: [pr-quillen-adjunctions-r1.patch](pr-quillen-adjunctions-r1.patch).
- Base commit: `2dff457a7e804ea7005581a0250ae2bf38c2f644`.
- Head commit: `23325fdaa1db8695ed3a283ebbee5bf6301f1c66`.
- Final tree hash: `b71747975a750a8868137eade1d5797966ee4506` (`git rev-parse pr/quillen-adjunctions-r1^{tree}`).
- Patch SHA-256: `bd09b4cf737a0d45926590911f239cc88f32f6e24f7c157af039bf325fa10281`.
- Source SHA-256: `d14b24213c5e552a77173affe4d4e22d911e495effa2ca08cae26a72566356b5`.
- Complete scoped receipt: [quillen-r1-newpin-receipt.json](../checks/quillen-r1-newpin-receipt.json),
  id `23325fdaa1db-20261220T161901-71j0d4cx`, exact head/base, clean `dirty=false`, all six local
  stages passing, 65 declarations and zero axiom violations.
- Quality report and full Q1–Q5 block: [pr-quillen-adjunctions-r1-quality.md](pr-quillen-adjunctions-r1-quality.md).
- Verified source/worktree: `../verify-quillen-r1-4.38`, exact same head and source hash.
- Patch content: two source commits generated with
  `git format-patch --stdout 2dff457a7e804ea7005581a0250ae2bf38c2f644..23325fdaa1db8695ed3a283ebbee5bf6301f1c66`; one new 518-line file, no other changed paths.
- Rebuild instruction: apply the patch on the listed base, then check the resulting tree hash
  exactly equals the final tree above. This is local patch evidence only, not a public branch, PR,
  CI run, review or merge claim.
- Coordinator reconstruction check: `git apply --cached` of this exact patch on the listed base
  produced `b71747975a750a8868137eade1d5797966ee4506`, exactly the final tree above, with no
  checkout and no change to a source branch.

The original branch was never confirmed publicly by the previous direct-push attempts. No entry
is added to `SUBMISSIONS.md` merely because this patch exists.

## `pr/inserter-universal-property`

- Patch: [pr-inserter-universal-property.patch](pr-inserter-universal-property.patch).
- Base commit: `158368fae077f8a205ba5e719301c313f12b12de`.
- Head commit: `2762dcd8dadca3b0a42af6e5da2f30e6a90cb398`.
- Final tree hash: `f94b301792344f25049d23f8f0354c6e863d8fb6`.
- Patch SHA-256: `1be511bd791f36f309ec8e08bfa5b428b03ab26e0867605ffcd46c36079c1b38`.
- Source SHA-256: `14ac8b32ab48bbb4eab33bccd14d11bb4281a80b749f233580b98dcf5b13c179`.
- Complete scoped receipt: [inserter-universal-a-full-receipt.json](../checks/inserter-universal-a-full-receipt.json),
  id `2762dcd8dadc-20261221T172414-b3eifinp`, exact head/base/file, clean `dirty=false`,
  `ok=true` and `complete=true`; all six local stages pass, with 20 declarations and zero axiom
  violations. Full log: [inserter-universal-a-full-verify.log](../checks/inserter-universal-a-full-verify.log).
- PR description and complete Q1–Q5 block:
  [pr-inserter-universal-property-pr.md](../checks/pr-inserter-universal-property-pr.md), validated
  by `tauceti.py body`; SHA-256 `6ff11d9552981659b01f53d984ecff1c42825f9144da8c4e2d66b9781061c312`.
- Verified source/worktree: `../verify-inserter-universal`, exact same head and source hash.
- Patch content: one source commit adding only the 104-line direct `functorEquiv` module. Direction B
  remains a separate local alternative and is not part of this package.
- Rebuild instruction: apply the patch on the listed base, then check that the resulting tree hash
  equals the final tree above. Coordinator index-only reconstruction did produce exactly
  `f94b301792344f25049d23f8f0354c6e863d8fb6`; see
  [reconstruction log](../checks/inserter-universal-a-patch-reconstruction.log).
- The public fork branch API returned 404 when this package was prepared. This is local delivery
  evidence only, not a public branch, PR, CI run, review or merge claim, and no entry is added to
  `SUBMISSIONS.md` merely because the patch and complete receipt exist.
