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
