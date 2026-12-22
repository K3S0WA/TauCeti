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

## `al/wfs-op-slices-products`

- Patch: [al-wfs-op-slices-products.patch](al-wfs-op-slices-products.patch).
- Base commit: `08f33bc6416fc0dd0d21d5d737bf199d45341239`.
- Head commit: `fbd52a5b1a60bf84d6571cbe6da85fa931d99298`.
- Final tree hash: `89579f08d6cdb97791d38bb44188171b4a8fed4b`.
- Patch SHA-256: `4cb5cea0e47251c9c7df2811f9707f3ca0d3b179e2c8e34da7cac699b823aba2`.
- Source SHA-256: `a1e28ff74869951f644dd2d85eb637fa09a421d8d1a7b45f5485d16065796cfb`.
- Complete scoped receipt: [wfs-1.1.3-b-full-receipt.json](../checks/wfs-1.1.3-b-full-receipt.json),
  id `fbd52a5b1a60-20261221T181420-u09hr1lg`, exact head/base/file, clean `dirty=false`,
  `ok=true` and `complete=true`; all six local stages pass, with 46 declarations and zero axiom
  violations. Full log: [wfs-1.1.3-b-full-verify.log](../checks/wfs-1.1.3-b-full-verify.log).
- PR description and complete Q1–Q5 block:
  [al-wfs-op-slices-products-pr.md](../checks/al-wfs-op-slices-products-pr.md), validated
  `description OK`; SHA-256 `46796af5aa9a3c7e6b154db8f36e6b813264153ca3fcfc27ede07b5116da71d8`.
- Verified source/worktree: `../verify-wfs-op-slices-products-alt`, exact same head and source hash.
- Patch content: one source commit changing only the 300-line WFS module, with all opposite, Over,
  Under, binary-product and uniqueness/retract results. B was selected because its class-valued WFS
  results are instances; the direct A candidate remains only a local alternative and is not stacked.
- Rebuild instruction: apply the patch on the listed base, then check that the resulting tree hash
  equals the final tree above. Coordinator index-only reconstruction produced exactly
  `89579f08d6cdb97791d38bb44188171b4a8fed4b`; see
  [reconstruction log](../checks/wfs-1.1.3-b-patch-reconstruction.log).
- The public fork branch API returned 404 when this package was prepared. This is local delivery
  evidence only, not a public branch, PR, CI run, review or merge claim, and no entry is added to
  `SUBMISSIONS.md` merely because the patch and complete receipt exist.

## `al/wfs-two-variable-calculus`

- Patch: [al-wfs-two-variable-calculus.patch](al-wfs-two-variable-calculus.patch).
- Base commit: `08f33bc6416fc0dd0d21d5d737bf199d45341239`.
- Head commit: `aeaa61d3e5420825f8e02defb1a3fcdb5b608a21`.
- Final tree hash: `5ff7195f64dd482f6a145e248ff772fc4753b49d`.
- Patch SHA-256: `80fbf11069c06f2db3fa303888fd809d3486f46e353d22a1949a9c67c07f81a2`.
- Main source SHA-256: `743a9c1781269f02c8fe026937eb49599f5cf0682eeca5d49b1b46e31e2fcc0c`;
  consumer SHA-256: `934990dde46c59ada9e3bea17af9294c1e7fa51079a1a9f2091c685b714713ff`.
- Complete scoped receipt: [wfs-1.2.1-b-full-receipt.json](../checks/wfs-1.2.1-b-full-receipt.json),
  id `aeaa61d3e542-20261221T191138-q2tytycf`, exact head/base/files, clean `dirty=false`,
  `ok=true` and `complete=true`; all six local stages pass, with 35 declarations and zero axiom
  violations. Full log: [wfs-1.2.1-b-full-verify.log](../checks/wfs-1.2.1-b-full-verify.log).
  An earlier shared-build receipt checked the wrong old module and is explicitly excluded from this
  package; see [coordinator review](../checks/wfs-1.2.1-b-coordinator-review.md).
- PR description and complete Q1–Q5 block:
  [al-wfs-two-variable-calculus-pr.md](../checks/al-wfs-two-variable-calculus-pr.md), validated
  `description OK`; SHA-256 `bdf75347429fff38b83883df709f569073d1196ec12f03fdfde7604d4e1ed9b3`.
- Verified source/worktree: `../verify-wfs-two-variable-alt`, exact same head and source hashes.
- Patch content: the original property-level proof and its two-line style-only repair, adding the
  241-line main module and 44-line consumer. B was selected for the reusable property-level theorem
  and restricted corner hypotheses; the shorter direct A proof remains only a local alternative.
- Rebuild instruction: apply both patches on the listed base, then check that the resulting tree
  hash equals the final tree above. Coordinator index-only reconstruction produced exactly
  `5ff7195f64dd482f6a145e248ff772fc4753b49d`; see
  [reconstruction log](../checks/wfs-1.2.1-b-patch-reconstruction.log).
- The public fork branch API returned 404 when this package was prepared. This is local delivery
  evidence only, not a public branch, PR, CI run, review or merge claim, and no entry is added to
  `SUBMISSIONS.md` merely because the patch and complete receipt exist.

## `al/bifibrant-derivability`

- Patch: [al-bifibrant-derivability.patch](al-bifibrant-derivability.patch).
- Base commit: `08f33bc6416fc0dd0d21d5d737bf199d45341239`.
- Head commit: `16a6b133b39377bd2e63f9dc2c5f7837c784a710`.
- Final tree hash: `0d4c001a9ba22caab544d2a91facb7b792fde3ff`.
- Patch SHA-256: `36f100c4ec1b73214746f3ac1a380f838d0d068cf8f9a03eb91b71182f103c49`.
- Source SHA-256: `d289b01a76083037aed38bd44ae98b96e126a2124ae060a7306a52e1aed655bd`.
- Complete scoped receipt: [mc-1.2.2-b-full-receipt.json](../checks/mc-1.2.2-b-full-receipt.json),
  id `16a6b133b393-20261221T194358-armhhc7r`, exact head/base/file, clean `dirty=false`,
  `ok=true` and `complete=true`; all six local stages pass, with 27 declarations and zero axiom
  violations. Full log: [mc-1.2.2-b-full-verify.log](../checks/mc-1.2.2-b-full-verify.log).
- PR description and complete Q1–Q5 block:
  [al-bifibrant-derivability-pr.md](../checks/al-bifibrant-derivability-pr.md), validated
  `description OK`; SHA-256 `27d2910b51846df231c379b509a701cb46185f0020669f53583bfd0da284d499`.
- Verified source/worktree: `../verify-bifibrant-derivability-alt`, exact same head and source hash.
- Patch content: one 154-line module with both named instances. B was selected for its two-name
  public API and genuine opposite-category transport, with all scaffolding private; the direct A
  proof remains only a local alternative.
- Rebuild instruction: apply the patch on the listed base, then check that the resulting tree hash
  equals the final tree above. Coordinator index-only reconstruction produced exactly
  `0d4c001a9ba22caab544d2a91facb7b792fde3ff`; see
  [reconstruction log](../checks/mc-1.2.2-b-patch-reconstruction.log).
- The public fork branch API returned 404 when this package was prepared. This is local delivery
  evidence only, not a public branch, PR, CI run, review or merge claim, and no entry is added to
  `SUBMISSIONS.md` merely because the patch and complete receipt exist.

## `pr/homotopy-extension`

- Patch: [pr-homotopy-extension.patch](pr-homotopy-extension.patch).
- Base commit: `02914fb202af6e52004f565026b67287c163bdb3`.
- Head commit: `6ce10111f39209fed040a9d43501b5df6ad69d0f`.
- Final tree hash: `986eb686db7b32f7292f7fa447f783efb91a36d1`.
- Patch SHA-256: `39badbb2d07398dc2896fb3496cbd040966eb4c15460a40768fadf3b17a20ab0`.
- Main source SHA-256: `5ff6272b6386a9dbe23b6297de63b58f56f7a627e7174d3346bf1e6d41d03755`;
  consumer SHA-256: `2de790f554d33a6a39661b6f4729927cc4410059ac383ec4f550c01728e3e911`.
- Complete scoped receipt: [mc-2.3.1-a-full-receipt.json](../checks/mc-2.3.1-a-full-receipt.json),
  id `6ce10111f392-20261221T201645-ml_6_zap`, exact head/base/files, clean `dirty=false`,
  `ok=true` and `complete=true`; all six local stages pass, with 8 declarations and zero axiom
  violations. Full log: [mc-2.3.1-a-full-verify.log](../checks/mc-2.3.1-a-full-verify.log).
- PR description and complete Q1–Q5 block:
  [pr-homotopy-extension-pr.md](../checks/pr-homotopy-extension-pr.md), validated `description OK`;
  SHA-256 `c2f7f23a9f0192088f165dc1aa2080c6b3483abe6caf7e512a1c4ffe61729ca4`.
- Verified source/worktree: `../verify-homotopy-extension`, exact same head and source hashes.
- Patch content: one 115-line main module and 43-line meaningful public consumer. A was selected for
  its smaller direct API surface and independent cylinder proof of the dual; B remains a local
  alternative and is not stacked.
- Rebuild instruction: apply the patch on the listed base, then check that the resulting tree hash
  equals the final tree above. Coordinator index-only reconstruction produced exactly
  `986eb686db7b32f7292f7fa447f783efb91a36d1`; see
  [reconstruction log](../checks/mc-2.3.1-a-patch-reconstruction.log).
- The public fork branch API returned 404 when this package was prepared. This is local delivery
  evidence only, not a public branch, PR, CI run, review or merge claim, and no entry is added to
  `SUBMISSIONS.md` merely because the patch and complete receipt exist.

## `pr/homotopy-colimit`

- Patch: [pr-homotopy-colimit.patch](pr-homotopy-colimit.patch).
- Base commit: `c3f54c2e8b4c61f172fb7429e824067a355e3128`.
- Head commit: `fdccdaf03129cf462c0f59cd81d43951c346072c`.
- Final tree hash: `edf01b9279217e6b5bf15a37173bd816329f8fdb`.
- Patch SHA-256: `396d24dbc7415f4949d1be3ee30e9399166a6d30f53779dff5af1647c0d06fcf`.
- Main source SHA-256: `584e61a795cbcba45a1d3ebbd402a3df079f559a8554fbf2b1426b8609b004f5`;
  consumer SHA-256: `c0ce666101e90ab234ed487c898b68b34f79273e7d7bdb5b2bd631a115214204`.
- Complete scoped receipt: [mc-3.1.1-a-full-receipt.json](../checks/mc-3.1.1-a-full-receipt.json),
  id `fdccdaf03129-20261221T211447-fr_bafx1`, exact head/base/files, clean `dirty=false`,
  `ok=true` and `complete=true`; all six local stages pass, with 47 declarations and zero axiom
  violations. Full log: [mc-3.1.1-a-full-verify.log](../checks/mc-3.1.1-a-full-verify.log).
- PR description and complete Q1–Q5 block:
  [pr-homotopy-colimit-pr.md](../checks/pr-homotopy-colimit-pr.md), validated `description OK`;
  SHA-256 `b43ca06240f8d7ae44f1a8380fd460e5c5711a653afd33f3364e0d261f89b061`.
- Verified source/worktree: `../verify-homotopy-colimit`, exact same head and source hashes.
- Patch content: one 317-line main module and 65-line named consumer. A was selected for its shorter
  direct definition-and-transport API; the larger derived/orthogonality B alternative remains local
  and is not stacked.
- Rebuild instruction: apply the patch on the listed base, then check that the resulting tree hash
  equals the final tree above. Coordinator index-only reconstruction produced exactly
  `edf01b9279217e6b5bf15a37173bd816329f8fdb`; see
  [reconstruction log](../checks/mc-3.1.1-a-patch-reconstruction.log).
- The public fork branch API returned 404 when this package was prepared. This is local delivery
  evidence only, not a public branch, PR, CI run, review or merge claim, and no entry is added to
  `SUBMISSIONS.md` merely because the patch and complete receipt exist.

## `al/projective-arrows-spans`

- Patch: [al-projective-arrows-spans.patch](al-projective-arrows-spans.patch).
- Base commit: `c3f54c2e8b4c61f172fb7429e824067a355e3128`.
- Head commit: `c2a72713d06bf8be144eace20faf47026b835320`.
- Final tree hash: `79a058d651a76da1b4e000a5e5befc9d9d3703bc`.
- Patch SHA-256: `d24be4109c9183785d328c5343742555d1cf4ffdfe8f661b88af305fba2487e9`.
- Source SHA-256: umbrella `7c0dd2e7403cdc8fd3b780f48ac942381a43a6dd1fa821ae357fd4e748578e1e`;
  Arrow `3a96c95e53b3728b480ceeada0dd7d12df0f448aaa5095ba9cafb977859e012a`;
  Span `480f22563e6739fca31f127ce0dc9d938d440682f1a72033bde2c823de0d3b09`;
  Square `4447e27528edfca647926d8901878e094f538a6049b46d8acb3f6fd70e0a7be9`.
- Complete scoped receipt: [mc-3.2.1-b-full-receipt.json](../checks/mc-3.2.1-b-full-receipt.json),
  id `c2a72713d06b-20261221T230422-fdso66ll`, exact head/base/files, clean `dirty=false`,
  `ok=true` and `complete=true`; all six local stages pass, with 189 declarations and zero axiom
  violations across exactly the four selected modules. Full log:
  [mc-3.2.1-b-full-verify.log](../checks/mc-3.2.1-b-full-verify.log).
- PR description and complete Q1–Q5 block:
  [al-projective-arrows-spans-pr.md](../checks/al-projective-arrows-spans-pr.md), validated
  `description OK`; SHA-256 `5e6407f0dfdf8eea2504df0efbbc87781d7f4ace9ece533cbec155967c8a49b0`.
- Verified source/worktree: `../verify-projective-arrows-alt`, exact same head and source hashes.
- Patch content: five source commits producing four final modules (1043 lines). The last commit
  removes only the anonymous-example consumer; its mathematical modules are byte-identical to the
  accepted repair `ed9d145e5e0a594087ed47813616af27f7909d94`. The ordinary public-import consumer
  remains coordinator evidence, not a shipped declaration. Direct Direction A was rejected on Q5.
- Rebuild instruction: apply the five patches in order on the listed base, then check the resulting
  tree hash. Applying the mailbox in one `git apply` invocation skipped the final add/delete pair;
  splitting the exact mailbox without editing it and applying its five parts sequentially to a fresh
  index reproduced `79a058d651a76da1b4e000a5e5befc9d9d3703bc`. See
  [reconstruction log](../checks/mc-3.2.1-b-patch-reconstruction.log).
- No push, PR, issue, comment or external CI action was made. This is local delivery evidence only,
  and no entry is added to `SUBMISSIONS.md` merely because the patch and complete receipt exist.

## `al/properness-over-under`

- Patch: [al-properness-over-under.patch](al-properness-over-under.patch).
- Base commit: `24869322a9108e15c50b3b1279c6d286145f1907`.
- Head commit: `6d5a6071a2182f24a61fed4d0e66108f7fa5608f`.
- Final tree hash: `93bdf30b7981e2eafbbf11f96d2b8256002574fe`.
- Patch SHA-256: `13f4961a72dc2df3fefd273fba381b3d1e7eb293d42119c6a4f861f97e836274`.
- Source SHA-256: `8040e22d34aafd14495b6c5bebc861e89d92a066d8945e94e9841081041482a3`.
- Complete scoped receipt: [mc-3.3.1-b-full-receipt.json](../checks/mc-3.3.1-b-full-receipt.json),
  id `6d5a6071a218-20261221T235305-xeg7rkqq`, exact head/base/file, clean `dirty=false`,
  `ok=true` and `complete=true`; all six local stages pass, with 21 declarations and zero axiom
  violations. Full log: [mc-3.3.1-b-full-verify.log](../checks/mc-3.3.1-b-full-verify.log).
- PR description and complete Q1–Q5 block:
  [al-properness-over-under-pr.md](../checks/al-properness-over-under-pr.md), validated
  `description OK`; SHA-256 `bd563240a185a4bbacf3a86a3ac3e3b1612c39f64b12ee39b62eab1993c8f2cf`.
  Q3 is explicitly declined for unconstructed countermodels of the two general helper arguments.
- Verified source/worktree: `../verify-properness-alt`, exact same head and source hash.
- Patch content: one 134-line module defining both properness classes, their opposite equivalence,
  reusable square/class transport, and all four Over/Under instances. B was selected for this
  documented shared transport API; direct A remains a separate local alternative and is not stacked.
- Rebuild instruction: apply the patch on the listed base and check the tree hash. Coordinator
  index-only reconstruction produced exactly `93bdf30b7981e2eafbbf11f96d2b8256002574fe`; see
  [reconstruction log](../checks/mc-3.3.1-b-patch-reconstruction.log).
- No push, PR, issue, comment or external CI action was made. This is local delivery evidence only,
  and no entry is added to `SUBMISSIONS.md` merely because the patch and complete receipt exist.

## `pr/cat-presentability`

- Patch: [pr-cat-presentability.patch](pr-cat-presentability.patch).
- Base commit: `6126d8b4e2adda5ea6204123aea00939e34c7212`.
- Head commit: `801daea8a9e4da328f4f63b380de97ef158b88b4`.
- Final tree hash: `57b4cb6f93151c536cdac65aea17485beb6104fe`.
- Patch SHA-256: `ddd417cf113772ce6091913951da984a0bd00fb9ba7200af03ce8488856c8142`.
- Source SHA-256: FilteredColimit `04804eb1132ae2deaddeedb58ccbb32dca871d25280ebe694c44040e1873a0ae`;
  Universal `d9df00c6e49fb431efa8b7ca9d3329f3e11efb0f10c328896c1c323b53b10681`;
  Computation `2ad668c7193f663738ddf62eba38e1c7ff120feed14e2ded6368d7c43bbf59d8`;
  Finite `f0cfb5141cebdbc02851b77f17cdb4ad22b52532694f51f4314fc9aa18030ea7`;
  FinitePresentable `c92327a081dfababf544b7888e6267b030f495d9666e5ead05af6240c60c478f`;
  Presentable `d197a93bfd1b2e92a5dfd43738ba77dbaffd111cffbd965c6382878740ef258c`.
- Complete scoped receipt: [mc-4.3.1-a-full-receipt.json](../checks/mc-4.3.1-a-full-receipt.json),
  id `801daea8a9e4-20261222T031503-3l86n_ze`, exact head/base/files, clean `dirty=false`,
  `ok=true` and `complete=true`; all six local stages pass, with 378 declarations and zero axiom
  violations across exactly the six selected modules. Full log:
  [mc-4.3.1-a-r2-full-verify.log](../checks/mc-4.3.1-a-r2-full-verify.log).
- PR description and complete Q1–Q5 block:
  [pr-cat-presentability-pr.md](../checks/pr-cat-presentability-pr.md), validated `description OK`;
  SHA-256 `0b968a2576b07cc486c9fedf4cf15ec5bbf8ea166f2ee633d56f0514e48411e1`.
- Verified source/worktree: `../verify-cat-presentability`, exact same head and source hashes; the
  complete verifier ran in detached `../verify-cat-presentability-full-r2` at that same commit.
- Patch content: two commits producing six modules (1820 lines). The second names the walking-iso
  finiteness instance after the first full lint rejected its autogenerated underscored name. The
  failed receipt is preserved separately; the accepted mathematical statements are unchanged.
- Rebuild instruction: apply both patches in order on the listed base and check the tree hash.
  Coordinator index-only reconstruction produced `57b4cb6f93151c536cdac65aea17485beb6104fe`; see
  [reconstruction log](../checks/mc-4.3.1-a-patch-reconstruction.log).
- No push, PR, issue, comment or external CI action was made. This is local delivery evidence only,
  and no entry is added to `SUBMISSIONS.md` merely because the patch and complete receipt exist.

## `al/excellent-triad`

- Patch: [al-excellent-triad.patch](al-excellent-triad.patch).
- Base commit: `f9802ec39baeab2b2ea2a70fd4ddd52bf02e3cae`.
- Head commit: `fa7de6dd90371dcb0b26cc6a5452951f24a5df99`.
- Final tree hash: `432e0461e8df4cf156a2d45b360f358e3a2b0f61`.
- Patch SHA-256: `c576c94b6ea64c9a4abca562c2e255bbdabf926dc76bea4c9ef9c6feefa5f9c2`.
- Source SHA-256: Interior `7d2c78f494d3bae9d3d1740d7251f0b59fd5acebe29b0a4f192af032f4d5ecdc`;
  Existence `1a71eb1e8283db9b1f28d809c5afd9cff78b28fcb1c4330cb967f73d35cc76b3`.
- Complete scoped receipt: [gt-1.3.1.02-b-full-receipt.json](../checks/gt-1.3.1.02-b-full-receipt.json),
  id `fa7de6dd9037-20261222T055948-r_duutl3`, exact head/base/files, clean `dirty=false`,
  `ok=true` and `complete=true`; all six local stages pass, with 45 declarations and zero axiom
  violations. Full log: [gt-1.3.1.02-b-full-verify.log](../checks/gt-1.3.1.02-b-full-verify.log).
- PR description and complete Q1–Q5 block:
  [al-excellent-triad-pr.md](../checks/al-excellent-triad-pr.md), validated `description OK`;
  SHA-256 `ca0adb85ee20552cfd9bd2caf740b135ce4d73471c3ccf6642bc8f9e3064909e`.
  Q3 explicitly declines exhaustive typeclass-minimality justification.
- Verified source/worktree: `../verify-excellent-triad-alt`, exact same head and source hashes; the
  complete verifier ran in detached `../verify-excellent-triad-full` at that commit.
- Patch content: two commits producing two modules (690 lines). The second is the coordinator-tested
  Q5 repair left uncommitted by m2, splitting the 90-line approximation into private documented
  helpers with a 48-line maximum. The rejected direct A candidate is not stacked with this package.
- Rebuild instruction: apply both patches in order on the listed base and check the tree hash.
  Coordinator index-only reconstruction produced `432e0461e8df4cf156a2d45b360f358e3a2b0f61`; see
  [reconstruction log](../checks/gt-1.3.1.02-b-patch-reconstruction.log).
- No push, PR, issue, comment or external CI action was made. This is local delivery evidence only,
  and no entry is added to `SUBMISSIONS.md` merely because the patch and complete receipt exist.

## `pr/ball-exterior-compact`

- Patch: [pr-ball-exterior-compact.patch](pr-ball-exterior-compact.patch).
- Base commit: `f37dc3d0950ab157386efe9387f2420642186724`.
- Head commit: `004d5f59e63e05ab3f2fb6de42ec61b3478e47b7`.
- Final tree hash: `bceea25ea806994eba27277110b3e81dac0a3969`.
- Patch SHA-256: `ba0c53b0e1dc8a887768bd3a4d54a239670cf8b7af10ca769d5164754b3c4ae6`.
- Source SHA-256: `687fb9a47d9bd96695251314622e4be7e1bbc52a6d0f9079b08d91a2ed216217`.
- Complete scoped receipt: [gt-1.2.02-a-full-receipt.json](../checks/gt-1.2.02-a-full-receipt.json),
  id `004d5f59e63e-20261222T065723-4_d7idll`, exact head/base/file, clean `dirty=false`,
  `ok=true` and `complete=true`; all six local stages pass, with 34 declarations and zero axiom
  violations. Full log: [gt-1.2.02-a-full-verify.log](../checks/gt-1.2.02-a-full-verify.log).
- PR description and complete Q1–Q5 block:
  [pr-ball-exterior-compact-pr.md](../checks/pr-ball-exterior-compact-pr.md), validated
  `description OK`; SHA-256 `1410e250c5f1fbc0f72cd2cefdc821f47e30f8237fb79bb4cab215a4c25f0969`.
- Verified source/worktree: `../verify-ball-exterior-compact`, exact same head and source hash;
  the complete verifier ran in detached `../verify-ball-exterior-compact-full` at that commit.
- Patch content: one five-line subtype wrapper in the canonical ball-exterior module. A was selected
  for its nonempty-and-compact PUnit consumer and documented failed global-instance forms; B is an
  equivalent local alternative and is not stacked.
- Rebuild instruction: apply the patch on the listed base and check the tree hash. Coordinator
  index-only reconstruction produced `bceea25ea806994eba27277110b3e81dac0a3969`; see
  [reconstruction log](../checks/gt-1.2.02-a-patch-reconstruction.log).
- No push, PR, issue, comment or external CI action was made. This is local delivery evidence only,
  and no entry is added to `SUBMISSIONS.md` merely because the patch and complete receipt exist.

## `pr/ball-exterior-connected`

- Patch: [pr-ball-exterior-connected.patch](pr-ball-exterior-connected.patch).
- Base commit: `1bdd5e16ef6a897e8ad9b7de873fcd610f6d9515`.
- Head commit: `607ce430a898ee716866d2f3226c26d6baaf960d`.
- Final tree hash: `6b0df6801f3809870f063d60c5b043a34a2299e8`.
- Patch SHA-256: `0d371110c9f38a21d55b51536c90b1860001144ef07359b38cbb3ecce1cd7e37`.
- Source SHA-256: `c159b3f8121e448e35918d7b43a3bcd523a4f2cfc718fd603b46c45104e8822d`.
- Complete scoped receipt: [gt-1.2.03-a-full-receipt.json](../checks/gt-1.2.03-a-full-receipt.json),
  id `607ce430a898-20261222T085017-kriveayc`, exact head/base/file, clean `dirty=false`,
  `ok=true` and `complete=true`; all six local stages pass, with 34 declarations and zero axiom
  violations. Full log: [gt-1.2.03-a-full-verify-rerun.log](../checks/gt-1.2.03-a-full-verify-rerun.log).
- PR description and complete Q1–Q5 block:
  [pr-ball-exterior-connected-pr.md](../checks/pr-ball-exterior-connected-pr.md), validated
  `description OK`; SHA-256 `7e94e5a233ff865d67cd4198d5304d43f76a8b89ccb3673a05a42275d843d96c`.
  Q3 explicitly declines independent counterexamples for `ProperSpace E`, `T2Space X` and `0 < r`.
- Verified source/worktree: `../verify-ball-exterior-connected`, exact same head and source hash;
  the complete verifier ran in detached `../verify-ball-exterior-connected-full` at that commit.
- Patch content: one 18-line direct frontier-and-sphere connectedness proof with an explicit boundary
  witness. The radial/annular alternative is valid but remains an unverified local alternative.
- Rebuild instruction: apply the patch on the listed base and check the tree hash. Coordinator
  index-only reconstruction produced `6b0df6801f3809870f063d60c5b043a34a2299e8`; see
  [reconstruction log](../checks/gt-1.2.03-a-patch-reconstruction.log).
- No push, PR, issue, comment or external CI action was made. This is local delivery evidence only,
  and no entry is added to `SUBMISSIONS.md` merely because the patch and complete receipt exist.

## `al/ball-exterior-sphere`

- Patch: [pr-ball-exterior-sphere.patch](pr-ball-exterior-sphere.patch).
- Base commit: `0c107738cf41dbb01542771565f7d1bd4499418c`.
- Head commit: `882681f7977d46758b68f32ebc3c589ca110375d`.
- Final tree hash: `9fa36f38045e2c394d84aeb31b684be35250ebb8`.
- Patch SHA-256: `5df1d08ec58beeaca86944221e2975fa38f5705e819d95dc7572a7657010097a`.
- Source SHA-256: BallExterior `76c9f1db4a05502d9a1ae56757dc1e5166f4bf7cc9c24a9aa902dd9bc0701cdf`;
  BicollarSide `76d9a2522e64180efa53cfe66abfeb9b6746a0923fcb4c1949ba66b10d95dc38`.
- Complete scoped receipt: [gt-1.2.04-b-receipt.json](../checks/gt-1.2.04-b-receipt.json), id
  `882681f7977d-20261222T102021-1zluhd6v`, exact head/base/files, clean `dirty=false`, `ok=true`
  and `complete=true`; all six local stages pass, with 121 declarations and zero axiom violations.
  Full log: [gt-1.2.04-b-full-verify.log](../checks/gt-1.2.04-b-full-verify.log).
- PR description and complete Q1–Q5 block:
  [pr-ball-exterior-sphere-pr.md](../checks/pr-ball-exterior-sphere-pr.md), validated
  `description OK`; SHA-256 `708f594a327a44fd762189413078cb5e592af3ad4aa8edf1c2f39001fdc38626`.
- Verified source/worktree: `../verify-ball-exterior-sphere-alt`, exact same head and source hashes;
  the complete verifier ran in detached `../verify-ball-exterior-sphere-full` at that commit.
- Patch content: one commit modifying two modules (199 insertions, three deletions). B constructs
  an actual radial boundary-sphere `Diffeomorph` and a general zero-slice smoothness lemma. It was
  selected over the larger normalized-preimage A proof with stronger generic hypotheses; A remains
  an accepted local alternative and is not stacked.
- Rebuild instruction: apply the patch on the listed base and check the tree hash. Coordinator
  index-only reconstruction produced `9fa36f38045e2c394d84aeb31b684be35250ebb8`; see
  [reconstruction log](../checks/gt-1.2.04-b-patch-reconstruction.log).
- No push, PR, issue, comment or external CI action was made. This is local delivery evidence only,
  and no entry is added to `SUBMISSIONS.md` merely because the patch and complete receipt exist.

## `al/ball-exterior-embedding`

- Patch: [al-ball-exterior-embedding.patch](al-ball-exterior-embedding.patch).
- Base commit: `0147d8665127319bb41bc35528494e8f81dd9ced`.
- Head commit: `9aff98b9791635d10ae18a9ace15a661b5e1bfd1`.
- Final tree hash: `d2576eff625b2243949b8a40081cbda22c6cd1ab`.
- Patch SHA-256: `7df468bf2ac893069ebb4a0de18b51f9520d5965a5c5ca0b3fe7ad276d5420ab`.
- Source SHA-256: BicollarSide `35c2966ba86c8ec50f774aadf3117f836d8b7d7eb31fe1c0e296326d3d31a25e`;
  ModelChange `936df69bf345d13677c79610acdcc8286a3085da5937818cd2684f9edb6cbb65`;
  Boundary/BallExterior `5829886cb9cb72e4910092a63ebbf37a53c184a2f00b532bb97073b1482d2ace`;
  Boundary/BallExteriorEmbedding `f8bff610ec45a8a6f4e0c38b0d1141c7fa39ee01baf11fff67dcd7711fc695d3`;
  Examples/BallExteriorEmbedding `12db745e36b89c896face82ece08b8687e07491f45c69010fde0922244780354`.
- Complete scoped receipt: [gt-1.2.07-b-full-receipt.json](../checks/gt-1.2.07-b-full-receipt.json),
  id `9aff98b97916-20261222T115959-4hwmj47j`, exact head/base/files, clean `dirty=false`, `ok=true`
  and `complete=true`; all six local stages pass, with 136 declarations and zero axiom violations.
  Full log: [gt-1.2.07-b-full-verify.log](../checks/gt-1.2.07-b-full-verify.log).
- PR description and complete Q1–Q5 block:
  [al-ball-exterior-embedding-pr.md](../checks/al-ball-exterior-embedding-pr.md), validated
  `description OK`; SHA-256 `8eb55a45d385f198e8734bd93b1a488d1cbd94c58be5f85f7aec15bc458b489c`.
- Verified source/worktree: `../verify-ball-exterior-embedding-alt`, exact same head and source
  hashes; the complete verifier ran in detached `../verify-ball-exterior-embedding-full` at that
  commit.
- Patch content: one commit modifying five modules (398 insertions, three deletions). B supplies a
  general side-of-bicollar smooth-embedding theorem, canonical model-change lemmas, the exact
  ball-exterior embedding and relative slice, and a separate Examples consumer. A's specialized
  one-file proof remains an accepted alternative and is not stacked.
- Rebuild instruction: apply the patch on the listed base and check the tree hash. Coordinator
  index-only reconstruction produced `d2576eff625b2243949b8a40081cbda22c6cd1ab`; see
  [reconstruction log](../checks/gt-1.2.07-b-patch-reconstruction.log).
- No push, PR, issue, comment or external CI action was made. This is local delivery evidence only,
  and no entry is added to `SUBMISSIONS.md` merely because the patch and complete receipt exist.

## `pr/ball-exterior-boundary-sum`

- Patch: [pr-ball-exterior-boundary-sum.patch](pr-ball-exterior-boundary-sum.patch).
- Base commit: `0147d8665127319bb41bc35528494e8f81dd9ced`.
- Head commit: `25a9f5b70dec6607beb369f754197301a4a00a32`.
- Final tree hash: `c9f42cf7e5dc927aaff994fd27889f9d4627ba0f`.
- Patch SHA-256: `aa290552b6353a2f8a77a10a6434df763e516b6fcda31992b0519a2d9078d40e`.
- Source SHA-256: `d54b1431951d56907d01477a69fc10e2224cf20e1b0db14934cd0ebf6b5bf3c9`.
- Complete scoped receipt: [gt-1.2.08-a-full-receipt.json](../checks/gt-1.2.08-a-full-receipt.json),
  id `25a9f5b70dec-20261222T151752-04xqoho5`, exact head/base/file, clean `dirty=false`, `ok=true`
  and `complete=true`; all six local stages pass, with 132 declarations and zero axiom violations.
  Full log: [gt-1.2.08-a-full-verify.log](../checks/gt-1.2.08-a-full-verify.log).
- PR description and complete Q1–Q5 block:
  [pr-ball-exterior-boundary-sum-pr.md](../checks/pr-ball-exterior-boundary-sum-pr.md), validated
  `description OK`; SHA-256 `babccd4d863b4f83c75d15dbec6c7c9679726b1434d1f3a7d985c5563744131d`.
- Verified source/worktree: `../verify-ball-exterior-boundary-sum`, exact same head and source hash;
  the complete verifier ran in that same clean selected worktree after its build outputs were
  removed.
- Patch content: one 947-line module constructing the direct two-region atlas and actual two-summand
  boundary `Diffeomorph`. A was selected over the larger three-module lifted-open-piece alternative;
  B was repaired to remove its independent GT1.2.04 declaration and remains an accepted alternative,
  not stacked with this package.
- Rebuild instruction: apply the patch on the listed base and check the tree hash. Coordinator
  index-only reconstruction produced `c9f42cf7e5dc927aaff994fd27889f9d4627ba0f`; see
  [reconstruction log](../checks/gt-1.2.08-a-patch-reconstruction.log).
- No push, PR, issue, comment or external CI action was made. This is local delivery evidence only,
  and no entry is added to `SUBMISSIONS.md` merely because the patch and complete receipt exist.
