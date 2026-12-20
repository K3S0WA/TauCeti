# Fork-sync publication retry — 2026-12-20

At the next milestone after Luuk's synchronization notice, the configured connected-fork fetch was
run before any proof-branch push. It returned **fetched, 6,365 bytes, oid
`c56d11703a4ecee25d7a6158511799381da786a6`**. That ref, `omm/main`, equals the local primary
upstream ref `tauceti/main` at the same full commit. Thus the fork's current-main state no longer
requires uploading the old missing-upstream history for these branches. Local `programme` was clean
at `e45e4c046c21b23bc319a4dd0309b65ad1ee2f39`; the AL proof run was not stopped or restarted.

The four requested branches were attempted **one at a time, in the requested order**. Each proof
branch first had a direct public-ref 404 check, so `expected_remote=""` enforced new-branch-only
creation rather than a history rewrite. Public `programme` was directly read as
`c70e5c16b6c81faefde35dba3325015a8aaf8a3b`, checked actually to be an ancestor of local head, and
used an ordinary non-force fast-forward update.

| Attempt | Exact intended local head | Connector result | Actual public ref read afterward |
|---|---|---|---|
| `pr/quillen-adjunctions-r1` | `23325fdaa1db8695ed3a283ebbee5bf6301f1c66` | `github_unavailable` timeout | HTTP 404 |
| `pr/accessibility-completeness` | `2133084d0fb1198ece4d711aef24b274d54258bb` | `github_unavailable` timeout | HTTP 404 |
| `pr/algebraic-algebra-double` | `e59d31ca6e2d6210c79f7c9636df84de68dc8d05` | `github_unavailable` timeout | HTTP 404 |
| `programme` | `e45e4c046c21b23bc319a4dd0309b65ad1ee2f39` | `github_unavailable` timeout | still `c70e5c16b6c81faefde35dba3325015a8aaf8a3b` |

The exact error for every call was:

```text
service_error: github_unavailable: the platform's git did not finish in time
```

The direct public-ref JSON responses before and after each attempt are retained in this directory.
The connector's local list of branches and object IDs is not evidence of publication. No candidate
is newly submitted, no `SUBMISSIONS.md` entry was added, no PR, issue or comment was opened, and no
external CI/review/merge is claimed. No alternative transport, force push, history rewrite or
candidate-source mutation was used to evade the transport failure. Source branches, worktrees,
receipts and protected commits are unchanged. Disk at completion was approximately 25 GiB free; no
build was started for these operations.
