# MC §4.1.1 integrated A — coordinator review

Integrated accepted A unchanged as `b589c2a55aff613ab7e0b10454f78a88fe3bea4e` on
`programme`, a cherry-pick of `e6186e045381e349e54a6e48b28e6de91e58aa7b` onto
`fbab3e493ec96a487982499312189ecd5e1bcbe4`. All three source blobs match A exactly. The final
scope is the same 347 additions and one deletion; no B file is included.

The integrated replay confirmed exact parent/scope/hashes and passed actual long_lines.py, the
2,742-job `--wfail` build, all three warning-fatal replays, native LocalAxioms **91/0**, 16
allowlisted ordinary-import axiom reports, focused isModule, declaration spans, and exact-base
scoped lint at `fbab3e493ec` (91 declarations, 14 documentation checks, 13 environment linters,
no findings). The final worktree is clean.

A is selected as the smaller unblocked proof. B `bcddbcd2c3e1d9ac1777168f36452d2ffbaa602d`
is preserved as an accepted local named-data alternative but is not integrated or stacked.
No full verifier, external CI, push or PR is claimed.
