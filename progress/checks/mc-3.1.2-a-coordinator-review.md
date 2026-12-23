# MC §3.1.2 Direction A — coordinator acceptance

Accepted `aecb9573c0ee3c109d9bfae7e5dc4c4cfca35b47` on
`pr/homotopy-colimit-invariance`, based on `51a5676c9f529878d9a8dce22d9cd0f0d9d1b4df`.
The exact +301 two-file change has core SHA-256
`33d4ca7c020691cc676aca60423396e8ee99f49772fbdf7051a93d1188846b42` and consumer SHA-256
`9b6c297f068ff55eae462c4309b53f785b935a1646a1c1afbefd0ac5b187fdc1`.

The arbitrary-localization precompose and extend iff theorems prove both diagram-level and
point-level invariance. `comparisonIso` has desc-based forward/inverse maps and both inverse
equations, with forward/reverse cocone compatibility and uniqueness of a compatible isomorphism.
The consumer applies actual levelwise transport and point extension, with two explicit exhibited
cocones in `Discrete PUnit`.

Independent replay passed actual `long_lines.py`, both warning-fatal replays, the **2,220-job**
build, all **27** principal axiom reports (only `propext`, `Classical.choice`, `Quot.sound`),
native LocalAxioms (**78 declarations/zero violations**), and exact-base scoped lint
(**77 declarations/13 environment linters/no findings**). Declaration spans are at most 30.
The exact two-file TauCeti-only diff and clean worktree pass. A coordinator file-order mismatch
was corrected and the complete replay rerun successfully.

A is integrated as `5e04fa05a03b740871696bfccbbb82edc3f72fc8`; its ordinary named build
completed **2,220 jobs** and both integrated warning-fatal replays pass. This is local acceptance
and integration, not full verification or external CI. B remains an independent accepted
alternative.
