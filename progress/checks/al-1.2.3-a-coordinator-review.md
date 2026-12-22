# AccessibleLimits §1.2.3 Direction A — coordinator acceptance after repair

Accepted repaired commit `bd6dc323762c944e2d155c7db0f1e83159b2da93` on
`pr/equifier-presentable`. Its parent is rejected `e47c7172f0c4be707f9bd8a59566788609e0ff6a`,
based on `661545c04d8c764ecd85004da8a0da5f110e7a30`. The only file changed from that base is
`TauCeti/CategoryTheory/Presentable/EquifierFactorization.lean`, now 650 lines with SHA-256
`6505c1cf2b516a7b779b40b52a55e3b5da900879f5802afb7bc58f5bec6d02cf`.

The repair diff contains exactly 19 inserted and 9 deleted formatting lines at the nine locations
in the first rejection. No declaration, hypothesis or proof content changed. The previously reviewed
explicit dense equalizing-chain construction and exact public statement therefore remain intact:
arbitrary infinite `lam < κ`, only `F` preserving presentables, named chain/factorization data, and
the exact `f = g ≫ h` conclusion without a §1.2.4 shortcut.

Fresh independent checks on the repaired bytes all passed:

- actual TauCetiTools `long_lines.py` on both module and consumer;
- exact-byte warning-fatal replay and the **2,594-job** named build;
- ordinary-import consumer covering the named fields, existential corollary and `equifier φ φ`;
- exact-signature/principal axiom replay containing only `propext`, `Classical.choice`, `Quot.sound`;
- native LocalAxioms on **284 compiled declarations, zero violations**;
- one-file TauCeti-only scope, clean worktree, `git diff --check`, no forbidden constructs, maximum
  **100 columns**, and 51 declarations with maximum raw span **38**.

The rejected head and first failure evidence remain separately preserved. This acceptance is
selected local evidence, not full verification or external CI. Direction B is selected for
integration because its 577-line construction is shorter and it exposes a three-lemma public API
around named factorization data; Direction A remains an accepted independent alternative and is not
stacked with B. `smxz0wx69` ended solved with both alternatives accepted at 2026-12-22T20:02:40Z.
