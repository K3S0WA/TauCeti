# MC §5.2.2 Direction B — coordinator acceptance

Accepted `4eba10af6a2e9cedde183f0556890c3c82bd377e` over
`96e01e121d6bd56d136dd72b24604d352b8621b9`, on `al/path-object-criterion`.
The sole 219-line library file is byte-identical to the submitted source.

The cylinder argument uses the initial-object lift to obtain `s`, then the cylinder lift to
obtain `h`. Retraction identities and two-out-of-three make both cylinder endpoint maps weak;
the endpoint equations make `h` and `Qf ≫ s` weak. The middle-map helper uses localization for
two-out-of-six, followed by two-out-of-three, and proves `Vf` weak. No saturation assumption is
introduced.

The path statement has exactly the non-functorial replacement compatibility
`ψ X ≫ Rα = α ≫ ψ Y`, the diagonal factorization and both right-lifted WFS pairs. Its proof
applies the cylinder result to `U.op`, with `opProdIsoCoprod` for the fold/diagram identity and
`HasLiftingProperty.iff_unop` for the lifting premise. Fibrancy/cofibrancy and fibration/
cofibration dualize as required. There is no accessibility, local-presentability or functorial
strengthening. The five-class corollary is obtained through `exists_rightInduced_iff`.

Independent checks on the exact clean head:

- One-file `+219` scope, hashes, forbidden constructs, actual long lines and spans (maximum 50).
- Named `--wfail` build: **1,920 jobs, pass**.
- Warning-fatal source and ordinary-import consumer: pass.
- Three principal axiom reports: exactly `propext`, `Classical.choice`, `Quot.sound`.
- Native LocalAxioms: **8 declarations, zero violations**.
- Exact-base scoped lint: **8 declarations, 13 environment linters, no findings**.

The swarm was closed solved and the unselected direct route was stopped. No full verifier,
external CI, push, PR, issue or comment is claimed.
