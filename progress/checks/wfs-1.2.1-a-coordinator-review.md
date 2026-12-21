# Coordinator review — WeakFactorizationSystems §1.2.1, Direction A

Accepted locally on 2026-12-21 as a complete direct Hovey transposition proof. Branch
`pr/wfs-two-variable-calculus`, commit `60875b2b462738e6985b6587c5becb5173085153`, base
`08f33bc6416fc0dd0d21d5d737bf199d45341239`. The two new files are the 96-line
`TauCeti/CategoryTheory/LiftingProperties/PushoutProduct.lean` and its 58-line public example.
Source SHA-256 is `e325504b5d38f37d8334477cc81a96180fc9317bcb1e3eae0002e767a60d9cce`;
consumer SHA-256 is `c2ae8dba4d8e71d2efea706ba2a78443952136224d6220c72c6f596df2581d8c`.

`llp_rlp_llp_pushoutObjObjι` takes the actual `F ⊣₂ G` and `F.flip ⊣₂ H`, explicit functions
choosing `F.PushoutObjObj`, `G.PullbackObjObj` and `H.PullbackObjObj` corners, and the generator
hypothesis. The helper performs the first-variable closure through `H`; the main theorem reuses
that mixed result and transposes through `G` for the second independent closure. Generator
membership is applied directly to every map in `K.rlp`, yielding exactly `K.rlp.llp sq.ι` for
arbitrary closure maps. The corner functions are explicit data, with no global limit, monoidal,
model-category, smallness or accessibility typeclasses and no dependency on open PR #59146.

Independent hash-pinned warning-fatal replay and copied main/consumer compilation passed at the rc2
pin. Selected named build of both modules passed **1840 jobs**. The ordinary consumer imported the
coordinator artifact first on `LEAN_PATH` and exercised both closure maps and a subsequent
nontrivial transposition. Both principal axiom reports contain only
`propext`, `Classical.choice`, `Quot.sound`. The official native checker on fresh coordinator
artifacts checked both changed modules, **2 declarations total, zero violations**. Logs are
`wfs-1.2.1-a-coordinator-{replay,consumer,axioms,hashes}.log`.

No full verifier or external result is claimed. m2 remains active on its independent property-level
proof. Delivery selection and full verification will follow after that route or a stopping decision.
