# MC §2.3.2 Direction A — coordinator lint review

Candidate: `9796e90ddf216343434a7acda127a56248de7e23` on
`pr/model-structure-uniqueness`, based on `e986486508deff72f3ed1ca546eb663a94c6f64e`.
Core SHA-256 `21b6dbaa4f8e2f0810cd6cf33dc47bf1daa7e7b12279a2a8b5b9f0752df23c62`;
consumer SHA-256 `a0e0f74986cf7769721ebc3929a78c9aafeafd5f0609f9ec79e331e9f9187a49`.

## Mathematical review

The 392-line core retains two arbitrary explicit model structures and only the cofibration and
fibrant-object equalities. It transports very good cylinders, transfers precomposition bijections
between homotopy-class quotients, uses localization/coyoneda for the converse weak-equivalence
criterion, and reduces arbitrary maps along the source model's cofibrant-resolution square. It
then proves weak-equivalence equality, recovers fibrations using `trivialCofibrations_rlp`, and
handles all three data-class fields in the final structure equality. No extra fibration-equality
or bifibrant-replacement premise occurs. This mathematical route passed inspection; no gap was
found in the reviewed core.

## Checks that passed

- Actual `long_lines.py` and exact two-file `git diff --check`;
- both hash-pinned warning-fatal source replays;
- the **4,288-job** two-module `--wfail` build;
- all **18** principal axiom reports, only `propext`, `Classical.choice`, `Quot.sound`;
- native LocalAxioms, **28 declarations/zero violations**, including compiled module flags.

The member's first lint used upstream main and failed irrelevant whole-programme guards. The
coordinator used the exact allocated base, yielding a two-file, +476-line scope.

## Blocking findings

Correct-base scoped lint reports:

```text
synTaut HomotopicalAlgebra.ModelStructureUniquenessConsumer.cofibrations_eq: LHS equals RHS syntactically
synTaut HomotopicalAlgebra.ModelStructureUniquenessConsumer.fibrantObjects_eq: LHS equals RHS syntactically
synTaut HomotopicalAlgebra.ModelStructureUniquenessConsumer.weakEquivalences_eq: LHS equals RHS syntactically
```

These are genuine consumer lint failures. The two consumer terms reduce to the same canonical
model structure. The repair should keep the general theorem unchanged and apply both conclusions
in one non-tautological consumer conjunction with local `hcof`/`hfib` proofs, without separate
reflexive public declarations or a redundant duplicate conjunction/standalone API. Re-run the
exact-base lint on the revised commit. This candidate is not accepted at the current head.
