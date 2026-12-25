# P1c direction B status and obstruction

Head: `1a47ab1604e66a715682a16af34a42c25e804133` on `pr/cell-filtered-presentation`, exact allocated base `b25e835fdbc46b6a629f9bb8b8de08bf6a09becc`.

## Completed and checked

- `5f9d3a4c416`: bounded subcell arrows, canonical total maps and filtered arrow colimits.
- `d1499056278`: direct flattened `pushouts I` presentations of selected-cell arrows, shortness by injection into `d.cells × Fin 2 ⊕ PUnit`, and presentability of stages/targets.
- `36b32876a11`: arbitrary attachment transport into staged unions and the original-arrow colimit comparison.
- `ffa84116014`: componentwise bottom/target finality criterion.
- `fed32720d76`: strict selected-cell data and objects, the strict category, and full strict-morphism rigidity by transfinite induction. This repairs the weak-Hom attachment-compatibility gap without dependent casts or `HEq`.
- `fcaf30f724c`, `1a47ab1604e`: long-line and naming cleanups.

Changed sources (nine files, +1114 lines): `TransfiniteComposition/Flattening.lean`, `CellSubcomplex.lean`, `CellSubcomplex/Union.lean`, `CellSubcomplex/Filtered.lean`, `CellSubcomplex/FilteredConsumer.lean`, `CellSubcomplex/Short.lean`, `CellSubcomplex/ShortConsumer.lean`, `CellSubcomplex/Strict.lean`, `CellSubcomplex/StrictConsumer.lean`.

Checks at the final head:

- Named `lake build --wfail` for all nine modules: PASS, 2672 jobs.
- All nine warning-fatal exact-source replays: PASS.
- Actual TauCetiTools `long_lines.py`: PASS.
- Exact-base scoped lint: PASS; 9 modules, 527 declarations, 101 documentation checks, 13 environment linters, no findings; diff +1114/-0.
- Native LocalAxioms: PASS, 527 declarations, 0 violations.
- Focused compiled-artifact isModule: PASS, 9/9.
- Fifteen ordinary-import `#print axioms` reports: every report is exactly `propext`, `Classical.choice`, `Quot.sound`.
- Conservative declaration-span maximum: 48. Forbidden-construct scan and `git diff --check`: PASS. Clean tree.
- The canonical `lake test` native phase passed 527/0, then the separate unscoped module audit failed on unrelated unbuilt modules (`82897 of 82943` artifacts absent). The focused 9-module audit passed, so this is not counted as a failure of the changed content.

## Remaining mathematical obstruction

Simpson Corollary 8.7.7 is not proved. In particular, there is no construction of a κ-filtered exhaustive bounded selected-cell family. The terminal-cell attaching-map stabilization and bounded/cofinal limit cases remain unformalized. The shortness and arrow-colimit comparison results are prerequisites only, not a substitute for this theorem.

An attempted strict staged-union constructor exposed dependent-witness alignment failures: the union uses `Classical.choose` for a selected member, whereas `toUnion` uses the member supplied by the caller. Representative exact output from that unfinished replay was:

```
error: unknown metavariable '?_uniq.28476'
Note: The target expression is not type-correct under the `implicit` transparency level...
Full error:
  Application type mismatch: The argument
    Exists.intro a ha
  has type
    ∃ a, j ∈ ((D ⋙ forget).obj a).cells
  but is expected to have type
    j ∈ (union D).toSubcell.cells
```

The same unfinished construction also produced, at `StrictHom.toUnion`:

```
error: Application type mismatch: The argument
  (toUnion (D.comp StrictObject.forget) a).cells
argument has type
  ((D.comp StrictObject.forget).obj a).Hom (union (D.comp StrictObject.forget))
but function has type
  (toHom : (D.obj a).toSubcell.Hom (StrictObject.union D).toSubcell) → ...
```

The incomplete strict-union declarations were removed rather than retained with `sorry` or exposed as a conditional Corollary 8.7.7. These are construction/elaboration obstructions, not a mathematical counterexample to Simpson. No full PGM theorem, Proposition 9.9.3, full verifier, push, PR, issue, or comment is claimed.
