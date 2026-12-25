# P1c direction A status and obstruction

Head: `cbf925d77ff22388f3d17d6e65400ed34c60b226` on `al/cell-filtered-presentation`, base `b25e835fdbc46b6a629f9bb8b8de08bf6a09becc`.

Completed: short flattened cell presentations and cardinality/presentability bounds (`74f4a7044a0`), filtered staged-union arrow colimits and final comparison (`77f7562f9ff`), and pushout-associativity base-change of attachment squares (`cbf925d77ff`).

Not completed: the κ-filtered exhaustive small-subcomplex family or Simpson Corollary 8.7.7. The direct Simpson induction still needs a base-extension subdiagram (Lemma 8.7.1) and the terminal-cell successor construction. I attempted to package base extension with `Under.pushout`; the compiled associativity lemma is retained, but the full subdiagram did not elaborate and no conditional version is claimed.

Representative exact failures from the last base-extension replay (module `TauCeti/CategoryTheory/SmallObject/CellSubcomplex/Extension.lean`, before removing the unfinished code):

```
error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  Under.Hom.right (𝟙 ?U)
in the target expression
  d.F.map φ ≫ Under.Hom.right (Under.homMk (s.ι.app k) ⋯) =
    Under.Hom.right (Under.homMk (s.ι.app j) ⋯) ≫ Under.Hom.right (((Functor.const J).obj (Under.mk (s.ι.app ⊥))).map φ)
```

```
error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  (Under.forget ?m.320).map ?m.323
in the target expression
  pushout.inl (d.F.map (homOfLE ⋯)) g ≫
      (Under.forget Z).map
          (Under.homMk
            (pushout.desc (d.F.map φ ≫ pushout.inl (d.F.map (homOfLE ⋯)) g)
              (pushout.inr (d.F.map (homOfLE ⋯)) g) ⋯) ⋯ ≫
        pushout.desc (d.toOriginal.app k) (z ≫ h.F.map (homOfLE ⋯)) ⋯ =
    pushout.inl (d.F.map (homOfLE ⋯)) g ≫ pushout.desc (d.toOriginal.app j)
      (z ≫ h.F.map (homOfLE ⋯)) ⋯ ≫ h.F.map φ
```

```
error: unsolved goals
...
⊢ d.F.map (homOfLE ⋯) = d.F.map (homOfLE ⋯) ≫ d.F.map (homOfLE ⋯)
```

```
error: tactic execution is stuck, goal contains metavariables
  ∀ (j : J),
    ((Under.pushout g ⋙ Under.forget Z).mapCocone (d.baseUnderCocone { pt := d.target, ι := d.incl })).ι.app j ≫
        (Iso.refl
            ((Under.pushout g ⋙ Under.forget Z).mapCocone
              (d.baseUnderCocone { pt := d.target, ι := d.incl })).pt).hom =
      { pt := pushout d.arrow g, ... }.ι.app j
```

These are elaboration/API obstructions in the unfinished constructor, not a mathematical counterexample to Simpson. The incomplete `baseChange`, `baseChangeHom`, `baseUnderCocone`, and `baseUnderPrefixCocone` declarations were removed rather than retained with `sorry` or as a conditional theorem.
