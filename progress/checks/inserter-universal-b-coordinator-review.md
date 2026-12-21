# Coordinator review — AccessibleLimits §2.1.6, Direction B

## Result

Accepted locally on 2026-12-21 as a second, independent categorical proof of the universal property
of inserters. Ultramath run `smxx28ooc` has ended solved with two accepted alternatives. Direction A
is the direct object-level `functorEquiv` at `2762dcd8dadca3b0a42af6e5da2f30e6a90cb398`; this
Direction B supplies the explicit cone-category equivalence. Neither candidate has a full verifier
receipt or external submission, PR, CI run or review.

## Exact candidate

- Branch/worktree: `al/inserter-universal-cones`, `../verify-inserter-universal-cones`.
- Base: `158368fae077f8a205ba5e719301c313f12b12de`.
- Commit: `b11d14698e2c7fc3fe82a2333349a339873725f3`.
- Only change: `TauCeti/CategoryTheory/Inserter/UniversalProperty.lean`, 181 added lines.
- Source SHA-256, identical in the submitted copy, committed blob and coordinator copy:
  `37001800e595b027d2bb290ef56c49af0f992149a09988cc2682af2036506186`.
- Public consumer SHA-256: `6c07331173a01cf303914d3d0df704a64bab434a699c444fefc88cbc77ee71fc`.
- One-commit patch SHA-256: `c27bfeb9a28671530a800eb33d93ecf6408cb120d2568caeb86ca5fc14b8c8a7`;
  archived as `progress/patches/al-inserter-universal-cones.patch`.
- Pins: Lean `4.38.0-rc2`, Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
- Worktree clean before and after the coordinator replay.

The member reused Direction A's dependency packages by symlink after the explicit coordinator
clearance in A's accepted verdict. Candidate outputs were written in B's assigned worktree; no second
full cache was installed.

## Statement and mathematical audit

The canonical source is `ModelCategoryTheory/AccessibleLimits/README.md:206–207`, cached roadmap
commit `ef656da7170baea893ca0641044504b6c0f326f9`. It asks for the universal property relating
functors into the inserter to `(H, η)` pairs. The declaration

```lean
CategoryTheory.Inserter.universalProperty (F G) :
  Cone F G X ≌ (X ⥤ Inserter F G)
```

is an explicit equivalence of categories satisfying the task's permitted categorical form. Here

```lean
abbrev Cone (F G : C ⥤ D) (X : Type*) [Category* X] :=
  Inserter ((whiskeringRight X C D).obj F) ((whiskeringRight X C D).obj G)
```

so a cone object consists precisely of `H : X ⥤ C` and `η : H ⋙ F ⟶ H ⋙ G`. A cone morphism is a
natural transformation `α : H ⟶ H'` satisfying the actual compatibility equation
`whiskerRight α F ≫ η' = η ≫ whiskerRight α G`. No accessibility, finality or cardinal premise is
present.

The forward `lift` uses `(H.obj x, η.app x)` and `H.map f` with `η.naturality f`. `liftFunctor` lifts
a cone morphism using `NatTrans.congr_app α.comm x`, retaining the inserter-square equation rather
than discarding it. The inverse `toCone` extracts `J ⋙ proj F G` and `whiskerLeft J (τ F G)`;
`toConeFunctor` uses right whiskering by `proj`, with compatibility supplied by the components of
`Inserter.comm`.

The unit at a cone is an isomorphism whose underlying natural transformation has identity components;
its compatibility with `η` follows by identity-composition laws. The counit at an arbitrary functor
`J` is a natural isomorphism whose component at `x` is `Inserter.mkIso` of the identity on
`(J.obj x).obj`. Its arbitrary-map naturality recovers `(J.map f).hom`. Both outer naturality laws
and the equivalence triangle are proved explicitly. Thus the submission contains exact inverse and
reconstruction data, not only a fully faithful embedding or an informal universal-property claim.
There is no `sorry`, new axiom, `native_decide`, forbidden option, choice-based preimage or hidden
premise.

## Independent coordinator checks

All Lean invocations used the pinned `tauceti.py --repo ../verify-inserter-universal-cones` wrapper,
never system Lean. The source was copied into a separate coordinator review directory and
hash-pinned before and after replay.

1. Warning-fatal whole-file elaboration of the copied source — **PASS**.
2. Named-module compilation from that copy with `-R`, producing fresh coordinator artifacts —
   **PASS**. Both outcomes are recorded in `inserter-universal-b-coordinator-replay.log`.
3. Ordinary public consumer with warnings fatal — **PASS**;
   `inserter-universal-b-coordinator-consumer.log`. Its `LEAN_PATH` puts the coordinator artifact
   root first and uses the private Lean 4.38.0-rc2 executable. It checks the full equivalence,
   arbitrary lifted-map and cone-morphism compatibility, unit and counit naturality, both
   identity-component computations, arbitrary-map counit naturality and `proj`/`τ` extraction.
   All six axiom reports contain only `propext`, `Classical.choice`, `Quot.sound`.
4. Official native private-artifact checker on those fresh artifacts — **47 declarations, zero
   violations**; `inserter-universal-b-coordinator-axioms.log`. Checker SHA-256 is
   `3e202ca29e586b6c2d676c7c70fb125768d1fbc9cbd0c6b4e3b902eb64c111f7`.

The exact one-line scope file and all three `.olean` parts were retained. Artifact hashes, final
source hashes, worktree status and disk state are in `inserter-universal-b-coordinator-hashes.log`.
The fresh coordinator artifacts need not be byte-identical to Lake's artifacts at another output
path; they were independently compiled and checked from the exact source above.

## Verification scope and packaging limits

The member's exact-head named build (1176 jobs), scoped lint/module-system checks and native artifact
check also passed. Its selected verifier receipt is archived as
`inserter-universal-b-member-selected-receipt.json`: `ok=true`, `complete=false`, `dirty=false`, with
the exact head/base/file and pins above. It is **lint-only**, not a complete verification receipt.
No full `verify` or unscoped `lake test` was run for this worktree, and no such pass is claimed.

A and B both use `TauCeti/CategoryTheory/Inserter/UniversalProperty.lean` and have overlapping
declaration names, including `lift` and its computation lemmas. They are **alternative candidates**,
not two modules to concatenate or stack. Future delivery must select one exact candidate, provide an
appropriate full verification, recheck ownership and duplicates, and complete an honest Q1–Q5
quality block. Neither candidate may inherit the other's checks or receipt.
