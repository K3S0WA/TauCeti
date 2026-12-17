# Failure and resolution record

No mathematical direction was abandoned: the first explicit-co/cone formulation compiled and proved the intended result. There were no two failed mathematical formulations requiring `HELP.md`.

## Wrapper path failure

Initial command used `... lake env lean Equifier.lean`. The wrapper runs from the repository root, so it returned exit 1 with exactly:

```
no such file or directory (error code: 2)
  file: Equifier.lean
```

Resolution: pass `.ultramath/smxrz1esf/m2/Equifier.lean`. The subsequent `outline.log` contains the five expected `declaration uses sorry` warnings from the intentionally admitted development outline. That outline is not the final source.

## Underspecified naturality rewrite

`direct-proofs.log` records the first failed colimit rewrite (Lean exit 1): `rw [φ.naturality, ...]` could not match the naturality pattern even though the mapped-cocone leg had been exposed. The two shape-level `sorry` warnings in that log were only remaining development placeholders.

`direct-proofs-explicit-naturality.log` records the genuinely informative version after supplying `c.ι.app j`/`c.π.app j` explicitly. Lean displayed the actual mismatch:

```
F.map (c.ι.app j) ≫ φ.app (((Functor.const J).obj c.pt).obj j)
```

and, dually,

```
φ.app (((Functor.const J).obj c.pt).obj j) ≫ G.map (c.π.app j)
```

The target used the definitionally equal but not rewrite-matched `c.pt`.

Resolution, not a second mathematical formulation: use three-step `calc` proofs. Each naturality equation is converted with `simpa only [Functor.const_obj_obj]`, with a comment identifying this single constant-diagram reduction. `direct-proofs-calc.log` then compiled both direct proofs, leaving only the two intentional shape-level outline warnings. No `eqToHom`, `erw`, `HEq`, substitution, or case-repair loop was introduced.

## History-search timeout

The combined broad duplicate-search command hit the 25-second limit during `git log --all -G 'equifier.*IsClosedUnder'`. Its partial output was not counted as a completed search. Exact `-S` history searches and file-scoped history completed separately and are reported in `DUPLICATES.md`.

## Verification boundaries

The final source has no admitted goals. Compiler failure logs above are retained as diagnostics of development states only; none is represented as a verified final proof. Final compiler output and the axiom/signature audit are in separate final logs.
