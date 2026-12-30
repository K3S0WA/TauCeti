# MC §6.2.4 completion report

## Outcome

Completed MC §6.2.4 on branch `mc/diagram-pointwise-kan` at exact committed HEAD
`a9bd1025b3d11cf379d0083f94408e05590bc306`, based on
`cfdf2e72630b81767138552d4b9a661333267a6d`. The worktree is clean and the full candidate diff
contains only the four intended `TauCeti/` files. No other roadmap row was touched. There was no
full-library build, full verifier, push, PR, issue, comment, or publication.

The complete candidate diff is saved as `final.diff` (1,064 lines): **+969/−4 in four files**.
`final-stat.txt`, `final-hashes.txt`, and `final-status.txt` record the diffstat, source hashes,
HEAD, and clean status.

## Declarations

* `CategoryTheory/MorphismProperty/Colimits.lean`: final/initial stability of morphism properties
  under colimits and limits.
* `CategoryTheory/Functor/KanExtension/MorphismProperty.lean`: `lan_map_mem`, `ran_map_mem`, both
  characteristic equations, their final/initial reindexing forms, and both `RespectsIso` membership
  criteria.
* `CategoryTheory/Comma/StructuredArrow/KanExtension.lean`: both Guitart-exact comma squares,
  pointwise Kan existence, strict-fiber initial/final inclusions and computation equations, and
  equivalence-reindexed lifting-class consequences.
* `AlgebraicTopology/ModelCategory/AccessibleDiagram.lean`: comma-projection cofibrancy/fibrancy,
  both per-object replacement criteria, both main pointwise equivalences, and both
  arbitrary-localization forms.

The main declarations are
`isHomotopyLeftKanExtension_iff_isHomotopyColimitCocone`,
`isHomotopyRightKanExtension_iff_isHomotopyLimitCone`, and their `_of_localization` variants.
The left orientation is `f ↓ d'`; the right is `d' ↓ f`. The statements use the actual homotopy
universal properties, not ordinary-(co)limit-only substitutes.

## Universe audit

`D : Type w` and `D' : Type w'` are independent. The proof uses `IsAccessibleModel` at `w`, `w'`,
and `max w w'`. Raw comma objects live in `max w w'`, but their morphisms live in `w`, so the raw
comma is not generally a `SmallCategory`. The statements therefore use the canonically equivalent
small shapes `ULiftHom.{w'} (CostructuredArrow f d')` and
`ULiftHom.{w'} (StructuredArrow d' f)`. The original induced cocones/cones are whiskered by
`ULiftHom.down`, preserving their point `G.obj d'` and the accepted localized legs. This is a
canonical transport, not an ad hoc replacement and not a same-universe restriction. No parallel
model-structure API was introduced.

The right arbitrary-localization calc elaborates without the earlier `whnf`/`isDefEq` timeout.
There are no heartbeat overrides, `set_option`, `sorry`, new axioms, or `native_decide`.

## Consumers

`Consumers.lean` uses the public empty-generator model structure on `Type 0` and checks:

* both main criteria at the nonidentity `Fin 2` endofunctor constant at `1`;
* two explicit comma objects, a nonidentity comma morphism, and a proof that the objects differ;
* both characteristic equations and both strict-fiber instances;
* bare-`simp` uses of both strict-fiber object equations;
* both criteria for `Functor.empty`, empty comma shapes, and terminal/initial comma equivalences.

`LocalizationConsumers.lean` checks both arbitrary-localization criteria with independent `w`, `w'`
and arbitrary `L`, `LD`, `LD'`. Consumer axiom reports show only `propext`, `Classical.choice`, and
`Quot.sound`.

## Focused verification

All Lean/Lake commands used
`python3 $R/.skill/tauceti-contribute/scripts/tauceti.py --repo $WT ...` with
`TMPDIR=$R/.scratch`. Disk space was checked before builds and stayed above the required 15 GiB
(at least 25 GiB was observed; the gate never went below 10 GiB).

### Build and direct importers

The final command was:

```text
lake build \
  TauCeti.CategoryTheory.MorphismProperty.Colimits \
  TauCeti.CategoryTheory.Functor.KanExtension.MorphismProperty \
  TauCeti.CategoryTheory.Comma.StructuredArrow.KanExtension \
  TauCeti.AlgebraicTopology.ModelCategory.AccessibleDiagram \
  TauCeti.CategoryTheory.Localization.Coproducts \
  TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso \
  TauCeti.Algebra.Category.ModuleCat.Presheaf.IsMonoidalW --wfail
```

Result: **PASS, 5,478 jobs**. The three actual external direct importers are
`CategoryTheory/Localization/Coproducts.lean`,
`Algebra/Homology/HomologicalComplex/QuasiIso.lean`, and
`Algebra/Category/ModuleCat/Presheaf/IsMonoidalW.lean`. The comma module imports the other two new
modules, and `AccessibleDiagram` imports the comma module; no other module directly imports
`AccessibleDiagram`.

### Replays and public axioms

All four changed sources plus `Consumers.lean`, `LocalizationConsumers.lean`, and `PublicAudit.lean`
were replayed with `lake env lean -DwarningAsError=true`: **PASS**. The public audit contains 32
reports, all only `propext`, `Classical.choice`, and `Quot.sound`.

### Mechanical and native checks

* Native LocalAxioms: **154 declarations, 0 violations** across the four changed modules.
* Focused module-system audit: **all 4 modules opt into the module system**.
* Actual TauCetiTools `long_lines.py` on all four sources and both consumers: **PASS**.
* Declaration spans: maxima **13, 41, 34, 50** by file; all are at most 50.
* `git diff --check cfdf2e…a6d..HEAD`: **PASS**.
* Exact-base `lake lint -- --base cfdf2e72630b81767138552d4b9a661333267a6d`: **PASS**.
  It reports +969/−4 across four files and 153 declarations/13 environment linters.
* `review.py` at the final SHA against the exact base: nonempty four-file scope; no unresolved
  defect. Leads are dispositioned in `REVIEW-DISPOSITIONS.md`.

Logs are in this directory: `final-build.log`, `accessible-replay.log`, `comma-replay.log`,
`morphism-replay.log`, `colimits-replay.log`, `consumers.log`,
`localization-consumers.log`, `public-audit.log`, `native-axioms.log`,
`module-system-focused.log`, `long-lines.log`, `declaration-spans.log`, `scoped-lint.log`, and
`review-final.log`.

## Remaining limitations

No mathematical limitation is known in the requested statement. The canonical `ULiftHom`
formulation is required for independent index universes and is equivalent to the raw comma
formulation whenever the raw comma is a `SmallCategory`. Verification was deliberately focused,
not a full-library build or full verifier. Open-PR reuse searches were declined under the explicit
no-PR-activity boundary. Full local TauCeti and pinned Mathlib reuse searches are recorded in
`reuse-initial.log`. Declaration-specific Q1–Q5 and all review dispositions are in `QUALITY.md`,
`SELF-REVIEW.md`, and `REVIEW-DISPOSITIONS.md`.
