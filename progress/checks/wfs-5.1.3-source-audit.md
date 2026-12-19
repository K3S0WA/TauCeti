# Independent source audit: WFS §5.1.3

## Outcome and scope

This is an independent source/format audit plus a small, separately compiled component
certificate. It is **not** a proof of composite general coherence and **not** a completion of
WFS §5.1.3. No canonical, coordinator, other-member, toolchain, cache, branch, or MC-target file
was edited.

The old coalgebra definitions express the mathematically correct duals of Bourke--Garner (2.9)
and (2.10). The current cofree/generic-coherence failures are a mixture of dependent-endpoint
elaboration failures and, in coordinator iterations 02--03, one actual left/right projection typo.
They do not justify saying that the old `generalCoherent_ofCoalgebraArrow` was verified.

## Evidence inspected

* `.scratch/wfs-5.1.3-recovery-brief.md` and
  `progress/checks/wfs-5.1.3-recovery-outline.md`: these attribute the projected-square
  composite proof outline to Claude; that outline is guidance, not a compilation receipt.
* `.scratch/bg-source/algebraic-wfs-I.txt`, §2.7 (especially Lemma 1 and (2.9)) and §2.8
  (especially (2.10), unit/associativity, both double categories and forgetful double functors).
* `progress/checks/wfs-5.1.3-formulation.md`: the authoritative acceptance boundary.
* `TauCeti/CategoryTheory/MorphismProperty/Factorization.lean` lines 34--113 and
  `Algebraic.lean` lines 40--68: the actual `lFun/rFun/copoint/point/δ/μ/Δ` fields.
* Old coalgebra source `.ultramath/smxt8b2qm/m2/TauCeti/CategoryTheory/MorphismProperty/
  AlgebraicCoalgebraDouble.lean`, SHA-256
  `a23f9999d4fcd32783a9365191419751bb97fb4b82905ae6770bf5f52c7a7d62`.
* Old algebra source `.ultramath/smxt8b2qm/m1/TauCeti/CategoryTheory/MorphismProperty/
  AlgebraicAlgebraDouble.lean`, SHA-256
  `cfac73206e550d5ead5bb6ebfbeab0d670f796dfe2d9e9e37adf9b2d74b59d6c`.
* Coordinator `iteration-01.lean` through `iteration-03.lean`, `AlgebraicCoalgebraDouble.lean`
  and raw `check-01.log` through `check-04.log`. The inspected coordinator candidate hash was
  `0d075c01580053b2d9cf31b145d5d931227d00ae4ef75f4a0a76ee4d0db109b5`.
* Strict APIs in `TauCeti/CategoryTheory/DoubleCategory/Basic.lean` lines 101--115 and
  360--415, `Functor.lean` lines 59--97, and all of `CommutativeSquares.lean`.
* All three retained formulation failures and `progress/RULES.md` / `progress/MISTAKES.md`.
  This audit does not retry operation reduction, expanded sections, or transport repair.

## 1. Exact factorization and comparison components

For an arrow `f`, the actual canonical definitions give:

| datum | ordinary arrow / component |
|---|---|
| `L f = A.fact.lFun.obj f` | `i_f : f.left ⟶ Z f`; left `f.left`, right `Z f` |
| `R f = A.fact.rFun.obj f` | `p_f : Z f ⟶ f.right`; left `Z f`, right `f.right` |
| `copoint_f : L f ⟶ f` | left `1_(f.left)`, right `p_f` |
| `point_f : f ⟶ R f` | left `i_f`, right `1_(f.right)` |
| `δ_f : L f ⟶ L (L f)` | right `(δ_f).right : Z f ⟶ Z (L f)` |
| `μ_f : R (R f) ⟶ R f` | left `(μ_f).left : Z (R f) ⟶ Z f` |
| `Δ_f : L (R f) ⟶ R (L f)` | left `(δ_f).right`, right `(μ_f).left` |

The last row is exactly `AlgebraicWFS.Δ_left` and `Δ_right`; it is not an guessed equalizer
formula. In particular, the old definitions

```text
cofreeCounit g    = copoint_(R g) : L(R g) ⟶ R g
cofreeComparison g = Δ_g          : L(R g) ⟶ R(L g)
```

have the correct orientation. At the counit, `copoint_(R g).left = 1_(Z g)`. Consequently
`coherentSquareAt_copoint` must have components

```text
left  : 1_(Z g) ≫ (δ_g).right = (Δ_g).left
right : canonical lift at copoint_(R g) = (μ_g).left = (Δ_g).right.
```

The required lift computation follows from the **right component of `right_counit (R g)`**:

```text
(δ_(R g)).right ≫ Z.map (copoint_(R g)) = 1_(Z (R g)).
```

Postcomposition with `(μ_g).left` gives the expanded canonical lift `(μ_g).left`.
There is no counit reversal in the old source declarations.

## 2. What is actually wrong in the old/coordinator proofs

1. Old line 635 used the forward association simp direction and left the expanded lift goal
   unsolved. `check-01.log` records this explicitly. Coordinator `check-04` no longer reports
   that error after changing the proof; this does not verify any of the other declarations.
2. Old lines 645--646 rewrote `A.Δ_left` / `A.Δ_right` while the target still contained the
   semireducible `cofreeComparison` wrapper. The raw log shows the resulting hidden endpoint
   mismatch. The printed goals are mathematically the right goals.
3. Coordinator `iteration-02.lean` and `iteration-03.lean` line 649 make a separate, genuine
   component error: in the **right** goal they write
   `change multiplicationLeft A g = (A.Δ.app g).left`. It must be `.right`.
   `check-02.log` reports the resulting type mismatch. Rewriting `A.Δ_right` cannot repair a
   target that asks for `Δ.left`.
4. Coordinator `check-04.log` lines 638--644 still has two unsolved `homMk` component goals for
   `coherentSquareAt_copoint`. Its remaining goals ask precisely for `δ_g.right = Δ_g.left` and
   `μ_g.left = Δ_g.right`. The `simp` proof did not close them.
5. `cofreeHom_copoint` needs the raw counit `A.fact.copoint.app (A.fact.rFun.obj g)` when using
   counit naturality. The naturality direction in the old proof is correct:
   `L(σ) ≫ copoint_(R g) = copoint_c ≫ σ`; then `c.counit` gives `σ`.
6. `cofreeHom_Δ` still has left/right rewrite failures in `check-04`. A stable component
   interface, with `θ = (cofreeHom A c g σ).arrowHom`, is

   ```text
   θ.left  ≫ (δ_g).right = σ.left ≫ (δ_g).right
   θ.right ≫ (μ_g).left  = (ofCoalgebraArrow A c).lift (freeAlgebra A g) σ.
   ```

   The first uses `c.str_left`; the second is the canonical section formula. These expose the
   intended endpoints instead of repeatedly rewriting a wrapped arrow composite.
7. `check-04` also reports the invalid `calc` step in `generalCoherent_ofCoalgebraArrow`.
   Therefore neither that theorem nor its downstream consumers has a clean old-prefix receipt.
   The old 578-line success receipt concerns the earlier source, not this 744-line extension.
8. Coordinator `check-02` / earlier candidates additionally leave projected-composite goals
   unsolved. The current `check-04` candidate removes that later section; it is not a composite
   coherence certificate. Its `def`-to-`abbrev` changes also change reducibility and must be
   reviewed as source changes, not silently counted as proof-only fixes.

### Nuance about tiny raw tests

The independent raw test initially reproduced dependent rewriting failures even without any old
wrapper import. This explains why a printed, default-transparency-well-typed goal can still fail
under `rw` at implicit transparency. It is not a mathematical inconsistency in `Δ`. The successful
proof uses explicit endpoint `change` comments, a typed `congrArg`, and an explicit association
step. In the final identity cancellation it exposes `(L (R g)).right` as `Z (R g)` before using
`Category.id_comp`.

## 3. The two proposed composite projection identities target the right objects

Let `σ : Arrow.mk (f.hom ≫ g.hom) ⟶ R k`, let `φ₁ = compFirstSquare ... σ`, and let
`t = f.lift φ₁`. Let `φ₂ = compSecondSquare ... σ`, with left `t` and right `σ.right`, and let
`w = g.lift φ₂`. Finally let `q = coherentSquareAt A (compOperation A f g) k σ`.

The first coordinator identity

```text
compFirstSquare ... q = coherentSquareAt A (ofCoalgebraArrow A f) k φ₁
```

has the correct domain `f.arrow` and codomain `R(L k)`. Its left components are both
`σ.left ≫ (δ_k).right`. On the right, the left side is `g.hom ≫ w`; the right side is `t`.
This is exactly `g.fac_left` at `φ₂`, not an invented equality of sections.

The second coordinator identity

```text
compSecondSquare ... q = coherentSquareAt A (ofCoalgebraArrow A g) k φ₂
```

has the correct domain `g.arrow` and codomain `R(L k)`. Its right components are both `w`.
On the left, use the first identity and `GeneralCoherent` for `f`:

```text
f.lift (compFirstSquare ... q)
  = f.lift (coherentSquareAt ... φ₁)
  = t ≫ (δ_k).right,
```

which is the left component of the right-hand square. Thus both proposed identities are
mathematically appropriate. The old error logs leave exactly these projection/reduction goals
unsolved; their presence in a `.lean` file is not proof.

Composite general coherence then follows by applying `g`'s general coherence to `φ₂` and
rewriting the resulting transformed second square by the second identity. Specialization by
`coherentSelf_of_general` has the exact required `(compOperation A f g).CoherentSelf` target.
`CoalgebraArrow.ofLiftOperation`, rather than a copointed-only constructor, is the required full
composite construction. None of these final declarations is certified by the inspected logs.

## 4. (2.9), (2.10), `GeneralCoherent`, `CoherentSelf`, and `IsCoherent`

### General versus self coherence (coalgebra side)

`GeneralCoherent A o` quantifies over every `k` and every square `σ : f ⟶ R k` and asserts

```text
o.lift σ ≫ (δ_k).right = o.lift (coherentSquareAt o k σ).
```

The transformed square has left `σ.left ≫ (δ_k).right` and right `o.lift σ`. This is precisely
the dual of BG (2.9) restricted, as in the source, to the relevant free/cofree test objects.
It is not a stronger all-algebra version being silently substituted for the source condition.

`CoherentSelf o` is only the specialization at `k = f` and `σ = point_f`. There
`o.lift point_f = o.sectionMap`, and the transformed square is `o.coherentSquare`.
`coherentSelf_of_general` is therefore source-faithful. No converse is proved or implied.
Self-coherence is enough for the existing `toCoalgebra` coassociativity reconstruction, but it
must not be called the general quantified condition (2.9).

### Algebra-side `IsCoherent`

The old algebra `CoalgebraLiftOperation.IsCoherent` quantifies over `f` and
`square : L f ⟶ g` and asserts

```text
(μ_f).left ≫ op.lift square = op.lift (multiplicationSquare f square),
```

where the second square has left `op.lift square` and right
`(μ_f).left ≫ square.right`. This is the original (2.9), not the coalgebra dual.
Under duality, composition reverses and the two square components swap roles, yielding exactly
`GeneralCoherent` above. The two predicates are not definitionally interchangeable, and no
unproved transport between their proofs is justified.

### Composition order

BG (2.10) lifts first against `h` and then against `g` for the algebra composite `h ∘ g`.
The coalgebra code is the correct dual: for `f : X ⟶ Y` and `g : Y ⟶ Z`, it first lifts
the `f`-square `(σ.left, g.hom ≫ σ.right)`, obtaining `t`, and then lifts the `g`-square
`(t, σ.right)`. The resulting operation is on `f.hom ≫ g.hom`. It is not backwards.

The identity operation also has the correct dual choice: it chooses the top component of a
square from an identity arrow, whereas the algebra identity chooses the bottom component.

## 5. Reconstruction and full §5.1.3 acceptance boundary

The following operation facts are the right reusable interfaces, not substitutes for the
category-level target:

* Algebra: `ofAlgebra`, `toAlgebra`, `isCoherent_ofAlgebra`, pointwise `toAlgebra_lift`, and
  `AlgebraOn.ext_of_lift_eq`. These recover operations and algebra structures in both directions.
* Coalgebra: `ofCoalgebraArrow`, `ofLiftOperation`, `lift_eq_sectionMap`,
  `ofCoalgebraArrow_sectionMap`, and `coherentSelf_ofCoalgebraArrow`. The remaining roundtrip
  should prove the canonical operation of a reconstructed coalgebra equal to the original
  operation, and reconstructing a canonical operation should recover the original structure.
* Identity/unit and composition/associativity laws must be proved as operation equalities before
  extensionality of same-shape structured arrows. A copointed triangle or an underlying `C`
  associativity equation alone is insufficient.

A full WFS §5.1.3 claim additionally requires **all** of the following:

1. Actual indexed vertical categories on `C`: full first-factor coalgebras and full second-factor
   algebras, with identity, vertical composition, and unit/associativity laws.
2. Two named `StrictDoubleCategory` values with objects/horizontal arrows those of `C`, exact
   compatible-square cells, and both pastings. Prove horizontal/vertical unit and associativity
   with the actual `Cell.cast` API, interchange, `hId_comp`, `vId_comp`, and `hId_id`.
3. Cells must retain their specified top/bottom boundaries. The proposed shorthand
   `Cell p q l r := Hom A l r` is insufficient because it ignores `p` and `q`; an arbitrary
   `Hom` cannot forget to the required `CommSq p l r q`. Use fixed-boundary data or an explicitly
   bounded subtype. With fixed `p,q`, the remaining commutativity/structure fields are propositions;
   this does **not** justify a global `Subsingleton C` assumption. The current m6
   `AlgebraicCoalgebraDoubleCells.lean` lines 35--42 has incorporated the correct fixed-boundary
   correction, and its fixed-boundary `Subsingleton` instance is valid. Its latest
   `logs/cells-overlay-04.log` nevertheless still has errors in `ofLiftNaturality`, `hComp`, and
   `vId`. In particular, `vId` needs the identity operation-reconstruction roundtrip; canonical
   `ofCoalgebraArrow (identityCoalgebra ...)` is not definitionally the original identity operation.
4. Two named `StrictDoubleFunctor` values to `commutativeSquares C`: identity on objects,
   ordinary horizontal maps, underlying vertical arrow homs, and the original underlying cell in
   `PLift (CommSq p l r q)`. Prove `hMap_id/comp`, `vMap_id/comp`, and
   `map_hId/map_vId/map_hComp/map_vComp`, including every `Cell.cast`. A logical forgetful map on
   arrows alone does not establish the strict double functor.
5. Ordinary-import generic and concrete computations required by the formulation, including the
   identity-left/Bool non-vacuity data and the existing negative control. Arbitrary maps or
   retract-closed carriers cannot replace genuine structured vertical arrows.

Completing only coalgebra composite coherence, only one vertical category, only the algebra
Eilenberg--Moore category, or only one forgetful arrow map leaves the roadmap target incomplete.

## 6. Independent component certificate (actually run)

Files, all under `.ultramath/smxto9tg2/m8/`:

* `SourceAudit.lean`: imports only canonical `AlgebraicUnderlying`, never the old bad prefix.
  It names `cofreeCounit_left`, `coherentCounit_left`, `coherentCounit_right`,
  `rightCounit_right`, and `expandedCofreeCounitLift` with exactly the formulas above.
* `SourceAuditConsumer.lean`: ordinary `import SourceAudit`, two downstream uses, exact
  signature checks and axiom reports.
* `source-audit-08-module.log`: empty, successful `.olean` production.
* `source-audit-09-consumer.log`: successful consumer compilation. Every one of the five lemmas
  depends only on `propext`, `Classical.choice`, and `Quot.sound`.
* `source-audit-01.log` through `source-audit-07.log`: the earlier path/elaboration/failed-proof
  attempts. `source-audit-07.log` is the earlier direct successful raw check, before naming and
  modular consumer testing; `iterations/SourceAudit.raw-pass.lean` preserves that exact source.

SHA-256 for the final named sources:

```text
0819a9d5c77d21fddcbbbfa0b8cf15d84b2f42f3a638fa593499a659869d86c2  SourceAudit.lean
6a525d80b114dfa0be51427df62a86e26770430eb1d4478170ba67e94df52011  SourceAuditConsumer.lean
```

The pinned wrapper reported Lean 4.37.0, commit
`8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. The wrapper was given the canonical package root for
import resolution; all sources, `.olean` outputs and logs were created only inside `m8`.
The final module/consumer commands used the pinned `lake env printenv LEAN_PATH`, prefixed by
`m8/outputs/lib/lean`, and `--root=.ultramath/smxto9tg2/m8`.

## 7. Old algebra evidence and its limitation

A direct old-algebra replay without an overlay failed before source checking because canonical
`Cloven.olean` was absent (`old-algebra-replay.log`). Re-running with the old member's aligned
artifact root succeeded (`old-algebra-overlay-replay.log`). That root contains artifacts but no
copies of the imported source files, so this is not promoted to a fresh dependency-closed source
certificate.

`OldAlgebraAudit.lean` / `old-algebra-axioms.log` successfully print and audit
`isCoherent_ofAlgebra`, `toAlgebra`, `toAlgebra_lift`, `AlgebraOn.ext_of_lift_eq`,
`freeOn_isCoherent_point`, and `isCoherent_identityOperation`. All use only the permitted three
axioms. This supports reusing the old algebra API; it proves no new composite operation and no
strict double category.

## 8. Q1--Q5 audit

* **Q1, same-content search:** canonical `TauCeti` has no `AlgebraicCoalgebraDouble.lean`; the
  general/self declarations found are the old `smxt8b2qm` and diagnostic coordinator copies.
  No canonical result is claimed complete. The audit file's five declarations are scratch source
  facts, not proposed duplicate canonical API.
* **Q2, supplied live search:** `progress/checks/wfs-5.1.3-start-search.json` records zero open
  double-coalgebra results with `incomplete_results:false` and unrelated draft PR #6357 marked as
  not an implementation. The recovery outline additionally reports complete-zero fresh searches
  for the module name, `CoherentSelf`, coalgebra lifting, and intentions. Those are supplied
  coordinator records; this run did not independently repeat GitHub searches or claim ownership.
* **Q3, premises:** no new premise is introduced. The component lemmas use exactly the existing
  `[Category C]` and full `A : AlgebraicWFS L R`; no WFS, accessibility, cardinal or local
  presentability hypothesis occurs. Premise-removal counterexamples are **declined**: this audit
  is not proposing to delete the categorical/AWFS data whose fields form the statements.
* **Q4, universes/binders:** only independent `v,u` occur in the component certificate, with
  `C : Type u` and `Category.{v} C`. `L,R` are implicit parameters of the existing AWFS, not
  surplus typeclass premises. No universe `w` or accessibility binder was added.
* **Q5, size:** `SourceAudit.lean` 58 lines, `SourceAuditConsumer.lean` 37 lines,
  `OldAlgebraAudit.lean` 20 lines. These are audit modules, not a compressed full-target proof.
  At the final tool check, 42 GiB was available, above the 20 GiB floor.

## Permitted conclusion

It is justified to say that the source orientation and dual formulas are correct, that the raw
counit/`Δ` components and expanded cofree lift have an independent ordinary-import certificate,
and that the coordinator's two projected identities have the intended mathematical objects.
It is **not** justified to say that old `generalCoherent_ofCoalgebraArrow`, composite
`GeneralCoherent`/`CoherentSelf`, either full strict double category, either forgetful strict
double functor, or all of WFS §5.1.3 has been verified by this audit.
