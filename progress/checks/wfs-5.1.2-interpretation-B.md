# WFS §5.1.2 realization-and-nonvacuity audit

**Verdict: `statement checked`.**

Scope: the proposed derived-class statement and named realization are checked by independent, audit-local, ordinary-public-import Lean declarations. This is not a claim that canonical §5.1.2 is implemented, nor a whole-library build. No canonical source was edited.

## Q1 — source and result

- Current roadmap `README.md` **341–343** asks for $\mathcal L=\operatorname{Retr}(\exists\mathbb L)$, $\mathcal R=\operatorname{Retr}(\exists\mathbb R)$, the induced WFS, and realization by the given factorization. **345** lists only §3.1.2 and §5.1.1. The exact block is in `SourceBlocks.log`.
- This agrees with Garner–Kędziorek–Riehl, [Lemma 3.3](https://arxiv.org/html/1802.09889v1): the classes are retract-closures of maps admitting comonad-coalgebra and monad-algebra structures respectively.
- `Suggested.lean` **34–38** is the separate accessibility definition; **100–135** defines AWFS and its distributive-law fields. Its conditional remark at **103–104** does not add a WFS premise to README §5.1.2. Actual `Algebraic.lean` **40–68** likewise stores no WFS field.
- The candidate predicates have the correct direction. A coalgebra or algebra carrier need not itself be a displayed first/second factor. `coalgebraRetract`/`algebraRetract` prove every such carrier is a retract of its own first/second factor; cofree/free factor structures prove the converse inclusions. See `Nonvacuity.lean` **20–61**.
- Stored parameters must not be confused with these derived classes. Actual `AlgebraicWFS L R` only requires `A.fact.hi : L (i f)` and `A.fact.hp : R (p f)`. The unconditional equations `leftClass A = L` and `rightClass A = R` do not follow; see the Q3 counterexample.

## Q2 — public predicates, imports, witnesses, axioms

- Public predicates checked (`Nonvacuity.lean` **20–25**):
  - `leftClass A f := ∃ c : A.toComonad.Coalgebra, Nonempty (RetractArrow f c.A.hom)`;
  - `rightClass A f := ∃ b : A.toMonad.Algebra, Nonempty (RetractArrow f b.A.hom)`.
- These use pinned `Monad/Algebra.lean` **44–64** (`Algebra`, `Coalgebra`) and **171–229** (`free`, generated `cofree`, their laws). No alternative carrier or reversed `RetractArrow` was substituted.
- Ordinary imports are exactly `TauCeti...AlgebraicIdentity`, `TauCeti...Realization`, and `Mathlib.CategoryTheory.Monad.Algebra` (**3–5**), under `module` and `@[expose] public section`. No private implementation path or `Mathlib` umbrella import was used.
- Complete mathematical witnesses:
  - class identities: `leftClass_eq_leftRetracts`, `rightClass_eq_rightRetracts` (**41–61**);
  - named computational data: `realizedData` (**64–71**), using original `Z/i/p/fac` and cofree/free membership witnesses;
  - exact realization inputs: `hasFirstFactorCoalgebra` from `A.left_counit`, `hasSecondFactorAlgebra` from `A.left_unit` (**93–104**);
  - unconditional `IsWeakFactorizationSystem (leftClass A) (rightClass A)` via `FunctorialFactorizationData.isWeakFactorizationSystem_realized` (**107–111**).
- Ordinary-import opacity was respected: the old retract predicates are consumed through `mem_leftRetracts_iff`/`mem_rightRetracts_iff`, and public introduction lemmas are used for `HasFirstFactorCoalgebra`/`HasSecondFactorAlgebra`.
- `verification.log`: Lean 4.37.0 exits 0; every reported declaration uses only `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

## Q3 — missing premises and declined additions

- **None for the derived-class statement.** The generic theorem at **107–111** has only `A : AlgebraicWFS L R` and the arbitrary category context. It does not consume `IsWeakFactorizationSystem L R`, cardinality, local presentability, accessibility, generation, §3.3.2, or §5.2.3.
- The pre-existing isomorphisms/top WFS is installed locally only to evaluate the identity example (**113–147**), not to prove the generic theorem.
- **Rejected stronger reading:** `mislabelledIdentityAWFS : AlgebraicWFS (⊤ : MorphismProperty (Type 0)) ⊤` (**175–192**) retypes the very same identity-left factorization using `ofLE`. Nevertheless `mislabelled_leftClass = leftClass isomorphismsTopAlgebraicWFS` by `rfl`, and `mislabelled_leftClass_ne_top` (**194–206**) proves its left class is not `⊤`. Hence an unconditional theorem about stored `L,R`, or an added rewriting `leftClass A = L`, would be false; the derived classes are the necessary correction, not an avoidable extra premise.
- Accessibility is future work, not a silent hypothesis: README **361–363** defines it; **377–385** proves the existence/classification result using §3.3.2. `A.IsAccessible` would add exactly local presentability plus accessibility of `A.fact.Z` (`Algebraic.lean` **176–197**) and is irrelevant to §5.1.2.

## Q4 — size, universes, privilege

- Generic checks use `universe v u`, `{C : Type u} [Category.{v} C]`, and arbitrary `{L R : MorphismProperty C}` (**14–17**). All class identities, `realizedData`, computation lemmas, and the WFS theorem elaborate at these arbitrary universes. No universe `w`, smallness, local-presentability, or cardinal premise appears.
- Eilenberg–Moore structure size is the pinned library size; both proposed predicates are `Prop`-valued existentials. Nothing in the checked construction restricts them to `Type 0`; only the requested nonvacuity example is specialized there.
- No unsafe declarations, added axioms, internal/private names, canonical edits, pushes, PRs, issues, comments, pins, or library tooling changes. The only script is the audit-local one-file checker `verify.sh`.

## Q5 — names, named factorization, example, realization

- Existing names retained: `AlgebraicWFS.toComonad/toMonad` (`Algebraic.lean` **102–120**), `FunctorialFactorizationData.leftRetracts/rightRetracts/realizedData`, and `isWeakFactorizationSystem_realized` (`Realization.lean` **31–84**, **289–297**). The proposed public association is naturally `AlgebraicWFS.leftClass/rightClass/realizedData`; the audit namespace prefix only avoids editing canonical sources.
- The existing `F.realizedData` has type `FunctorialFactorizationData (F.leftRetracts) (F.rightRetracts)`, so it is not by itself the new data at `leftClass/rightClass`; the two proved class identities are needed for the WFS conclusion. The new named data has the requested type directly.
- `realizedData_Z/i/p/fac` are all `rfl` equalities to `A.fact` (**73–76**). Named factorization consumers also compute: `realizedFactorization_Z/i/p` are `rfl`, and `realizedFactorization_fac` recomposes to the original arrow (**78–90**).
- An existence-only answer does not provide these `rfl` equations. Nor is a structure equality `realizedData A = A.fact` generally typable: their class parameters differ, and Q3 shows they need not even be propositionally equal. The correct public promise is preservation of the named data fields and named factor maps.
- Actual identity example: `isomorphismsTopAlgebraicWFS` at `AlgebraicIdentity.lean` **180–217**; its stored `Z` is source projection, `i_f = 𝟙`, and `p_f = f`. For arbitrary `C`, `isomorphismsTop_leftClass/rightClass` (**118–128**) prove the respective equalities to `isomorphisms C` and `⊤`. The audit additionally computes at Bool (**168–170**): middle `Bool`, first factor `𝟙 Bool`, second factor `AccessibleWFSChecks.boolUnitArrow.hom`.
- Nonvacuity (`Nonvacuity.lean` **141–170**): `leftClass A₀ = isomorphisms (Type 0)`, `rightClass A₀ = ⊤`, `𝟙 Bool` is left, and the nonidentity `Bool ⟶ PUnit` is right and not left. Nonmembership is independently proved by evaluating a supposed bijection at both booleans; it is not imported from another interpretation report or from future accessibility results.

## Reproduction and revisions

- Run `bash .ultramath/smxt6zgg8/m1/verify.sh` from any directory in this checkout. It runs only `lake env lean .ultramath/smxt6zgg8/m1/Nonvacuity.lean` with the installed Lean 4.37.0 toolchain.
- Results: `verification.log` (also `nonvacuity.log`); exact source blocks and revisions: `SourceBlocks.log`.
- Tested TauCeti working HEAD `21fc491f5532161114e1281b3a1a4acdecde81e9`, containing requested upstream `7c1dc625ec` and AWFS commits `7006cc7316`, `b3538f4bfe`; roadmap HEAD `10e0092949e622344fea3fd5a08f894e1edd3693`; pinned mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.
