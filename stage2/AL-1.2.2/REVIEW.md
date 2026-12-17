# Quality and scope review — AL §1.2.2

## Exact deliverable

Drop-in revision of `TauCeti/CategoryTheory/Presentable/Equifier.lean`, stored here as `Equifier.lean`. It preserves all §1.2.1 declarations and adds exactly the three §1.2.2 mathematical results, with both explicit co/cone and canonical shape-level packaging for the latter two:

1. `equifier_isClosedUnderIsomorphisms`;
2. `mem_equifier_of_isColimit` and `equifier_isClosedUnderColimitsOfShape` with preservation by `F` only;
3. `mem_equifier_of_isLimit` and `equifier_isClosedUnderLimitsOfShape` with preservation by `G` only.

There is no added definition, alias, joint-equifier generalization, accessibility/presentability claim, creation statement, limit/colimit existence premise, cardinal/smallness premise, or global cocompleteness/completeness premise. Later §§1.2.3–1.2.5 remain deferred.

## Q1 — Mathlib duplicates

`checked` — The pinned Mathlib source and public upstream searches described in `DUPLICATES.md` found no same-content equifier closure implementation. Existing canonical ObjectProperty and preservation APIs are used rather than duplicated. In particular, the proof uses standard universal-property `hom_ext`, not custom finite-coproduct/finite-product machinery.

## Q2 — Tau Ceti duplicates, main and open PRs

`checked` — Current source, exact local-history searches, other swarm work, focused GitHub PR search, and public-web search found no competing implementation. Details and limitations (including the one timed-out broad history search and upstream raw-file 404) are recorded honestly in `DUPLICATES.md`. This is not `TAKEN BY OTHERS`.

## Q3 — Hypotheses

`checked` — See `Q3_COUNTEREXAMPLES.md` for explicit models.

- `[PreservesColimit D F]` and `[PreservesColimitsOfShape J F]`: kept; a nonempty discrete-binary coproduct in a three-object thin category has both diagram objects in the equifier but its coproduct outside it. `F` sends the coproduct of two empty sets to a singleton, so it does not preserve that colimit.
- `[PreservesLimit D G]` and `[PreservesLimitsOfShape J G]`: kept; the opposite-category binary-product model has diagramwise membership but not membership at the product, and `G` sends the product to a two-point set rather than a singleton.
- `hc : IsColimit c` / `hc : IsLimit c`: kept; one-object diagrams with a non-isomorphic leg to the same outside-equifier point give non-(co)limit co/cones while preservation of actual absolute (co)limits and diagramwise membership still hold.
- `hD : ∀ j, equifier φ ψ (D.obj j)`: kept; for a one-object identity-legged absolute (co)limit, false/true natural transformations between constant `1` and constant `2` functors give a false conclusion when diagramwise membership is omitted.
- `hX` in the repleteness class field: kept; an identity isomorphism does not create the source component equation.
- Categories, category instances, `F,G`, `φ,ψ`, `J`, `D`, and `c`: needed to state the corresponding signatures.

No extra preservation by `G` for colimits or by `F` for limits is present. The countermodels are ordinary mathematics and are explicitly marked as not separately Lean-formalized; no Q3 item is silently declined.

## Q4 — Section variables and captured binders

`checked` — `final-audit.log` contains `#check @` for all five principal declarations. Each has only `K,L` with their category structures, `F,G`, `φ,ψ`, and its intended shape/co/cone/preservation/universality/diagramwise hypotheses. There are independent universes for `J`; no `SmallCategory`, unused section variable, hidden base premise, or extra conclusion occurs. `open Limits` introduces no variable. No unused-variable diagnostic appeared in the final pinned elaboration.

## Q5 — Proof length

`checked` — Repleteness is 6 proof lines; each explicit co/cone proof is under 25 lines; each shape-level instance is under 8 lines; the fixed-point example is under 12 lines. All proofs are below 50 lines. The two direct proofs are retained instead of hiding their instructive naturality calculations inside duplicate private helpers.

## API, examples, and linter-sensitive source

- Every new declaration is public and documented. The explicit lemmas expose the exact preservation classes and conclusion `equifier φ ψ c.pt`; shape-level instances expose the corresponding canonical ObjectProperty closure classes.
- The compiled fixed-point example transports `A.str = 𝟙 A.a` across an arbitrary isomorphism of `Endofunctor.Algebra (𝟭 (Type u))`, using `f.h` for naturality. Existing identity/top and pointwise fixed-point characterizations remain. This is a non-vacuous structure-map witness, not an empty-index demonstration.
- The ordinary identical-transformation witness remains `equifier_self`; it establishes the universal equifier but is not relied on to justify the general closure proof.
- No `sorry`, new axiom, `native_decide`, `set_option`, `nolint`, meta code, fragile simp attribute, `eqToHom`, `erw`, or `HEq` repair is present. No global instance failed. All three global closure instances elaborate normally.
- `Functor.const_obj_obj` is used only to reduce the constant-diagram object appearing in co/cone naturality; the required `change`/normalization steps have comments.

## Verification status

Standalone pinned Lean 4.37 elaboration of the complete drop-in source succeeds with no compiler diagnostics (`final-compile.log`). `final-audit.log` shows all five axiom sets are exactly `[propext, Classical.choice, Quot.sound]`. Final source SHA-256: `6861fa6373c2ac8ad942b0b0fba1a7333f8d2838a00f3610f469e5d96681e91a`. This is not a repository rebuild, not the completed scoped PR verifier, not external CI, and not reviewer approval. No main-checkout file, git ref, dependency, or other member's file was changed.
