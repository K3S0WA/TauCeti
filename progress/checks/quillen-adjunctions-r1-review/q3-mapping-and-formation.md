# Independent Q3 analysis: mapping hypotheses, type formation, and orientations

Member `m2`, direction `d1`. This is a source-derived mathematical note, not a compilation
receipt. No Lean, Lake, compilation, cache operation, dependency download, or verifier was run.
The coordinator must perform any future elaboration check only after the 60 GiB gate.

## 0. Pin and scope

Canonical input:

- commit `7969d70ba4da12eca66b55b026689aa13b3967ab`;
- `TauCeti/AlgebraicTopology/ModelCategory/Quillen.lean`, 518 lines, SHA-256
  `d14b24213c5e552a77173affe4d4e22d911e495effa2ca08cae26a72566356b5`;
- dependency `Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a`;
- toolchain `leanprover/lean4:v4.37.0`.

Line numbers below are offsets in that exact 518-line file. This note covers the class and
mapping API, adjunction packaging and characterizations, identity/composite/opposite, all post
functors and post-adjunctions, and the four `Over.map`/`Under.map` declarations. The generic WFS
lemma at line 137 and its two immediate WFS specializations at lines 158 and 167 are deliberately
reserved for member `m1`, direction `d2`; they are not silently claimed as checked here.

**Status convention.** `needed to state` below refers to the signature as actually declared in the
canonical file. It does not assert that a redesigned, more general API would require the same
strength. `kept` means that the remaining statement is still meaningful after deleting the named
local premise and is false in an explicit model-category example. Object, morphism, functor, and
adjunction arguments that supply the object of the conclusion are formation data, not substantive
non-vacuity premises.

There are no unresolved counterexample obligations in the scope covered here and no proposed
canonical statement change. In particular, there is no scratch Lean draft and hence no unverified
Lean counterexample presented as checked.

Every `[Category C]`, `[Category D]`, and `[Category E]` in the covered declarations is **needed
to state** the corresponding hom types, functors, adjunctions, or `MorphismProperty` arguments.
The category types themselves and implicit functor variables are formation data for the same
reason. This global classification supplements, rather than replaces, the declaration-local rows
below.

## 1. What the base definitions actually require

The pinned source says the following.

- `CategoryWithCofibrations.lean` lines 33--47 defines the three classes independently.
  `Cofibration f`, `Fibration f`, and `WeakEquivalence f` (lines 63--105) only wrap membership
  in the corresponding `MorphismProperty`.
- `trivialFibrations` and `trivialCofibrations` (same file, lines 113 and 139) are respectively
  `fibrations C ⊓ weakEquivalences C` and `cofibrations C ⊓ weakEquivalences C`.
- `Basic.lean` lines 35--60 defines `ModelCategory C` by combining all three classes with finite
  limits/colimits, two-out-of-three, retract stability, lifting, and factorization.
- In the canonical Quillen file lines 49--56, `IsLeftQuillen F` uses source and target
  cofibrations and trivial cofibrations. Consequently, the *mathematical property* can be defined
  using only `CategoryWithCofibrations` and `CategoryWithWeakEquivalences` on source and target;
  it does not intrinsically need fibration classes, finite limits, or any model axiom.
- `IsRightQuillen G` analogously needs only `CategoryWithFibrations` and
  `CategoryWithWeakEquivalences` on source and target, not full model structures.

Thus bare removal of `[ModelCategory C]` et al. from the **current declarations** makes references
to `IsLeftQuillen`, `IsRightQuillen`, `adj.IsQuillen`, and the induced slice structures fail their
current instance requirements: `needed to state`. It would be inaccurate, however, to call full
model structures the minimal data for the primitive preservation property. A systematic weakening
of the core definitions could expose the smaller classes above. That is an API observation, not a
change proposed by this no-statement-change task.

For the adjunction characterizations at lines 176, 188, 230, and 236, there is also a mathematical
reason not to replace full model structures by *arbitrary* unrelated classes: the equivalences use
both WFSs supplied by `ModelCategory`. This is distinct from their `needed to state` role in the
present signature. Likewise, opposite declarations use the canonical opposite model structures
and slice declarations use `ModelCategory.over`/`ModelCategory.under` from pinned `Over.lean`
lines 222--229.

Limit/colimit formation is more specific than a blanket claim that every slice argument uses all
of CM1:

- `Over.postAdjunctionLeft` requires `[HasPullbacks C]` (`Comma/Over/Pullback.lean` line 129),
  supplied here by `ModelCategory C`.
- `Under.postAdjunctionRight` requires `[HasPushouts D]` (same file line 270), supplied by
  `ModelCategory D`.
- `Over.mapPullbackAdj x` requires `[HasPullbacksAlong x]` (line 71), and
  `Under.mapPushoutAdj x` requires `[HasPushoutsAlong x]` (line 205). Full model structures supply
  these in the canonical statements.
- `Over.postAdjunctionRight` and `Under.postAdjunctionLeft` themselves need no such extra
  limit/colimit argument; their full model premises still occur in the class conclusion and slice
  model structures.

## 2. Three fully justified model structures on the arrow category

Let $\mathbf2$ be the thin category $0\xrightarrow{u}1$. Its only morphisms are $1_0$, $1_1$,
and $u$, and exactly the first two are isomorphisms. Write $\mathsf{Iso}$ and $\mathsf{All}$ for
the isomorphism and unrestricted morphism classes. Define three triples $(W,C,F)$ by

$$
\mathsf I=(\mathsf{Iso},\mathsf{All},\mathsf{All}),\qquad
\mathsf L=(\mathsf{All},\mathsf{Iso},\mathsf{All}),\qquad
\mathsf R=(\mathsf{All},\mathsf{All},\mathsf{Iso}).
$$

The letter $\mathsf L$ records that only isomorphisms are on the left of its two WFSs; dually for
$\mathsf R$. These are full model structures, not merely categories with three arbitrary classes:

1. $\mathbf2$ has finite products/coproducts given by meets/joins, an initial and a terminal
   object, and equalizers/coequalizers because it is thin. Hence CM1 holds.
2. $\mathsf{Iso}$ and $\mathsf{All}$ each satisfy two-out-of-three in the cases in which each is
   used for $W$, and both are retract-stable. Thus CM2 and CM3 hold for all three triples.
3. If $i$ is an isomorphism, every commutative square with left side $i$ has lift
   $i^{-1}\!\cdot a$, where $a$ is the upper map. If $p$ is an isomorphism, every commutative
   square with right side $p$ has lift $b\!\cdot p^{-1}$, where $b$ is the lower map. These
   formulas verify both lifting axioms below.
4. The two factorization WFSs and explicit factorizations are:

   | structure | $(tC,F)$ | $(C,tF)$ | common reason for CM4 | factorizations |
   |---|---|---|---|---|
   | $\mathsf I$ | $(\mathsf{Iso},\mathsf{All})$ | $(\mathsf{All},\mathsf{Iso})$ | left or right side is an isomorphism | $f=1\!\cdot f$, respectively $f=f\!\cdot1$ (using identities at the actual source/target) |
   | $\mathsf L$ | $(\mathsf{Iso},\mathsf{All})$ | $(\mathsf{Iso},\mathsf{All})$ | left side is an isomorphism | $f=1\!\cdot f$ for both |
   | $\mathsf R$ | $(\mathsf{All},\mathsf{Iso})$ | $(\mathsf{All},\mathsf{Iso})$ | right side is an isomorphism | $f=f\!\cdot1$ for both |

   Every displayed factorization has its first map in the left class and its second in the right
   class. This verifies CM5, and the preceding lift formulas verify CM4. There is no remaining
   retract, lifting, factorization, or finite-(co)limit obligation.

Also $u$ gives all positive and negative memberships needed below:

- in $\mathsf I$: $C(u)=F(u)=\text{true}$, $W(u)=tC(u)=tF(u)=\text{false}$;
- in $\mathsf L$: $F(u)=W(u)=tF(u)=\text{true}$, $C(u)=tC(u)=\text{false}$;
- in $\mathsf R$: $C(u)=W(u)=tC(u)=\text{true}$, $F(u)=tF(u)=\text{false}$.

### Comparison functors and their exact preservation table

For $A,B\in\{\mathsf I,\mathsf L,\mathsf R\}$, $J_{AB}$ means the identity functor on the
underlying $\mathbf2$, regarded from model structure $A$ to model structure $B$. The model
structures may be supplied as distinct explicit/local instances; no inconsistent global instance
is needed. Also $K$ denotes either constant functor on $\mathbf2$. It is both left and right
Quillen into any of these targets, because every source morphism maps to an identity and identities
belong to all four special classes in the target.

The following table records preservation by $J_{AB}$ in *both* orders. A tick in the $C,tC$ pair
means both left-Quillen fields hold; a cross identifies the field that fails. The $F,tF$ pair is
the analogous right-Quillen test.

| comparison | $(C,tC)$ source-to-target | $(F,tF)$ source-to-target | witness |
|---|---|---|---|
| $J_{\mathsf I\mathsf L}$ | $(\times,\checkmark)$ | $(\checkmark,\checkmark)$ | $u:C_{\mathsf I}$ but $u\notin C_{\mathsf L}$ |
| $J_{\mathsf L\mathsf I}$ | $(\checkmark,\checkmark)$ | $(\checkmark,\times)$ | $u:tF_{\mathsf L}$ but $u\notin tF_{\mathsf I}$ |
| $J_{\mathsf R\mathsf I}$ | $(\checkmark,\times)$ | $(\checkmark,\checkmark)$ | $u:tC_{\mathsf R}$ but $u\notin tC_{\mathsf I}$ |
| $J_{\mathsf I\mathsf R}$ | $(\checkmark,\checkmark)$ | $(\times,\checkmark)$ | $u:F_{\mathsf I}$ but $u\notin F_{\mathsf R}$ |

In particular $J_{\mathsf L\mathsf I}$ is left Quillen, $J_{\mathsf R\mathsf I}$ is right
Quillen, and identity on any one of $\mathsf I,\mathsf L,\mathsf R$ is both left and right
Quillen. The four failure rows are not interchangeable: each retains the companion preservation
field shown in its row.

For opposites, the pinned definitions give $(W,C,F)^{op}=(W^{op},F^{op},C^{op})$. After the
object-swapping identification $\mathbf2^{op}\cong\mathbf2$,

$$
\mathsf I^{op}=\mathsf I,\qquad \mathsf L^{op}=\mathsf R,\qquad
\mathsf R^{op}=\mathsf L.
$$

$(J_{\mathsf I\mathsf R})^{op}=J_{\mathsf I\mathsf L}$ and
$(J_{\mathsf I\mathsf L})^{op}=J_{\mathsf I\mathsf R}$ under this identification. This is the
basis for the opposite-oriented examples below; no assertion is made just by reusing a left-sided
example with its arrows in the wrong direction.

### The identity adjunction and non-vacuous slices

Write $\varepsilon_{AB}$ for the identity adjunction on the underlying $\mathbf2$, with source
model structure $A$, target model structure $B$, left adjoint $J_{AB}$, and right adjoint
$J_{BA}$. Its existence is ordinary category theory and does not identify the two model
structures. In particular $\varepsilon_{\mathsf I\mathsf L}$ is not Quillen: its left adjoint
fails preservation of cofibrations and its right adjoint $J_{\mathsf L\mathsf I}$ fails
preservation of trivial fibrations. These are two direct checks, not merely a syntactic appeal to
the characterization theorem.

For slices, use $1$, not $0$, for `Over`, and $0$, not $1$, for `Under`:

- $\mathbf2/1$ has objects $u:0\to1$ and $1_1:1\to1$, with one nonidentity morphism whose
  underlying map is $u$; it is isomorphic to $\mathbf2$.
- $0/\mathbf2$ has objects $1_0:0\to0$ and $u:0\to1$, with one nonidentity morphism whose
  underlying map is $u$; it too is isomorphic to $\mathbf2$.

The pinned `Over.lean` definitions detect classes by `f.left`, respectively `f.right`, so these
slices inherit exactly the memberships listed above. Identity post functors on either slice again
have the comparison table. Hence all slice examples below have a genuinely nonidentity test
morphism; they are not vacuous instances accidentally obtained by slicing at the wrong object.

## 3. Core constructors and mapping declarations (lines 49--119)

Ambient `[ModelCategory C]` and `[ModelCategory D]` in every entry in this section are **needed to
state** as currently scoped, for the reason in §1. None is claimed here as a retained truth
hypothesis on the ground that its proof refers to it.

### Class declarations and packaging

- **Lines 49, 54 — `IsLeftQuillen`, `IsRightQuillen`: checked.** Their formation data is explained
  in §1. They contain no additional local premise. Full model categories are stronger than the
  primitive minimum, but are part of the current class signatures.
- **Lines 63, 95 — `IsLeftQuillen.of`, `IsRightQuillen.of`: kept premises, separately.**
  - Left `h₁` (cofibration preservation): $J_{\mathsf I\mathsf L}$ satisfies the retained global
    `h₂` but not `h₁`, by the first comparison row, so it witnesses failure of the conclusion.
  - Left `h₂`: $J_{\mathsf R\mathsf I}$ satisfies `h₁` but not `h₂`, by the third row.
  - Right `h₁` (fibration preservation): $J_{\mathsf I\mathsf R}$ satisfies the retained `h₂`
    but not `h₁`, by the fourth row.
  - Right `h₂`: $J_{\mathsf L\mathsf I}$ satisfies `h₁` but not `h₂`, by the second row.
  The explicit `F`/`G` and the two universally quantified preservation statements are formation
  data/premises, not typeclasses that could be suppressed as unused syntax.

### Cofibration/fibration mapping

- **Line 70 — `IsLeftQuillen.map_cofibration`: both local instances kept.**
  - Delete `[IsLeftQuillen F]`: take $F=J_{\mathsf I\mathsf L}$ and $f=u$. The source
    `[Cofibration f]` holds but $F(u)=u$ is not a target cofibration.
  - Delete `[Cofibration f]`: take $F$ to be identity on $\mathsf L$ (left Quillen) and $f=u$.
    The conclusion is false because $u$ is not an $\mathsf L$-cofibration.
  The objects `X,Y` and morphism `f` are needed to state the conclusion.
- **Line 102 — `IsRightQuillen.map_fibration`: both local instances kept.**
  - Delete `[IsRightQuillen G]`: $G=J_{\mathsf I\mathsf R}$, $f=u$ has source fibration but not
    target fibration.
  - Delete `[Fibration f]`: use identity on $\mathsf R$ and $f=u$, which is not an
    $\mathsf R$-fibration.
  This is the right-oriented example, not the cofibration example with its words merely swapped.

### Trivial-cofibration/trivial-fibration mapping (unchanged helpers, included for completeness)

- **Line 77 — `map_trivialCofibration`: `[IsLeftQuillen F]` and explicit `hf` kept.** For the
  first deletion use $J_{\mathsf R\mathsf I}$ and $u$: its retained source `hf` holds but the
  target is not trivially cofibered. For deletion of `hf`, use identity on $\mathsf I$ and $u$;
  no source trivial-cofibration premise is available and the conclusion is false.
- **Line 109 — `map_trivialFibration`: `[IsRightQuillen G]` and explicit `hf` kept.** For the
  first deletion use $J_{\mathsf L\mathsf I}$ and $u$. For deletion of `hf`, use identity on
  $\mathsf I$ and $u$. All class memberships follow directly from the lists in §2.

### Weak-equivalence mapping

- **Line 83 — `IsLeftQuillen.map_weakEquivalence`: all three local instances kept, separately.**
  - Delete `[IsLeftQuillen F]`: $F=J_{\mathsf R\mathsf I}$, $f=u$. In $\mathsf R$, both retained
    premises `[Cofibration u]` and `[WeakEquivalence u]` hold; in $\mathsf I$, $u$ is not a weak
    equivalence.
  - Delete `[Cofibration f]`: $F=J_{\mathsf L\mathsf I}$ is left Quillen, and $u$ retains
    `[WeakEquivalence u]` in $\mathsf L$ but is not a cofibration. Its image in $\mathsf I$ is not
    a weak equivalence.
  - Delete `[WeakEquivalence f]`: use identity on $\mathsf I$ and $f=u$. The retained
    `[Cofibration u]` holds, but neither the deleted premise nor the conclusion holds.
- **Line 115 — `IsRightQuillen.map_weakEquivalence`: all three local instances kept, separately.**
  - Delete `[IsRightQuillen G]`: $G=J_{\mathsf L\mathsf I}$, $f=u$. Source fibration and weak
    equivalence both hold in $\mathsf L$, but target weak equivalence fails in $\mathsf I$.
  - Delete `[Fibration f]`: $G=J_{\mathsf R\mathsf I}$ is right Quillen; $u$ is a weak
    equivalence but not a fibration in $\mathsf R$, and its image in $\mathsf I$ is not a weak
    equivalence.
  - Delete `[WeakEquivalence f]`: identity on $\mathsf I$ and $u$ gives source fibration but
    false deleted premise and false conclusion.

These six deletion cases are the requested concrete proof that neither Quillen preservation nor
either membership premise is redundant. They use fully verified model structures from §2.

## 4. Adjunction packaging and characterizations (lines 176--242)

Again, `[ModelCategory C,D]` are **needed to state** in the current API. For the WFS-equivalence
lemmas, §1 also records why arbitrary classes without model/WFS structure do not suffice
mathematically.

- **Line 176 — `isLeftQuillen_iff_isRightQuillen`: `adj` kept, not merely proof-used.** If `adj`
  is deleted, take $C=\mathsf I$, $D=\mathsf L$, $F=K:\mathsf I\to\mathsf L$ constant, and
  $G=J_{\mathsf L\mathsf I}$. Then `IsLeftQuillen F` is true, while `IsRightQuillen G` is false
  by the second comparison row. The untethered equivalence is therefore false. With `adj` kept,
  both model instances are needed by the present class signatures and provide the WFS deduction.
- **Line 188 — `isLeftQuillen_iff_cofibrations_le_and_fibrations_le`: `adj` kept.** Delete it and
  take $C=\mathsf R$, $D=\mathsf I$, $F=K:\mathsf R\to\mathsf I$ constant, and
  $G=J_{\mathsf I\mathsf R}$. The left side and the cofibration conjunct on the right are true
  ($K$ sends everything to identities); the fibration conjunct is false on $u$. Thus the bare
  equivalence is false.
- **Line 210 — class `IsQuillen`: checked.** `adj` is needed to state the class; its only field is
  `IsLeftQuillen F`. No extra local premise exists.
- **Line 214 — `instIsQuillen`: `[IsLeftQuillen F]` kept; `adj` needed to state.** The declaration
  is class-valued packaging of the field. Without the premise, $\varepsilon_{\mathsf I\mathsf L}$
  supplies an actual adjunction whose left adjoint is not left Quillen, so the bare class
  conclusion is false. This does not pretend that the wrapper is a deep equivalence.
- **Line 218 — `Adjunction.isLeftQuillen`: `[adj.IsQuillen]` kept; `adj` needed to state.** This
  is projection of the defining field. The same $\varepsilon_{\mathsf I\mathsf L}$ shows the
  conclusion fails if the class premise is simply deleted.
- **Line 222 — `Adjunction.isRightQuillen`: `[adj.IsQuillen]` kept; `adj` needed to state.** With
  $\varepsilon_{\mathsf I\mathsf L}$, the retained adjunction exists but $J_{\mathsf L\mathsf I}$
  is not right Quillen (failure on the trivial fibration $u$). Model structures/WFS are what make
  left and right Quillen agree when the class premise is present.
- **Line 226 — `isQuillen_iff_isLeftQuillen`: checked, no local truth premise.** `adj` and both
  model instances are needed to state the left class. The result is just constructor/field
  conversion of `adj.IsQuillen`, so no qualitative counterexample is invented for it.
- **Line 230 — `isQuillen_iff_isRightQuillen`: checked formation; model/WFS necessity noted.**
  `adj` is needed to state `adj.IsQuillen`; there is no `[adj.IsQuillen]` premise in this
  equivalence to delete. The nontrivial right characterization comes from line 176, so this is
  not merely another field projection.
- **Line 236 — `isQuillen_iff_cofibrations_le_and_fibrations_le`: checked formation; model/WFS
  necessity noted.** `adj` occurs in the conclusion and is needed to state it. No separate
  Quillen-class instance is assumed and hence none can be dropped. The characterization is the
  composition of the constructor equivalence and line 188, not a stand-alone definition.

The model-category WFS specializations that support lines 176 and 188 are the ones being checked
independently in `d2`; this note does not substitute a citation for those small-category WFS
counterexamples.

## 5. Identity, composite, and opposite (lines 255--352)

For all entries, every appearing `[ModelCategory C]`, `[ModelCategory D]`, and `[ModelCategory E]`
is **needed to state** the current class-valued result (including opposite model instances).
There is no `[ModelCategory E]` on declarations that do not involve `E`.

- **Lines 255, 289 — left/right `id`: checked.** There is no local Quillen premise. `C` and its
  category/model instances form `𝟭 C` and the class conclusion. The preservation statements are
  reflexive; no counterexample is required for an assumed Quillen property that is not present.
- **Line 260 — `IsLeftQuillen.comp`: both `[IsLeftQuillen F]` and `[IsLeftQuillen H]` kept.**

  - Delete the premise on `F`: use $F=J_{\mathsf I\mathsf L}$ and $H=\mathrm{id}_{\mathsf L}$.
  - Delete the premise on `H`: use $F=\mathrm{id}_{\mathsf I}$ and
    $H=J_{\mathsf I\mathsf L}$.

  In both rows the remaining premise holds and the composite is $J_{\mathsf I\mathsf L}$, not left
  Quillen. The three model instances form source, intermediate, and target classes.
- **Line 294 — `IsRightQuillen.comp`: both local instances kept, with right orientation.**

  - Delete the premise on the first functor $F:C\to D$: use
    $F=J_{\mathsf I\mathsf R}$, $G=\mathrm{id}_{\mathsf R}$.
  - Delete the premise on $G:D\to E$: use $F=\mathrm{id}_{\mathsf I}$, $G=J_{\mathsf I\mathsf R}$.

  The composite $F\!\cdot\!G=J_{\mathsf I\mathsf R}$ fails right Quillen on the fibration $u$.
- **Line 270 — `IsLeftQuillen.op`: `[IsRightQuillen G]` kept.** Take
  $G=J_{\mathsf I\mathsf R}:D=\mathsf I\to C=\mathsf R$. The premise is false by the fibration
  test. Moreover $G^{op}:D^{op}\to C^{op}$ is $J_{\mathsf I\mathsf L}$ under §2's opposite
  identifications and fails left Quillen on cofibrations. Thus the conclusion survives no simple
  deletion of the premise.
- **Line 304 — `IsRightQuillen.op`: `[IsLeftQuillen F]` kept.** Take
  $F=J_{\mathsf I\mathsf L}:C=\mathsf I\to D=\mathsf L$. Then
  $F^{op}:C^{op}\to D^{op}$ is $J_{\mathsf I\mathsf R}$ and is not right Quillen. This uses the
  correct domain order in `IsRightQuillen F.op`, namely preservation from $C^{op}$ to $D^{op}$.
- **Line 331 — `Adjunction.isQuillen_id`: checked.** Only formation instances occur; the identity
  adjunction is Quillen from the identity left Quillen instance. There is no separate retained
  truth premise.
- **Line 337 — `IsQuillen.comp`: `[adj₁.IsQuillen]` and `[adj₂.IsQuillen]` kept, separately.**
  Use $\varepsilon_{\mathsf I\mathsf L}$ for the non-Quillen factor and the identity adjunction
  for the other factor, in either order. In each case the composite's left adjoint is
  $J_{\mathsf I\mathsf L}$ up to identity composition, hence fails cofibration preservation.
  The intermediate and outer model instances are exactly those needed by that comparison.
- **Line 346 — `IsQuillen.op`: `[adj.IsQuillen]` kept.** Use
  $\varepsilon_{\mathsf I\mathsf L}$. Its opposite has left adjoint
  $(J_{\mathsf L\mathsf I})^{op}=J_{\mathsf R\mathsf I}$, which fails left Quillen on trivial
  cofibrations. Thus the non-Quillen premise-free input really has non-Quillen opposite output;
  the example is not based only on failure of the original left adjoint.

## 6. Four post functors (lines 362--417)

Here `[ModelCategory C,D]` are **needed to state** the slice-model and class conclusions. The
explicit `X:C` or `Y:D` is needed to form the slice and the displayed post functor. It adds no
cofibration/fibration condition. Every retained Quillen instance below is **kept**, with the
following non-vacuous counterexamples.

- **Line 362 — `IsLeftQuillen.overPost`:** delete `[hF : IsLeftQuillen F]` and take
  $F=J_{\mathsf I\mathsf L}$, `X = 1`. On $\mathbf2/1$, `Over.post F` is the comparison
  $J_{\mathsf I\mathsf L}$ on underlying arrows. The nonidentity slice morphism is a source
  cofibration but not a target cofibration.
- **Line 376 — `IsLeftQuillen.underPost`:** same $F$, but `X = 0`. On $0/\mathbf2$ the unique
  nonidentity has underlying $u$, so exactly the cofibration failure above remains.
- **Line 390 — `IsRightQuillen.overPost`:** delete `[hG : IsRightQuillen G]` and take
  $G=J_{\mathsf I\mathsf R}:D=\mathsf I\to C=\mathsf R$, `Y = 1` in $D$. `Over.post G` goes from
  the $\mathsf I$-slice to the $\mathsf R$-slice. Its nonidentity morphism is a source fibration
  but not a target fibration.
- **Line 404 — `IsRightQuillen.underPost`:** same $G$, `Y = 0`. The right-Quillen fibration
  failure persists on $0/\mathbf2$.

The two left examples and two right examples use different comparison rows and the correct
slicing objects; they do not rely on the terminal one-object slices `Over 0` or `Under 1`.

## 7. Four post-adjunctions (lines 430--465)

Both model instances and `adj` are **needed to state** each adjunction/class conclusion. `X`/`Y`
is slice-formation data. The particular CM1 supplementation was identified in §1. For every row,
`[adj.IsQuillen]` is **kept**, not merely a conversion artifact, and deleting it gives the stated
non-vacuous counterexample.

Use $adj=\varepsilon_{\mathsf I\mathsf L}$ throughout these four rows only because its two sides
are separately checked below; the tested side and object differ by declaration.

- **Line 430 — `isQuillen_overPostAdjunctionRight`:** omit `[adj.IsQuillen]`, choose `Y = 1` in
  $D=\mathsf L$. The right adjoint is `Over.post G` for
  $G=J_{\mathsf L\mathsf I}$. On the nonidentity of $\mathbf2/1$ it fails preservation of
  *trivial fibrations* (source $\mathsf L$ has $tF(u)$, target $\mathsf I$ does not). By the
  model-category left/right Quillen equivalence, the post-adjunction is not Quillen. This is a
  direct failure of the side actually used by the declaration's proof.
- **Line 439 — `isQuillen_overPostAdjunctionLeft`:** same adjunction without its Quillen premise,
  `X = 1` in $C=\mathsf I$. The left adjoint `Over.post F`,
  $F=J_{\mathsf I\mathsf L}$, fails preservation of *cofibrations* on that same nonidentity.
  The conclusion therefore fails. Here `ModelCategory C` also supplies the pullbacks in the
  adjunction term itself.
- **Line 448 — `isQuillen_underPostAdjunctionLeft`:** same premise deletion, `X = 0`.
  `Under.post F` again has the nonidentity cofibration failure, now on $0/\mathbf2$.
- **Line 457 — `isQuillen_underPostAdjunctionRight`:** same premise deletion, `Y = 0` in
  $D=\mathsf L$. The right adjoint `Under.post G` fails preservation of *trivial fibrations* on
  the nonidentity of $0/\mathbf2$. Here `ModelCategory D` supplies the pushouts in the adjunction
  term itself.

Each example tests the specific left or right side used to conclude Quillenness, so no example is
being silently transported from `Over` to `Under` or from `postAdjunctionLeft` to
`postAdjunctionRight` without its orientation check.

## 8. `Over.map` and `Under.map` (lines 472--518)

- **Line 472 — `Over.isLeftQuillen_map`: checked.** `[ModelCategory C]` is needed to state the
  two slice model structures and the current class. `X,X'` and `x:X→X'` are needed to form
  `Over.map x`. There is deliberately no `[Cofibration x]`, `[Fibration x]`, or
  `[WeakEquivalence x]` premise: `Over.map x` leaves the underlying morphism `f.left` unchanged,
  for every `x`. No such extra hypothesis is necessary, and no non-vacuity claim about `x` is
  needed.
- **Line 485 — `Over.isQuillen_mapPullbackAdj`: checked.** The same data forms
  `Over.mapPullbackAdj x`; `ModelCategory C` supplies both the slice model structures and the
  required pullbacks along `x`. This is class-valued conversion of the already established
  left-Quillen property of `Over.map x`, not an additional theorem requiring a premise on `x`.
- **Line 500 — `Under.isRightQuillen_map`: checked, dual orientation.** `Under.map x` goes from
  `Under X'` to `Under X` and leaves `f.right` unchanged. Again only `ModelCategory C` and the
  formation data occur; no fibration/cofibration/weak-equivalence assumption on `x` is required.
- **Line 513 — `Under.isQuillen_mapPushoutAdj`: checked, dual orientation.** `ModelCategory C`
  supplies the slice model structures and pushouts along `x`. The right Quillen functor is
  `Under.map x : Under X' ⥤ Under X`, and the left adjoint is pushout along `x`. This is not
  composition of adjunctions and has no omitted hypothesis on `x`.

In all four entries, removing `x` rather than replacing the declaration by a different functor
would remove meaning from the conclusion: `needed to state`. There are no concrete morphism-class
instances here that require a kept-hypothesis counterexample.

## 9. Coverage index

The following source-offset groups are covered individually above:

- 49, 54, 63, 70, 77, 83, 95, 102, 109, 115;
- 176, 188, 210, 214, 218, 222, 226, 230, 236;
- 255, 260, 270, 289, 294, 304, 331, 337, 346;
- 362, 376, 390, 404;
- 430, 439, 448, 457;
- 472, 485, 500, 513.

That is 40 declaration offsets, including the unchanged core helpers and class declarations, plus
all mapping/opposite/slice orientation rows in the r1 revision. For every `map_weakEquivalence`
row the offsets covered are the three local instances in source order: Quillen,
cofibration/fibration, weak equivalence. For the composite rows the two competing Quillen
premises are tested separately. The three offsets 137, 158, and 167 belong to `d2` as stated in
§0; combining this note with `d2` gives coverage of all 43 declaration commands in the file.

No declaration-specific hypothesis was marked `dropped` or `derived` merely because a proof term
appears not to mention it, and no retained content premise in this scope lacks a model-category
counterexample.
