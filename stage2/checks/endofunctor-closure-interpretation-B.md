# Interpretation: `endofunctor-closure-B`

## Scope and overall judgement

This is a semantic audit, not a claim of compilation, proof checking, or repository verification. I read the literal current sources `TauCeti/CategoryTheory/MorphismProperty/Factorization.lean` (the actual tree inserts `CategoryTheory/` into the requested path) and `TauCeti/CategoryTheory/Presentable/Equifier.lean`, with relevant current Mathlib. I did not use roadmap/progress material or stale reports.

**Judgement:** the constructions and closure statements are ordinary-category-theory faithful. Factor order, transformation directions, one-sided preservation, and the algebra example are correct. I found no hidden WFS, accessibility, presentability, cardinality, small-category, global-(co)limit, or creation premise. The substantive retained premises are justified by explicit countermodels in Q3, not merely by their use in proofs.

Qualifications: the concrete tests are anonymous `example`s; “nontrivial” for the range must not mean “of cardinality greater than one”; and current Mathlib has a **specialized** small-object overlap with `rFun`/`point`, recorded in Q5.

## Q1. Literal statements and ordinary reconstruction

### WFS 3.1.1: endofunctors and transformations

The only section parameters are `{C : Type u} [Category C]`, `{L R : MorphismProperty C}`, and arbitrary explicit `F : FunctorialFactorizationData L R`. Mathlib gives `F` a middle-object functor `Z : Arrow C ⥤ C`, natural transformations `i : Arrow.leftFunc ⟶ Z` and `p : Z ⟶ Arrow.rightFunc`, a factorization equality, and `L`/`R` membership fields. No `IsWeakFactorizationSystem` value is added.

For an arrow `g`, literally
$$
 (F.lFun).obj(g)=Arrow.mk(F.i.app(g)),\qquad
 (F.rFun).obj(g)=Arrow.mk(F.p.app(g)).
$$
Thus `lFun` returns the **first** factor $i_g:g.left\to F.Z(g)$, while `rFun` returns the **second** factor $p_g:F.Z(g)\to g.right$. For $\alpha:f\to g$ in `Arrow C`, their map components are respectively $(\alpha.left,F.Z.map(\alpha))$ and $(F.Z.map(\alpha),\alpha.right)$.

The orientations are correct. For `lFun`, `F.i.naturality α` is
$$
 \alpha.left\gg i_g=i_f\gg F.Z.map(\alpha),
$$
exactly the `Arrow.homMk` square. For `rFun`, `F.p.naturality α` is
$$
 F.Z.map(\alpha)\gg p_g=p_f\gg\alpha.right.
$$
Functoriality is pair functoriality: on identities and composites, the two components reduce to the original arrow-component laws and functoriality of `F.Z`.

The transformations are not reversed:
$$
 F.copoint:F.lFun\longrightarrow𝟭(Arrow C),\qquad
 (F.copoint)_f=(𝟙_{f.left},p_f):i_f\longrightarrow f,
$$
$$
 F.point:𝟭(Arrow C)\longrightarrow F.rFun,\qquad
 (F.point)_f=(i_f,𝟙_{f.right}):f\longrightarrow p_f.
$$
Their square equations are $i_f\gg p_f=f$ after the boundary identity laws. Copoint naturality has trivial left equation and right equation $F.Z(\alpha)\gg p_g=p_f\gg\alpha.right$, namely `F.p.naturality α`. Point naturality has left equation $\alpha.left\gg i_g=i_f\gg F.Z(\alpha)$, namely `F.i.naturality α`, and trivial right equation. Hence the `simp`/identity steps are semantically explained by the factorization identity, not justified by casts or exits.

No co/monad multiplication or unit laws are supplied. `point` and `copoint` are only the displayed natural transformations, not aliases for a monad, comonad, WFS realization, coalgebra, or algebra result.

### AL 1.2.2: single equifier

The definition is exactly $equifier\,\phi\,\psi\,X := (\phi.app\,X=\psi.app\,X)$, with named two-way membership API. The joint version is separately $\forall i,(\phi\,i).app X=(\psi\,i).app X$, with arbitrary `ι : Type t`, not a finite or smallness-bounded index.

For `equifier_isClosedUnderIsomorphisms`, Mathlib's field order is `of_iso e hX`, with `e : X ≅ Y` and source membership `hX`. Put $q=F.map(e.hom)$, $r=G.map(e.hom)$. Naturality and `hX` give
$$
 q\gg\phi_Y=\phi_X\gg r=\psi_X\gg r=q\gg\psi_Y.
$$
Every functor sends `e.hom` to an isomorphism, so `q` is epi and canceling it yields $\phi_Y=\psi_Y$. No separate preservation assumption on either functor is hidden, and `hX` is not derived from `e`.

For `mem_equifier_of_isColimit`, binders are exactly arbitrary universes/categories for `J`, `{D : J ⥤ K}`, `{c : Cocone D}`, `[PreservesColimit D F]`, then explicit `hc : IsColimit c` and `hD : ∀ j, equifier φ ψ (D.obj j)`. For every leg $\ell_j$,
$$
 F\ell_j\gg\phi_{c.pt}=\phi_{D_j}\gg G\ell_j
 =\psi_{D_j}\gg G\ell_j=F\ell_j\gg\psi_{c.pt}.
$$
`(isColimitOfPreserves F hc).hom_ext` gives precisely the middle equality. The `change` exposes this precomposition equation. `simpa only [Functor.const_obj_obj]` only reduces the constant diagram object in naturality to `c.pt`. Legs are used jointly by colimit `hom_ext`, not assumed individually epi. `G` preserves nothing.

For `mem_equifier_of_isLimit`, only `[PreservesLimit D G]` occurs, with explicit `hc` and `hD`. For $\pi_j:c.pt\to D_j$,
$$
 \phi_{c.pt}\gg G\pi_j=F\pi_j\gg\phi_{D_j}
 =F\pi_j\gg\psi_{D_j}=\psi_{c.pt}\gg G\pi_j,
$$
and preserved-`G`-limit `hom_ext` finishes. This is the correct reversed component direction; no individual mono or preservation by `F` is assumed.

The shape instances have no finite-shape restriction: `J : Type w` with `[Category.{w'} J]` is arbitrary, with respectively `[PreservesColimitsOfShape J F]` or `[PreservesLimitsOfShape J G]`. Their actual fields are `colimitsOfShape_le` and `limitsOfShape_le`. They unpack an existing `ColimitOfShape`/`LimitOfShape` presentation—including its universal property and `prop_diag_obj`—and invoke the explicit per-(co)cone theorem. They do not hide `hc`/`hD`, assume existence of ambient (co)limits, or promote preservation to creation.

## Q2. Public characterization, examples, and non-vacuity

### Sixteen genuinely consumable formulas

The public API has the expected sixteen lemmas: `lFun_obj`, `lFun_obj_left/right/hom`, `lFun_map_left/right`; `rFun_obj`, `rFun_obj_left/right/hom`, `rFun_map_left/right`; `copoint_app_left/right`; and `point_app_left/right`. Together with the four public `[expose]` data definitions, these expose all object endpoints/arrows, both arrow-morphism components, and both square-transformation components. They are not existential corollaries and do not require importing the whole project. Their public statements depend only on the publicly imported factorization API; the concrete range import is used for tests.

There is no material full-object limitation. A client needing a whole object has `lFun_obj`/`rFun_obj`; one needing a whole arrow morphism or square uses `Arrow.hom_ext` and its left/right formulas. Naturality remains available as a structure field. Separate named whole-map or whole-`app` equalities would be convenience API, not missing semantic information.

### Bool-to-PUnit range factorization

For the concrete test in `Type 0`, with $f:Bool\to PUnit$ and $f(b)=unit$, the existing Mathlib constructor (with no WFS premise) has
$$
 Z(f)=Set.range(f),\quad i_f(b)=\langle unit,\langle b,rfl\rangle\rangle,\quad p_f(y)=y.val.
$$
Consequently the four literal examples have the correct factors: the `.right` of `lFun` and `.left` of `rFun` are the actual `Set.range` subtype; copoint's right component is $y\mapsto y.val$; and point's left component is $b\mapsto\langle unit,\langle b,rfl\rangle\rangle$.

This is non-vacuous and a real factorization, not a terminal-input trick. `Bool` is inhabited, and $b=false$ exhibits a range element. The first map is surjective by its witness constructor; the second is injective because `Subtype.val` is injective; and
$$
 p_f(i_f(b))=(\langle unit,\langle b,rfl\rangle\rangle).val=unit=f(b).
$$
The range happens to be a singleton. Therefore “nontrivial middle object” can mean explicit/inhabited rather than vacuous, but not cardinality $>1$ or non-isomorphic to `PUnit`. The examples do not separately name a `Nonempty` theorem or restate surjectivity/injectivity; these follow from the definitions and the constructor's existing `hi`/`hp` fields.

### Identity-endofunctor algebra witness

For `A B : Endofunctor.Algebra (𝟭 (Type u))`, the transformation $\phi:forget\Rightarrow forget$, $\phi_A=A.str$, really is natural. An algebra morphism $f:A\to B$ has $f.f\gg B.str=A.str\gg f.f$ (`f.h`), precisely naturality of `phi`. The second transformation is the identity on `forget`, with component $𝟙_{A.a}$, so the equifier at `A` is exactly $A.str=𝟙_{A.a}$.

If $q=e.hom.f$ is the underlying function of an algebra isomorphism, then $B.str\circ q=q\circ A.str$. Given $A.str=id$, $B.str\circ q=q$, and bijectivity of `q` gives $B.str=id$. This is the general repleteness argument specialized to `forget`. It transports the identity/fixed-point equation, **not equality of algebra objects**. “Isomorphism of sets-with-endomorphism” includes algebra compatibility; a bare carrier bijection is not enough.

The final equivalence $A.str=id\iff\forall x,A.str(x)=x$ is ordinary function extensionality. Non-vacuity is concrete: use `Bool` with identity structure for both algebras; any carrier bijection commuting with the identities, including Boolean swap, gives an algebra isomorphism satisfying premise and conclusion. The identity/top and full-subcategory inclusion examples remain faithful. No presentability, accessibility, or (co)limit creation is claimed.

## Q3. Adversarial models for retained premises

Throughout, $\mathbf0$ is the empty type, $\mathbf1=PUnit$, and $\mathbf2=Bool$. These are ordinary mathematical countermodels in `Type`, not separately compiled Lean artifacts.

### (a) Source preservation is necessary for colimits

Let `K` be thin with objects $a,b,c$, identities, and only nonidentities $a\to c$, $b\to c$; `a` and `b` are incomparable. Over the discrete binary diagram, `c` is the coproduct with these legs. Define functors to `Type` by
$$
 Fa=Fb=\mathbf0,\quad Fc=\mathbf1;\qquad Ga=Gb=\mathbf0,\quad Gc=\mathbf2,
$$
with unique maps on arrows. Define $\phi,\psi:F\Rightarrow G$ by $\phi_a=\psi_a=id_\mathbf0$, $\phi_b=\psi_b=id_\mathbf0$, but $\phi_c(*)=false$, $\psi_c(*)=true$. Naturality is automatic because the two nontrivial squares have empty common domain.

Then `hc` and `hD` hold, but `c` is outside the equifier. `F` does not preserve the coproduct: the colimit of $Fa,Fb$ is $\mathbf0\sqcup\mathbf0=\mathbf0$, whereas $Fc=\mathbf1$; the `F`-cocone cannot mediate to the empty coproduct cocone. Omitting `[PreservesColimit D F]` is therefore unsound, as is omitting shape-wise source preservation for binary coproducts.

### (b) Target preservation is necessary for limits

In `Kᵒᵖ`, `c` with $c\to a$, $c\to b$ is the product. Take
$$
 Fa=Fb=Fc=\mathbf1,\qquad Ga=Gb=\mathbf1,\quad Gc=\mathbf2.
$$
`F` is constant singleton and the two `G` maps `Bool → PUnit` are unique. Let $\phi_x=\psi_x=id_\mathbf1$ for $x=a,b$, while $\phi_c,\psi_c:\mathbf1\to\mathbf2$ select false/true. Naturality holds: composing either selection with the unique map to `PUnit` gives the unique endomorphism of `PUnit`.

Again `hc` and `hD` hold while membership at `c` fails. `G` fails product preservation since $Ga\times Gb=\mathbf1$, not $\mathbf2=Gc$. `F` is constant and does preserve this product, so preservation by the other functor cannot repair omission of `[PreservesLimit D G]`. This also defeats dropping target shape-wise preservation.

### (c) Diagramwise membership `hD` cannot be omitted

Use an inhabited one-object discrete index and a one-object identity-only ambient `K`. Let `D` select the sole object `x`, with identity unary cocone/cone. These are absolute colimit and limit presentations, preserved by every functor. Let `F`, `G` be constant functors `K ⥤ Type` with values $\mathbf1$, $\mathbf2$. Let `phi` everywhere select false and `psi` everywhere select true; constancy makes both natural.

For both colimit and limit statements, `hc` and required preservation hold, but `hD` fails at the sole inhabited diagram object and the conclusion fails. The inhabited index avoids empty-index vacuity.

### (d) The universal-property premise `hc` cannot be omitted

For colimits, restrict the first thin category to $a,c$ with one nonidentity $u:a\to c$. Let a one-object diagram select `a`, but display the cocone with point `c`, leg `u`. Retain $Fa=Ga=\mathbf0$, $Fc=\mathbf1$, $Gc=\mathbf2$, unique empty-domain maps, equal empty identities at `a`, and false/true selections at `c`. The unary cocone at `a` with identity leg is an absolute colimit, so `F` satisfies preservation for this diagram, and `hD` holds. The displayed cocone is not a colimit: mediating to the canonical `a`-cocone would require nonexistent $c\to a$. The conclusion at `c` is false.

For limits, use the opposite thin category with $u^{op}:c\to a$, the unary diagram selecting `a`, and cone point `c`. Take `F` constant at $\mathbf1$, $Ga=\mathbf1$, $Gc=\mathbf2$, equal identity components at `a`, and false/true selections at `c`. Naturality holds as in (b). `G` preserves the actual absolute unary limit at `a`, and `hD` holds, but the displayed cone is not a limit: mediation from the canonical cone would require nonexistent $a\to c$. Membership at `c` again fails. These models contain genuine preservation and source membership.

### (e) Source membership `hX`/`hA` cannot be omitted

Take the identity-endofunctor algebra `A` on `Bool` with structure map constant `false`, and let `B=A`, `e=Iso.refl A`. Identity algebra-morphism compatibility holds, so this is a genuine algebra isomorphism. Yet $A.str\ne id$ (evaluate at `true`), and that same inequality is the desired conclusion at `B`. An isomorphism alone does not manufacture source membership. `PUnit` would collapse this test because every endomorphism there is identity.

Closure along an arbitrary non-isomorphic algebra morphism is also false: take `A` on `PUnit` with identity structure, `B` on a three-element set whose structure fixes `0` and swaps `1,2`, and the non-bijective algebra morphism constant at fixed point `0`. Source identity holds but target identity fails. No non-isomorphism generalization is claimed.

### Exact declinations

No countermodel is claimed for replacing arbitrary `FunctorialFactorizationData` by a precisely specified weaker record: that is a separate, unasserted generalization. Likewise, `Type` and the identity endofunctor are chosen witness data, not premises claimed necessary for general equifier closure. With those distinctions, every substantive retained premise in the per-(co)cone closures and repleteness has a concrete countermodel above.

## Q4. Documentation, change steps, and deferred content

* The (co)limit `change` steps expose exactly the preserved mapped-(co)cone leg equations needed by `hom_ext`. `Functor.const_obj_obj` explains the constant-diagram object unfold. The fixed-point `change` exposes `A.str = 𝟙 A.a` as equality of Type functions. Copoint/point simplifications use `F.fac_app` and identity laws.
* The supplied preservation typeclasses are exactly those displayed. In repleteness, `Epi (F.map e.hom)` follows from functor-maps-isomorphisms, not an undeclared preservation/accessibility instance.
* The wrappers preserve existing (co)cones and universal properties; they do not create (co)limits in the full subcategory or assert preservation by its inclusion. Full-subcategory morphisms remain unrestricted underlying morphisms.
* Arbitrary `J : Type w` with `Category.{w'} J` is not a `SmallCategory` restriction. No essential-smallness, cardinal bound, finite shape, accessible category, presentable object, or global (co)limit-existence premise occurs. Smallness conditions in imported generic Mathlib modules are not inputs to these instances.
* Deferred items remain deferred: co/monad laws, WFS realization, subsequent coalgebra/algebra constructions, lifting (`llp_rlp` does not occur), joint-equifier accessibility/closure, accessibility/presentability, and full-subcategory (co)limit creation. Joint-equifier basics and anonymous examples do not replace these targets.
* Target results are public in `CategoryTheory.MorphismProperty.FunctorialFactorizationData` and `CategoryTheory`, respectively. Helpers precede and support them. The Bool/range and algebra tests are anonymous examples, hence not named consumable non-vacuity theorems; this is a test/API limitation, not a missing target construction.

## Q5. Semantic duplicate and placement review

The current-Mathlib exact-name scan found no `lFun`, `rFun`, equifier definitions, or equifier closure declarations. A statement-oriented scan found a real specialized overlap:

* `CategoryTheory.SmallObject.functor` sends an arrow to `Arrow.mk (πFunctorObj ...)`, with map components `(functorMap ..., τ.right)`, hence has the **second-factor/rFun shape**.
* `CategoryTheory.SmallObject.ε : 𝟭 (Arrow C) ⟶ SmallObject.functor` has components `(ιFunctorObj ..., 𝟙 _)`, hence has the **point shape**.

These are one-step small-object constructions with bespoke pushout and indexed-coproduct assumptions, not definitions for arbitrary `F`, and Mathlib supplies no corresponding general `lFun`/`copoint` pair there. This is conceptual specialization/overlap, not an exact replacement for the general statements or evidence that the new definitions are aliases. `Arrow.mapArrow` changes the ambient arrow category and is not a factorization endofunctor.

No current-Mathlib statement-level counterpart of the equifier isomorphism/colimit/limit closures emerged from scanning component-equality properties, preserved-(co)limit `hom_ext`, and `ObjectProperty` closures. Generic `ObjectProperty.prop_of_isColimit`/`prop_of_isLimit` consume an already asserted closure instance; they do not duplicate establishing that instance from preservation. Public generic factor-functor API beside `MorphismProperty.Factorization` is canonical/reusable, and the equifier API similarly populates generic `ObjectProperty` fields rather than hiding helpers inside later accessibility results.

Within the two permitted main-tree target files there is no second declaration of these statements. Under the instruction to read only those two Tau Ceti files and relevant Mathlib, I did not inspect other Tau Ceti modules, so I make no further repository-wide duplicate-absence claim beyond the current-Mathlib search and the literal targets.

## Bottom line

The modules implement the intended elementary factorization endofunctors and equifier closures with the right data and no inflated hypotheses. Ordinary consumption is supported by complete component formulas. The range and fixed-point examples are meaningful and inhabited, while later WFS/accessibility/coalgebra/creation claims remain absent. Q3 supplies direct models showing why preservation, `hc`, `hD`, and `hX` cannot simply be deleted.
