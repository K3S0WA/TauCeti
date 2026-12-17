# Semantic review: ordinal chains and Quillen adjunctions

## Scope and verification status

Independent ordinary-mathematics reading of current working-tree `TauCeti/CategoryTheory/Presentable/OrdinalChains.lean` and `TauCeti/AlgebraicTopology/ModelCategory/Quillen.lean`, with current vendored Mathlib APIs. No roadmap, progress record, or other member's findings was used. No source file was edited and no build, `#check`, or fresh elaboration was run. This is a source-level mathematical audit, not compiler verification. Git reports `OrdinalChains.lean` untracked and `Quillen.lean` modified, so previous build output could be stale. Toolchain pin: Lean 4.37.0; Mathlib: `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.

Throughout $F:C\to D$ is left adjoint to $G:D\to C$, with unit $\eta$ and counit $\varepsilon$.

## 1. Regular cardinals and ordinal chains

Let $\lambda,\kappa$ be regular cardinals in universe $w$, $\lambda\leq\kappa$. Write $|\lambda|$ for the initial ordinal of $\lambda$, regarded as the poset category of ordinals $<\lambda$. This is `lam.ord.ToType`, with no added greatest element.

`CategoryTheory.hasColimitsOfShape_ord_toType_and_preservesColimitsOfShape` returns $A\wedge(B_\kappa\wedge B_\lambda)$:

* **A.** A $\lambda$-accessible category $C$ has a colimit for every diagram $|\lambda|\to C$.
* **B$_\kappa$.** A $\lambda$-accessible $F:C\to D$ preserves colimits of every essentially-$w$-small $\kappa$-filtered shape $J$.
* **B$_\lambda$.** The same $F$ preserves colimits of shape $|\lambda|$.

“Preserves” is conditional: if a source diagram has a colimit cocone, its image is a colimit cocone. B does not assert existence in $C$ or $D$, creation/reflection, or cocompleteness of $D$. There is no accessibility or filtered-colimit-existence hypothesis on source or target in B. `F.IsCardinalAccessible lam` directly supplies preservation on $w$-small $\lambda$-filtered shapes.

Regularity of $\lambda$ makes $|\lambda|$ $\lambda$-filtered: every family of fewer than $\lambda$ indices is bounded. A then follows from the filtered-colimits part of accessibility of $C$, and B$_\lambda$ directly from accessibility of $F$. Separately, $\lambda\leq\kappa$ implies every $\kappa$-filtered $J$ is $\lambda$-filtered: fewer than $\lambda$ arrows entails fewer than $\kappa$. Thus $\lambda$-accessible $F$ upgrades to $\kappa$-accessible; passage to an essentially small model gives B$_\kappa$.

Mathematically A needs only $\lambda$ and accessibility of $C$; B$_\lambda$ needs only $\lambda$ and accessibility of $F$; B$_\kappa$ is the clause using $\kappa$ and $\lambda\leq\kappa$. Neither B clause depends on A. Formally, a standalone declaration with fewer hypotheses would have to be restated; this theorem is one conjunction.

Objects and morphisms of $C,D$ have independently declared universes. In B$_\kappa$, $J$ also has independent universes but must be `EssentiallySmall.{w}`: the assertion is not for arbitrary large filtered indices. The ordinal shape is already $w$-small, so A and B$_\lambda$ need no explicit essential-smallness premise.

The anonymous `Type`/identity example takes $C=\mathrm{Type}\,w$ and $F=\mathrm{id}_{\mathrm{Type}\,w}$. Current Mathlib makes `Type w` locally $\lambda$-presentable, hence $\lambda$-accessible, and identity $\lambda$-accessible. It yields the stated chain colimits and both preservation clauses. This proves non-vacuity, not necessity of the regularity, comparison, or smallness hypotheses.

**Counterexample to reversing the comparison.** It is false that $\kappa$-accessibility implies $\lambda$-accessibility merely because $\lambda\leq\kappa$. In sets,
$$F=\operatorname{Hom}_{\mathrm{Set}}(\mathbb N,-)$$
is $\aleph_1$-accessible because $\#\mathbb N=\aleph_0<\aleph_1$, but not $\aleph_0$-accessible. Indeed $\mathbb N$ is the filtered colimit of its finite subsets. After applying $F$, every element from a stage gives a map $\mathbb N\to\mathbb N$ with finite image, so the comparison misses $\mathrm{id}_{\mathbb N}$. Likewise $\mathbb N$ as a poset is $\aleph_0$-filtered but not $\aleph_1$-filtered: its countable set of elements has no upper bound. These are explicit counterexamples to the reverse reading, not extra hypotheses for the valid forward result.

## 2. Meaning and orientation of `IsQuillen`

Here $C,D$ (and $E$ for composition) carry `ModelCategory` structures, with independently parameterized object and morphism universes. No Quillen-equivalence hypothesis is assumed.

For a model category $M$, write $\mathbf C_M,\mathbf F_M,\mathbf W_M$ for its classes, $\mathbf{TC}_M=\mathbf C_M\cap\mathbf W_M$, and $\mathbf{TF}_M=\mathbf F_M\cap\mathbf W_M$.

`IsLeftQuillen F` says exactly
$$i\in\mathbf C_C\Rightarrow Fi\in\mathbf C_D,\qquad i\in\mathbf{TC}_C\Rightarrow Fi\in\mathbf{TC}_D.$$
`IsRightQuillen G` says exactly
$$p\in\mathbf F_D\Rightarrow Gp\in\mathbf F_C,\qquad p\in\mathbf{TF}_D\Rightarrow Gp\in\mathbf{TF}_C.$$
For a fixed adjunction, `adj.IsQuillen` is by definition the first pair. The two weak factorization systems and transposition of lifting squares give the equivalence with the second pair. More precisely, $F$ preserving cofibrations corresponds to $G$ preserving trivial fibrations; $F$ preserving trivial cofibrations corresponds to $G$ preserving fibrations. This is not a claim about unrelated functors without an adjunction.

For lifting notation, `T.rlp.llp` is $\operatorname{LLP}(\operatorname{RLP}(T))$ (the double `llp_rlp` closure), not `T.llp.rlp`. The general inclusion is $T\leq T.rlp.llp$ (`T.le_llp_rlp`), with `T.rlp.llp.rlp = T.rlp` and `T.llp.rlp.llp = T.llp`. No general equality $T=T.rlp.llp$ follows.

### Identity, composition, opposites

`CategoryTheory.Adjunction.isQuillen_id` concerns $\mathrm{id}_C\dashv\mathrm{id}_C$. Identity preserves both left and both right classes.

For $F\dashv G:C\leftrightarrows D$ and $H\dashv I:D\leftrightarrows E$, `CategoryTheory.Adjunction.IsQuillen.comp` gives
$$H\circ F\dashv G\circ I:C\leftrightarrows E,$$
i.e. `F ⋙ H ⊣ I ⋙ G`. On a (trivial) cofibration in $C$, first apply $F$, then $H$. On the right, first apply $I$, then $G$. It is not $F\circ H$ or $I\circ G$.

`CategoryTheory.Adjunction.IsQuillen.op` gives
$$G^{\mathrm{op}}\dashv F^{\mathrm{op}}:D^{\mathrm{op}}\leftrightarrows C^{\mathrm{op}}.$$
Unit and counit reverse and interchange. In canonical opposite model structures, (trivial) cofibrations in $D^{\mathrm{op}}$ are reversed (trivial) fibrations in $D$. Applying $G^{\mathrm{op}}$ amounts to applying $G$ and reversing. The result is a (trivial) cofibration in $C^{\mathrm{op}}$ because original $G$ preserves (trivial) fibrations. Thus the proof correctly starts from right-Quillenness of $G$; it does not use $F$ in the wrong variance.

A Quillen adjunction only preserves the relevant classes. A **Quillen equivalence** additionally has derived unit/counit isomorphisms, equivalently a derived equivalence of homotopy categories. This is weaker than equivalence of the original categories but strictly stronger than Quillen adjunction.

**Explicit counterexample to that strengthening.** Let $\mathbf1$ be terminal and give $\mathrm{Set}$ its minimal model structure: all maps are cofibrations and fibrations, and weak equivalences are isomorphisms. Let $L:\mathbf1\to\mathrm{Set}$ choose $\varnothing$ and $R:\mathrm{Set}\to\mathbf1$ be unique. Then $L\dashv R$ since $\operatorname{Hom}_{\mathrm{Set}}(\varnothing,S)$ is a singleton. It is Quillen: $L$ sends the only map to $\mathrm{id}_\varnothing$, a cofibration and weak equivalence; right preservation is automatic in $\mathbf1$. But $\operatorname{Ho}(\mathrm{Set})\simeq\mathrm{Set}$ and $\operatorname{Ho}(\mathbf1)\simeq\mathbf1$ are not equivalent, so this Quillen adjunction is not a Quillen equivalence.

The named APIs are `Adjunction.isQuillen_id`, `Adjunction.IsQuillen.comp`, and `Adjunction.IsQuillen.op` under the `CategoryTheory` root. The latter two take explicit Quillen proofs; they are not automatic typeclass instances.

## 3. The two slice adjunctions

For $Y\in D$, `Over.postAdjunctionRight adj` gives
$$C/GY\ \rightleftarrows\ D/Y.$$
The left adjoint sends $(A,f:A\to GY)$ to
$$FA\xrightarrow{Ff}FGY\xrightarrow{\varepsilon_Y}Y.$$
The right adjoint is `Over.post G`, sending $g:B\to Y$ to $Gg:GB\to GY$. No pullback occurs. Since $G$ is right Quillen and over-category classes are detected by `.left`, `Over.post G` preserves fibrations and trivial fibrations. The right criterion proves `Adjunction.isQuillen_overPostAdjunctionRight`.

For $X\in C$, `Under.postAdjunctionLeft adj` gives
$$X/C\ \rightleftarrows\ FX/D.$$
The left adjoint is `Under.post F`, sending $X\to A$ to $FX\to FA$. The right adjoint is `Under.post G ⋙ Under.map (adj.unit.app X)`, sending $g:FX\to B$ to
$$X\xrightarrow{\eta_X}GFX\xrightarrow{Gg}GB.$$
This `Under.map` is precomposition, not pushout. Since $F$ is left Quillen and under-category classes are detected by `.right`, `Under.post F` preserves cofibrations and trivial cofibrations. This proves `Adjunction.isQuillen_underPostAdjunctionLeft`.

There are four conditional helpers under `HomotopicalAlgebra`: `IsLeftQuillen.overPost`, `IsLeftQuillen.underPost`, `IsRightQuillen.overPost`, `IsRightQuillen.underPost`. Each requires its corresponding preservation hypothesis. It is wrong to summarize them as only “left for Over, right for Under”: `.left` and `.right` describe underlying components. The helpers are not final adjunction theorems; the final over proof invokes the right helper and final under proof the left helper.

No (co)fibration or (co)fibrancy condition on $X,Y$ occurs or is needed. Standard slice model structures allow arbitrary base objects.

Orientation traps: `Over.postAdjunctionLeft` is the different pullback construction; `Under.postAdjunctionRight` is the different pushout construction. Neither substitutes for the declarations above.

## 4. Base change in under-categories

For arbitrary $x:X\to X'$ in a model category $C$,
$$\operatorname{Under.map}x:X'/C\longrightarrow X/C$$
sends $g:X'\to A$ to $g\circ x:X\to A$, leaving the underlying morphism $u:A\to B$ unchanged. Fibrations and trivial fibrations in both under-categories are defined by this `.right` morphism, so precomposition is right Quillen. This is `CategoryTheory.Under.isRightQuillen_map`, with no condition on $x$.

Finite colimits provide pushouts along $x$. The left adjoint
$$x_!:X/C\longrightarrow X'/C$$
sends $h:X\to A$ to $X'\to X'\sqcup_X A$. It is `Under.pushout x`; `Under.mapPushoutAdj x` is $x_!\dashv x^*$, where $x^*=\operatorname{Under.map}x$. `CategoryTheory.Under.isQuillen_mapPushoutAdj` proves this pair Quillen by the right criterion.

No separate hypothesis that pushout preserves cofibrations is assumed. But since `IsQuillen` entails left-Quillenness, the conclusion does imply this particular under-category pushout functor preserves cofibrations and trivial cofibrations. Do not claim that no such consequence exists, nor generalize to unrelated functors or over-category pullbacks.

## 5. Non-vacuity and limitations

Let $\mathbf T=\mathrm{Discrete}(\mathrm{PUnit})$ with cofibrations, fibrations, and weak equivalences all the isomorphisms. It is a model category: all requirements are immediate since only identities occur. The trivial classes are again isomorphisms.

Take $C=D=\mathbf T$, $F=G=\mathrm{id}$, identity adjunction, $X=Y=*$, and $x=\mathrm{id}_*$. Both slices are terminal, units and counits reduce to identities, and this instantiates both special slice adjunctions, all four helpers, `Under.isRightQuillen_map`, and `Under.isQuillen_mapPushoutAdj` without extra base hypotheses. `Under.pushout id` is naturally isomorphic to identity (and the whole under-category is terminal).

A second terminal-model-category instantiation with $C=D=E=\mathbf T$ exercises `isQuillen_id`, composition of identity with itself, and its opposite; the opposite is terminal too.

These examples show that the statements and required model/slice classes are inhabited and have no hidden nonterminal premise. Because everything collapses, they do **not** test nontrivial arrow formulas, distinguish map from pullback/pushout variants, prove hypothesis necessity, compute arbitrary classes, or give a nontrivial Quillen equivalence. The explicit counterexamples above address the rejected reverse cardinal upgrade and the Quillen-equivalence strengthening. No stronger converse or generalization belongs to the reviewed declarations.
