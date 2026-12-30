# MC §6.2.5 interface (fixed before Lean edits)

Base/worktree: `a9bd1025b3d11cf379d0083f94408e05590bc306`,
`mc/diagram-homotopy-colimits`. Only the named worktree and this scratch directory are used.

## Actual predicates and universes

`IsHomotopyColimitCocone W L LJ c` and
`IsHomotopyLeftKanExtension (restrictionLocalizerMorphism W f) LD' LD η` are the
accepted localized universal properties. Here `W = weakEquivalences M`; each diagram
localization has property `(weakEquivalences M).functorCategory K`. The small index
categories `J : Type uJ` and `J' : Type uJ'` have independent object and hom universes.
No terminal/initial object is assumed in the projection theorem. Canonical forms use
`W.Q`; arbitrary-localization forms, where supplied, are corollaries through the accepted
transport equivalences.

## Public declarations and canonical homes

### `TauCeti/AlgebraicTopology/ModelCategory/DerivedColimits.lean`

Namespace `HomotopicalAlgebra.Quillen`, with the file's existing independent universes:

* `isHomotopyColimitCocone_iff_weakEquivalence_app_of_isTerminal`
  ```lean
  theorem ... (hW : weakEquivalences (J ⥤ C) =
      (weakEquivalences C).functorCategory J)
      [(colimConstAdj (J := J) (C := C)).IsQuillen]
      {F : J ⥤ C} (c : Cocone F) {t : J} (ht : IsTerminal t) :
      IsHomotopyColimitCocone (weakEquivalences C) L LJ c ↔
        WeakEquivalence (c.ι.app t)
  ```
  The proof uses the standard cofibrant resolution, `isIso_ι_of_isTerminal`, and
  two-out-of-three; it does not require the terminal leg to be an isomorphism.

* `isCofibrant_whiskerLeft` packages the left-Quillen cofibrancy preservation step without
  unnecessary colimit hypotheses, and keeps the main restriction proof within the 50-line limit.
* `isHomotopyColimitCocone_whisker_of_isRightAdjoint`
  ```lean
  theorem ... (hW : ...) (hW' : ...)
      [(colimConstAdj ... J ...).IsQuillen]
      [(colimConstAdj ... J' ...).IsQuillen]
      (u : J' ⥤ J) [u.IsRightAdjoint]
      [IsLeftQuillen ((Functor.whiskeringLeft J' J C).obj u)]
      {F : J ⥤ C} (c : Cocone F)
      (h : IsHomotopyColimitCocone (weakEquivalences C) L LJ c) :
      IsHomotopyColimitCocone (weakEquivalences C) L LJ' (c.whisker u)
  ```
  `LJ` and `LJ'` localize the `J` and `J'` diagram categories. The standard
  projectively cofibrant replacement is restricted along `u`; its cofibrancy follows
  from the displayed left-Quillen hypothesis and preservation of the initial object.
  Finality comes from `u.IsRightAdjoint`; `Functor.Final.colimitIso` identifies the
  two ordinary-colimit comparisons.

### `TauCeti/AlgebraicTopology/ModelCategory/AccessibleDiagram.lean`

Namespace `HomotopicalAlgebra`, near `KanRestriction` and the derived-colimit API:

* The Quillen instance for `adj.whiskerLeft M : u* ⊣ v*` is proved locally inside the
  right-adjoint corollary; the right adjoint preserves levelwise fibrations and trivial fibrations.
* `isHomotopyColimitCocone_whisker_of_isRightAdjoint_accessibleProjectiveModelCategory`
  is the no-extra-cofibrancy accessible corollary of the generic theorem. Its
  projectively cofibrant replacement hypothesis is supplied, not dropped.
* No separate accessible terminal alias is exported: the generic terminal theorem applies
  directly to the accessible projective structure, avoiding both duplication and a long-file split.
* `isHomotopyColimitCocone_comp_isHomotopyLeftKanExtension_iff_accessibleProjectiveModelCategory`
  states, for `pr := Prod.fst J J'`, `η : F ⟶ pr^* G`, its homotopy-left-Kan proof,
  and `c : Cocone G`,
  ```lean
  IsHomotopyColimitCocone (weakEquivalences M) L LJ c ↔
    IsHomotopyColimitCocone (weakEquivalences M) L Lprod
      ((Cocone.precompose η).obj (c.whisker pr))
  ```
  It uses the accepted §6.2.4 arbitrary-localization pointwise criterion to obtain the
  canonical homotopy-Kan witness and the canonical composition theorem below, then
  transports both homotopy-colimit sides back to `L`, `LJ`, and `Lprod`.
  The actual comma shape is `CostructuredArrow (Prod.fst J J') j`, isomorphic to
  `J' × CostructuredArrow (𝟭 J) j`; no false assertion that it is merely `J'` is used.

### `TauCeti/CategoryTheory/Localization/HomotopyKanExtensions.lean`

Namespace `CategoryTheory.Localization`, in the diagram-restriction/Kan development:

* `homotopyConstRestrictionIso` identifies
  `homotopyConst W L LJ ⋙ (restrictionLocalizerMorphism W f).localizedFunctor LJ LJ'`
  with `homotopyConst W L LJ'`, using `Localization.liftNatIso` and the two factorization
  isomorphisms. It is public general infrastructure, not a private projection workaround.
* `homotopyLeftKanMap_homotopyColimitMap_comp` gives the compatibility between the
  localized composite-cocone legs and the homotopy-left-Kan Hom map.
* `isHomotopyColimitCocone_comp_isHomotopyLeftKanExtension_iff` proves the general
  equivalence for `(Cocone.precompose η).obj (c.whisker f)` from the actual homotopy
  left-Kan Hom bijections. This is the canonical derived-composition result; no model
  structure, accessibility, terminal object, or ordinary-colimit substitute is needed.

No `AccessibleDiagram*` sibling, consumer module, compatibility alias, new definition of
homotopy colimit, or proof of the §6.2.4 pointwise criterion is introduced.

## External consumers (scratch only)

`Consumers.lean` uses `AccessibleModelConsumer.typeModelCategory` and
`type_isAccessibleModel` on `Type 0`, with `Fin 2` and the nonidentity constant-at-`1`
functor. It exercises both terminal directions, right-adjoint restriction from the
nonidentity terminal selection `Discrete PUnit ⥤ Fin 2`, and projection/composite
compatibility. It checks the terminal-selection adjunction, the composite-cocone leg
formula, and public axiom reports. `LocalizationConsumers.lean` checks independent
universes and arbitrary localizations. No library Consumer/Checks file is added.

## Focused verification and review

Only changed modules and recomputed actual direct importers are built with `--wfail`;
changed sources and scratch consumers are replayed with `-DwarningAsError=true`.
The exact-base scoped lint, native LocalAxioms, focused module-system checks, public axiom
reports, spans, character lines, hashes, direct importers, and diff check are logged here.
`review.py` is run at the base for wiring and at every committed candidate. Each candidate
receives whole-file passes for correctness, reuse, scope, attribution, API, generality,
placement, naming, documentation, proofs, and a fresh declaration-specific Q1–Q5 pass.
