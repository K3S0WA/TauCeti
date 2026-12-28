# Review rules (generated copy, do not edit)

The short form of all rules in NOTES.md and of what Tau Ceti's reviewers asked for. Numbers such as #70400 are pull requests of TauCetiProject/TauCeti.

## A. Writing Lean that passes review

From the reviews of 27 of our pull requests between 18 and 27 December 2026. Almost no finding concerned correctness; nearly every pull request was sent back at its first review for something below.

### Before writing
1. Search Mathlib and Tau Ceti by name AND by statement, also in the namespace `TauCeti`, in open pull requests, and for the same construction in private lemmas (#69363, #71531, #68839). Also for the last step that puts the pieces together: Mathlib often has a constructor such as `IsCardinalFilteredGenerator.of_isDense_ι` (#71118), and for each small step inside a proof a lemma such as `IsInvertedBy.of_comp` (#72488). After a repair look again: once new instances are there, a constructor such as `IsLeftDerivabilityStructure.mk'` may replace the old proof (#68591, 28 December).
2. No own copy or renaming of something that exists: no definition that only renames, no own type for a category Mathlib has, no public lemma that only restates one Mathlib lemma, a constructor or a field.
3. Prove the general statement and derive the case. Ask of each statement: does it hold for any class `T` instead of the pair `(L, R)`, for one diagram instead of a whole shape, for one shape instead of all κ-filtered ones, for any structure with the functor instead of the special one (#70403, #71118, #68839, #68840)? Lemmas on functors in `Cat` are for `Cat.{v, u}`; a construction for any functor belongs in `CategoryTheory.Functor`, not in the namespace of the model structure that uses it (#73735).
4. Weakest hypotheses, for definitions and helper files too. No hypothesis that follows from another, none about an auxiliary function of the proof, none that is unused, and none caused only by a detour of the proof (#70401: a statement on right homotopies went through left homotopies, which cost a cofibrancy hypothesis). Check where each class on the base category is used, one instance at a time: an accessible base category was assumed for a functor that is a left adjoint (#71531, 28 December); a hypothesis needed for one triangle of a lift was carried through the other (#73735). `LocallySmall` for "a small colimit of presentables is presentable" is avoidable: use `uliftCoyoneda` and `isCardinalAccessible_of_isLimit` (#71247, 28 December).
5. After proving a statement with universe parameters, instantiate it at a large category (sets, simplicial sets) in the usual universes. If that is impossible the statement is wrong, even if proved (MC §5.1.3).
6. A weak-* or other joint limit is not a family of separate ones; check that the Lean notion is the intended one, not something close to it (#68839, blocked).

### Interface of a definition
7. Named definitions instead of existence statements that hide the data; the existence statement follows from the definition. The main theorem says which object it constructs. A functor, a cocone and a proof that it is a colimit are also bundled as one `ColimitPresentation` (#71247, 28 December).
8. No `@[expose]` to make an equation provable: write `:= (rfl)`, with parentheses. `simps` fails on a definition that is not exposed: write the lemmas by hand (#70404, #68838, #68840). Exception: if the statement on maps does not type-check without the values on objects, expose the functor and say why in the file; do not make the lemma private (#73735). Such a functor or cocone is a `def`, not an `abbrev` (#71247).
9. Every public definition has the lemmas its users need: components or fields, behaviour on objects and on maps, identity and composition for a family of maps indexed by inclusions (#71247), computation rules as `simp`, an extensionality lemma. A definition by a proposition has an `_iff` lemma. Test a new `simp` lemma with a bare `simp`.
10. `@[ext]` on a structure `Hom` does not apply to `A ⟶ B`: add `hom_ext`. An equivalence has simp lemmas for functor, inverse, unit and counit, and the two cancellation lemmas (#70400, #70402).
11. A property defined through a general construction gets a lemma that says so. A new predicate comes with a theorem that uses it.
12. Dual and parallel cases come together: left and right, `Over` and `Under`, limits and colimits, cofibrant and fibrant, one pair and a family.
13. A theorem whose hypotheses and conclusion are classes is an `instance`; not if a universe or index occurs only in the hypotheses, nor if instance search finds it already. A structure on a category that carries several is a `scoped` instance.
14. State a criterion with the maps of the object itself, not with its image under a transport equivalence (#70398).

### Proofs
15. Nothing proved twice: a step used in two proofs, or two proofs that differ in one map, become one lemma with a parameter. After generalizing, delete the special case and update its users.
16. No silent definitional unfolding (`change`, `show`, `rfl` across a wrapper): use a lemma, or add a comment. Before the first push look at every `rfl`, `.trans rfl`, `exact` and `.symm` that closes a goal stated with other terms; approval by an earlier panel does not settle it (#69363, 28 December, after six rounds). No existential or `Exists.choose` in a statement about a value: take the witness as an argument.
17. At most 50 lines per proof, 100 characters per line, comments included (count characters, not bytes: use Python, not awk).
18. Compose existing natural transformations by whiskering instead of proving naturality by hand; look at `ObjectProperty`, `MorphismProperty`, `LocalizerMorphism`, `CorepresentableBy`, `TwoSquare`, `NatIso.isIso_map_iff` first. Pass a morphism of a comma category as one argument, not as its underlying map with a hypothesis that the triangle commutes; callers then do not take it apart and rebuild it, private lemmas included (#71118).

### Names, places, texts
19. A name follows the left-hand side of its statement and contains its essential hypotheses (`_of_cofibration`); predicate first (`isAccessible_proj`). `prop_…` for an `ObjectProperty`, not `mem_…`. `llp_rlp` means `T.rlp.llp`. `notMem`, not `not_mem`. No `inst…` name on a hand-written instance.
20. A lemma is in the namespace of its first explicit argument, so that dot notation works. If that argument disappears, the lemma moves (#70404). Check this for every public declaration before the first push: also a statement about a functor `F` in a model category file belongs in `CategoryTheory.Functor`, and one whose first argument is a hypothesis `h : P x` in the namespace of `P` (again #72488, 27 December).
21. A general lemma goes in the file and folder of the notion in its statement, not next to its first use, also when it could be private. Only what one proof needs is private: encodings, scaffolding of counterexamples, one-directional steps.
22. No unused or redundant imports, also none that another import already makes public (#72488). After moving a file or changing its namespace, build it again: in `CategoryTheory.MorphismProperty`, `Arrow.mk` means another `Arrow` (#71089).
23. A docstring starts with the claim, states all hypotheses ("nonempty", completeness, the partition of the boundary), promises nothing the statement does not say, and does not tell the proof. No roadmap labels or status words. The source, and a Mathlib file the proof is modelled on, are named in the file. When instances modelled on another Mathlib file are added later, name that file too (#68591).
24. No `example`, no files with only checks or consumers, no numeric projections `x.1` on a structure such as `Functor.Elements` (a linter refuses them).

### The quality pass (block Q1–Q5 in the pull request)
25. Q3 covers every declaration, private lemmas and instances included, and every hypothesis and instance argument (`Nonempty`, `T2Space`, "is a limit"). Give a counterexample or write `declined`. Go through the signatures one by one: "other hypotheses are kept" without a counterexample for each is sent back (#71118, a second time on 27 December). It begins with the status word `checked` or `declined`, and covers hypotheses given as instances, such as "is a derived functor" (#72488). "Needed to state it" is allowed only after looking at what the definition really uses: a linear order was called needed where `≤` suffices. Try partial orders and preorders for each declaration; if the stronger class stays for convenience, write `declined` and say so (#69363).
26. Check each counterexample by putting in the numbers: it satisfies all OTHER hypotheses and the conclusion fails. Wrong ones were caught on 26 and 27 December (#71247, #70404).
27. Q2 says what was searched. After each change redo all five lines; never "unchanged" for changed declarations. Count the lines for Q5 again (#71118).

