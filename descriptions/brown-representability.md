WAITING FOR: claude/brown-half-exact, claude/reduced-telescope, claude/brown-connected-cw and claude/cw-triad (which waits for claude/cw-mapping-cylinder), all on main. The branch has one more commit, which adapts claude/cw-triad to the new names in claude/cw-mapping-cylinder; drop it once claude/cw-triad has the change. Delete this line before opening.
Title: feat: Brown representability on connected pointed CW complexes

Roadmap: GeneralizedCohomology

This PR proves Brown's representability theorem: a contravariant set-valued functor on the pointed homotopy category of connected pointed CW complexes is representable exactly when it takes wedge sums to products and homotopy pushouts to weak pullbacks. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "3.1 Brown on arbitrary CW (G3.1)", the first item of its API; claim TauCetiRoadmap#10420.

- `ConnectedPointedCWHomotopyCat.exists_universal`: there are a connected pointed CW complex `K`, in the same universe, and a class `u ∈ F(K)` such that `f ↦ F(f)(u)` is a bijection `[X, K]_* → F(X)` for every `X`. `isRepresentable` states this with Mathlib's `Functor.IsRepresentable`, and `isRepresentable_iff` adds the converse.
- `existsUnique_iso_of_universal`: two universal classes correspond under a unique isomorphism of the pointed homotopy category.
- `isHalfExact_iff_forall_subcomplex`: the condition on homotopy pushouts is equivalent to the Mayer–Vietoris property for a CW complex which is the union of two subcomplexes, with the complex, the subcomplexes and their intersection path-connected.
- `nonempty_unique_obj_of_subsingleton`: the value at a point is a singleton. The roadmap lists this as a condition and asks to derive it from the empty wedge.

The proof applies the theorem on half-exact functors, `Functor.IsHalfExact.exists_isRepresentedBy`, to the spheres of positive dimension.

Quality pass:
- Q1 Mathlib duplicates: checked — no Brown representability in Mathlib. Searched `Brown` and `IsRepresentable`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — `CategoryTheory/Triangulated/Compact/BrownRepresentability.lean` on main is the theorem for pretriangulated categories with coproducts, compactly generated, and cohomological functors with values in abelian groups. It does not apply to pointed spaces, whose homotopy category is not triangulated. Searched `Brown` on main, and "Brown representability", "half-exact" and "weak pushout" in the open PRs.
- Q3 Hypotheses: checked — by `isRepresentable_iff` both conditions on the functor are necessary. That `A ∪ B = X` in `isWeakPushout_of_sup_eq_top` is also needed: for `X` a disk, `A` its boundary circle and `B` a vertex on it, the identity of the circle does not extend to `X`.
- Q4 Section variables: checked — no unused ones.
- Q5 Proofs of at most 50 lines: checked — the longest has 25 lines.


The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
