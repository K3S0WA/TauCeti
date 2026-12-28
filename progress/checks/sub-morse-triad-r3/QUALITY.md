# Quality pass — TauCeti#70404 third-review repair

Final head: `4c2bfdc499deae0c61c9ad81510f889a1be561bc`.
Base: `889d196cf3a0de6adc10f4af973ade7627be7052`.
Scope: seven existing files, **+613/−6**. The declaration-by-declaration audit is preserved in
[MEMBER-REPORT.md](MEMBER-REPORT.md); this file records the final coordinator amendments and checks.

Quality pass:
- **Q1 Mathlib duplicates: checked** — the member searched the pinned Mathlib by exact names and by
  statement fragments for interior restriction, boundary eventual equality, constant subtraction of
  critical points, the ordered interpolation identities and support subtraction. No existing or more
  general declaration was found. The coordinator added no declaration beyond that audited set.
- **Q2 Tau Ceti duplicates, on main and in open PRs: checked** — exact upstream base and local
  remote/open-PR refs were searched. Only the predecessor declarations replaced by this repair
  matched. Public #70406 head `91729a749cc2…` has no use of the renamed Morse identifiers. The
  `programme` tree still has the previous r2 API and will adopt the private/renamed r3 API on
  integration. See `duplicate-search.log` in the member's scratch evidence.
- **Q3 Hypotheses: declined** — every changed declaration is covered individually in
  [MEMBER-REPORT.md](MEMBER-REPORT.md), with checked counterexamples or specific `declined` reasons.
  The coordinator changed no hypothesis in a conclusion. `[IsManifold I ∞ M]` is now explicitly
  omitted from `exists_extended_of_approximation`, since the new manifold-free API made it unused;
  `[CompactSpace M]` remains omitted. The eight ordered-ring bounds were independently re-evaluated
  with exact rational arithmetic in `coordinator/q3-ring-counterexamples.log`: every counterexample
  satisfies all other bounds and falsifies the conclusion. `CommRing`, preorder-only weakening and
  broader topological/existential generalizations retain the member's specific `declined` reasons.
- **Q4 Section variables: checked** — exact signatures and section blocks were inspected. The new
  manifold-free results introduce no `IsManifold` capture. The ordinary consumer separately uses
  `omit [FiniteDimensional ℝ E]` for the triad replacement theorem, which does not need that
  instance. Exact-base scoped lint reports no unused-section-variable finding.
- **Q5 Proofs of at most 50 lines: checked** — every changed declaration has span at most **48**;
  `exists_extended_of_approximation` is 48. All seven sources and all consumers have no line over
  100 Unicode characters. The generic Boundary/Interior span-80 report is an inherited parser
  artifact: the untouched base produces a span-75 report, while the declaration-specific audit gives
  spans 16, 13 and 23 for the three changed declarations there. See `inherited-span-note.log`.

Final checks:
- Exact-head warning-fatal build: **13,012 jobs**.
- Seven warning-fatal source replays: **pass**.
- Ordinary-import public consumer: **pass**, **15 standard-only axiom reports**.
- Negative consumer: **23 private/deleted names inaccessible**.
- Native LocalAxioms: **337/0 violations**.
- Focused module-system: **7/7 modules opt in**.
- Exact-base scoped lint: **329 declarations, zero new findings**, **+613/−6**.

The coordinator's proof-only repairs did not alter the audited statements. The initial member report
records the earlier source head and its then-blocked validation; the results above supersede that
validation section, not its declaration-specific Q1–Q5 analysis. No full verifier, external CI,
push, PR, issue or comment was performed.
