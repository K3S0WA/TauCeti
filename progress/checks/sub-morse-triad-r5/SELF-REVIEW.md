# Iterative whole-branch self-review

## Protocol and candidates

The review used the official rubrics in `task.md`, points 28–31, and `review.py` from the current
`claude-notes` tooling. Every pass covered all eight whole changed files, not just the r5 hunks.
The files had also been read in full before editing. `whole_branch_audit.py` then reread every
whole file once per criterion in the required order and wrote `whole-branch-audit.log`.

* Implementation iteration: the first Cerf relocation failed because its family proof relied on
  the same-module body of `cutoffSplice`. It was repaired with `cutoffSplice_apply` and
  `ContMDiff.cutoffSplice`. Initial bare-`simp` consumers also showed that the splice zero/one
  equations needed `@[simp]`; those attributes were added without changing their statements or
  proofs. Consumer import/open mistakes were corrected and replayed.
* **Round 1, committed candidate `8f0f218e3604c8f32dc36151db0a0f53489c1d12`.**
  `review-candidate-1.log` already has the intended eight-file scope; the support file was also
  independently confirmed identical to the base. The criterion passes found one new Cerf comment
  to add and documentation counts to correct. The comment was committed separately as
  `e72fecff80c84c899f8d31ca58e86341e5c999a6`; no declaration changed in that second commit.
* **Round 2, final candidate `e72fecff80c84c899f8d31ca58e86341e5c999a6`.**
  `review-candidate-2.log` has the intended eight-file scope. All eleven whole-file criterion
  passes completed without an unresolved defect. The remaining tool leads are dispositioned in
  `REVIEW-DISPOSITIONS.md`. Focused verification was rerun at this exact head.

* **Evidence-only review response.** Independent audit `jmy9p8rw6` found a 101-character line in
  `Counterexamples.lean`, which the earlier final line check had omitted. The line was wrapped and
  replayed, and the actual checker was rerun over all 8 changed sources and all 11 external Lean
  files. The corrected result is zero long lines. A subsequent declaration-inventory review found that
  `mapsTo_criticalPoints_Ioo`, whose proof changed without changing its statement, was omitted.
  Its Q1–Q5, reuse searches, signature, span, and axiom evidence were added, correcting the inventory
  to 39 source + 1 generated and 24 public declarations. These were evidence-only changes with no
  new commit; the exact HEAD remains `e72fecff80c84c899f8d31ca58e86341e5c999a6`.

## Criterion passes

| Criterion (required order) | What was inspected and what changed | What remains, and why |
|---|---|---|
| 1. Correctness | Every changed statement and degenerate case, especially both fibre criteria, the positive weight sum, positive `s`, extension support, and sigma-compactness. The semiring and endpoint counterexamples were compiled. No correctness defect was found. | Sigma-compact necessity and other unproved minimality alternatives are explicitly `declined`, not supported by false counterexamples. |
| 2. Reuse | Full current Mathlib and Tau Ceti name/statement searches, exact-base searches, open-PR searches, private declarations, and additive/multiplicative parallels. The duplicate triad interpolation and support wrapper were deleted. | The canonical splice, line-map, support, metrizability, and strong-approximation APIs are reused. No located replacement remains unused. |
| 3. Scope | Exact-base file list and excluded targets. The support deletion returns that file to base, leaving eight changed modules. | Only TauCeti changes are committed. No boundary-sum, well-order, AL, GT-bundle, GT3.2.14, §3.3, roadmap#285, collar-neighbourhood, or new gluing work appears. No publication occurred. |
| 4. Attribution | Existing source/reference sections and the origin of every moved declaration. | Hirsch, Milnor, and Cerf citations stay with their original material. The light file is a relocation of existing Tau Ceti code, not an uncredited new formalization. |
| 5. Public interface | Canonical post-repair API only: light splice import/re-export, generated additive name and type, zero/one `simp`, interior Morse `simp`, no hidden-body dependence or compatibility layer. | Public entry points are intentional and externally consumed. No `@[expose]`, alias, forwarding module, duplicate theorem, or second hand-written additive proof remains. |
| 6. Generality | Exact class and instance signatures, both weight orders, sigma-compact perturbation, `[One N]`, and generated `[Zero N]`. | Noncommutative, subtraction-free ordered semirings; sigma-compact interior approximation; compactness only for `Excellent`. Unproved alternatives are listed under D1–D4 in `QUALITY.md`. |
| 7. Placement | Dependency weight and canonical homes. The generic splice moved to `Geometry/Manifold/ContMDiff/`; birth/death material stayed in Cerf. | The light file publicly imports only `ContMDiff/LineMap`; Cerf publicly re-exports it, and the triad imports it privately. No obsolete module path or redundant direct line-map import remains. |
| 8. Naming | Every added/renamed declaration and its left-hand side, namespace, and hypothesis suffixes. | `mul_add_mul_eq_zero_iff_of_pos`, the `cutoffSplice_*` private facts, and `_root_.ContMDiff.extend_one...` follow their statements. Old `triadInterpolation` and `one_sub...` names are absent. |
| 9. Documentation | Every changed module docstring and changed public declaration, including sigma-compact wording and both extension forms. | The new light file explains its purpose. Cerf points to the canonical splice module. No roadmap/process labels were introduced. The review script's two docstring leads are heuristic dispositions, not missing public-definition documentation. |
| 10. Proofs | Every changed proof for duplication, hidden definitional equality, robust API use, line length, and span. | The Cerf function rewrite uses the public equation and has an explanatory comment. Other `show`/`rfl` leads use named equations, arithmetic proofs, or local `let` reduction. Maximum changed-declaration span is 47 lines. |
| 11. Quality pass | Declaration-specific Q1–Q5 for all 39 changed source declarations and the generated additive declaration, including private helpers and instance arguments. | `QUALITY.md` lists every declaration and every declined alternative, `signatures.log` covers public binders, and `q5-spans-final.log` recomputes every span at the final head. |

## Final disposition

The complete second pass found no unresolved defect. The final tree is clean, the exact head is
`e72fecff80c84c899f8d31ca58e86341e5c999a6`, and `REPORT.md` records the final commands, counts,
logs, hashes, and direct-importer scope. No external CI or review result is claimed.
