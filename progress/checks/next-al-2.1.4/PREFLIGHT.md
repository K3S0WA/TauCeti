# AccessibleLimits §2.1.4 preflight — accessible inserter

Canonical `ModelCategoryTheory/AccessibleLimits/README.md:194–199`, at roadmap commit
`d6212b789d0151cde47b878ba843ca5c26e63bb1`, requires under the standing `(κ, λ)` hypotheses,
with only `F` preserving κ-presentable objects:

1. `Inserter F G` is κ-accessible;
2. for every `X : Inserter F G`, `IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ`;
3. `Inserter.proj F G` preserves κ-filtered colimits and `lam.ord.ToType`-chain colimits;
4. that projection is conservative;
5. it preserves and reflects κ-presentable objects.

The suggested conjunction covers only 1–2, so the run explicitly includes 3–5. No
`G`-presentability premise or accessibility assumption on the inserter is allowed. Since the
standing hypotheses have an infinite `lam < κ`, κ is uncountable; the README's warning that the
presentability description fails at `κ = ℵ₀` does not justify changing the statement.

Available dependencies are exact:

- public Mathlib §2.1.1 gives the reverse presentability direction when `X.obj` is presentable;
- selected local §2.1.3 gives `isCardinalFiltered_costructuredArrow` and
  `final_presentableProjection` for presentable-underlying inserters;
- Mathlib `Inserter/Limits.lean` gives the projection's colimit creation/preservation instances;
- `Inserter/Basic.lean` gives faithfulness and `ReflectsIsomorphisms`, hence conservativity.

The canonical direct route restricts a dense κ-presentable presentation of `E.obj` along the final
§2.1.3 projection, reflects a colimit presentation to the inserter, and packages the filtered
generator. Presentability then follows from the generator's retract characterization and public
§2.1.1. An independent packaging route identifies the top property on the inserter with the
`cardinalInd` of presentable-underlying inserters and transports §1.1.1, while still proving 3–5.

Current upstream is `a6aa384582d87000366d08332f0d2562829cbe9d`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Both branches start from programme integration
`6bb7ce107daec1e52629b6b1b10b513add60241b`, which contains the accepted finality and joint-equifier
results. Pinned Mathlib still marks finality/accessibility as a TODO after `exists_Δ_of_pentagon`;
no target theorem already exists upstream. Fresh exact searches under `api/` returned zero open
inserter PRs and no inserter Intention; only own #7256 matched AccessibleLimits. No external action
was taken.

Allocated with shared rc2 packages and no full-cache setup:

- Direction A: `pr/inserter-accessible`, `../verify-inserter-accessible`: direct final restricted
  dense presentation and filtered-generator/retract argument;
- Direction B: `al/inserter-accessible`, `../verify-inserter-accessible-alt`: identify the top
  property with `cardinalInd` of presentable-underlying inserters and transport §1.1.1, rather than
  reproducing A's direct colimit presentation.

Both must compile the changed module and an ordinary-import consumer covering accessibility, both
presentability directions, both inclusion-preservation results, conservativity, and
preservation/reflection of presentable objects, plus a non-vacuity case. No full verifier is
authorized in the run. Disk after allocation is 63 GiB free; the 15/10 GiB small-build start/floor
rules apply.

An accidental launch `smxz8ziu6` with eight members and 100 steps was stopped immediately before
useful direction registration; it is not a proof run. The correct run is `smxz912ch`, with two
`moonshotai/kimi-k3.1-pro` members at maximum reasoning effort, 400 model steps per member and a
720-minute deadline. No candidate, coordinator replay, accepted solution, full receipt, or external
result exists at launch.
