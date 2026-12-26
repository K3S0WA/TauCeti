# Quality pass — integrated AL §3.2.1

Quality pass:
- Q1 Mathlib duplicates: **checked** — searches found no strict-pullback or pointed/copointed
  isofibration declarations. The categorical-pullback instance concerns a different carrier.
  Both proofs reuse `Functor.IsIsofibration`, `IsHomLift`, naturality and structure extensionality
  rather than adding parallel definitions.
- Q2 Tau Ceti duplicates, on main and in open PRs: **checked** — upstream main has neither new
  declaration. Live open-PR searches returned #67569, #70400 and lexical false positive #59138;
  #67569 explicitly leaves base change and pointed/copointed cases open, while #70400 supplies
  only the structures. A `StrictCategoricalPullback` open-PR search returned zero. The older local
  algebra layout was not used.
- Q3 Hypotheses: **checked** — base change needs only `[G.IsIsofibration]`. With
  `A = B = Codiscrete Bool`, `F = 𝟭 B`, `C = Discrete Unit`, and `G` choosing `false`, lifting the
  nonidentity `true ≅ false` would require a strict object with `true = false`, so it fails when
  the hypothesis is removed. Pointed/copointed instances add no logical hypotheses; `R/L`, `η/ε`
  and the original unit/counit structure determine the forgetful functors and are essentially used.
- Q4 Section variables: **checked** — full ordinary-import signatures preserve unrelated category
  universes. Base-change inference is tested generically, at identity and at `Cat`; pointed and
  copointed lifts are tested at identity structures and specialized to `Type 1`. No section `X` or
  unused derived hypothesis leaked into the declarations.
- Q5 Proofs of at most 50 lines: **checked** — the new base-change instance spans **34** lines and
  the pointed/copointed instances span at most **14**; file maxima are **34** and **17**. Actual
  long-line checks pass and every changed file remains below 1,250 lines.

The supplier build passed **2,180 jobs**, and the integrated gate passed **2,166 jobs**, both
source replays, all consumers, six standard-only axiom reports, native **207/0**, and exact-base
lint on **207 declarations**. No full verifier, external CI or public GitHub action is claimed.
