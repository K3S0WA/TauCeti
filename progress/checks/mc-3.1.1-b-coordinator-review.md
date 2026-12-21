# Coordinator review — ModelCategories §3.1.1, Direction B

Accepted locally on 2026-12-21 as a complete derived/orthogonality formalization and retained as a
local alternative. Final commit `38e1f854d7b650db792dcc956489ae4966b9f6fb` on branch
`al/homotopy-colimit`, base `c3f54c2e8b4c61f172fb7429e824067a355e3128`. The two new modules are
the 477-line `HomotopyColimit.lean` and 51-line meaningful consumer. Main SHA-256 is
`18d3bd122da287437811cf494fc3a75a56725258b47790b322318a5a0a2f28b3`; consumer SHA-256 is
`1aeef433f15007956f7ddf1d815dd62c1ff006f0f5f867f198e5a45e5f4d2434`.

`homotopyConst` is the actual `Localization.lift` of `const ⋙ LJ`, with `homotopyConstFac`.
The cocone/cone Hom maps use the exact images and require bijectivity for every object of the
localization. The file also proves unique-factorization forms and supplies actual `desc`/`lift`
maps. `homotopyConstUniqIso` is built by `liftNatIso`; exact transport squares plus essential-image
cancellation prove `isHomotopyColimit_iff_uniq` and `isHomotopyLimit_iff_uniq` for arbitrary
localization choices. No additional model-category, accessibility, global-(co)limit or smallness
premise beyond `SmallCategory J` appears.

Independent hash-pinned warning-fatal direct and copied main/consumer compilation passed at rc2.
Both selected named builds passed **1384 jobs**. All 18 principal axiom reports contain only
`propext`, `Classical.choice`, `Quot.sound`. The official native checker on fresh coordinator
artifacts checked both modules, **41 compiled declarations with zero violations**. Evidence:
`mc-3.1.1-b-coordinator-{replay,consumer,axioms,hashes}.log`.

No full verifier was run for B and no such receipt or external result is claimed. A was selected
for the shorter direct definition-and-transport API; B's additional unique-factorization API is
retained only as local alternative evidence and must not be stacked with A.
