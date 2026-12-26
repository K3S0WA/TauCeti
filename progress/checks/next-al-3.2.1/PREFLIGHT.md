# AL §3.2.1 preflight — prepared 2026-12-26, not yet launched

## Exact target and remaining scope

Roadmap `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md` §3.2.1 asks for
isomorphisms, composites and base changes of isofibrations; replete full-subcategory inclusions;
inserter and categorical-pullback projections; and the forgetful functors of §5.1. The canonical
`Functor.IsIsofibration` definition and identity/composite/product/opposite API are already on main.

TauCeti#67569 supplies the remaining standard examples at exact head
`d60f5d6d61ea242166d50995db45abc20e147e7d`: `of_isIso`, strict-image/replete-subcategory criteria,
`Inserter.isIsofibration_proj`, both `CategoricalPullback` projections, and the four
endofunctor/monad/comonad forgetful instances. Its public description explicitly leaves only:

1. base change of isofibrations, using strict pullbacks of categories;
2. the pointed-endofunctor algebra and copointed-endofunctor coalgebra forgetful instances.

Do not reprove or modify #67569. It is approved at `d60f5d6` and its queue comment says that exact
head is in staging batch 1872. Build on it locally until it lands; no stacked submission branch.

TauCeti#67588 supplies `TauCeti.StrictCategoricalPullback` with `Hom`, `category`, `π₁`, `π₂`,
`π₁_comp_eq_π₂_comp`, `lift`, both projection equations and `functor_ext`. The file is present on
fetched upstream main `97a439ed295d98f5ea38737ce535ea895a6b6d7c` and at `d60f5d6`.

## Current algebra supplier — important live-state correction

The public current head of TauCeti#70400 is
`5a134a36e7e9dad7a5426d9fd3fe655e30f3be5b`, with exact merge base `c7483bbfab1e53…`.
Its four files are `Endofunctor/Pointed.lean`, `Inserter/Algebra.lean`,
`Inserter/Equifier.lean`, and `ObjectProperty/Equifier.lean`.

The local branch `pr/sub-algebra-equifiers` is still the older `a173959fef…` layout and differs
from the public head. Do not build new code against that stale layout. For local AL §3.2.1 work,
use the current public #70400 head, not the older `integrated/projective-diagram-model` algebra
layout. This is local use of an unmerged dependency, not permission to open a stacked PR.

The current pointed file defines structures with fields `obj`, `str`, `unit`/`counit`; morphism
fields `f`, `comm`; category instances; and exposed forgetful functors with generated object/map
simp equations. Identity algebra/coalgebra objects provide non-vacuity witnesses.

## Open-PR and duplicate checks

A live GitHub open-PR search for `isofibration` returned #67569, #70400 and lexical false positive
#59138 (inner fibrations), with `incomplete_results=false`. No third isofibration implementation
was found. A live search for `"StrictCategoricalPullback"` in open PRs returned zero. The roadmap
source was read directly from the roadmap repository's `origin/main`.

For the new work, recheck exact declaration names against the chosen combined head and current
open PRs immediately before launch and before acceptance. In particular, the pointed isofibration
instances belong next to the current #70400 definitions, while the base-change construction belongs
in a canonical strict-pullback/isofibration module, not in a roadmap-named wrapper.

## Planned parallel directions after the four review repairs finish

- **Base change:** prove the strict-pullback projection/base-change instance directly from the
  strict object equality and `P.exists_iso_lift`, keeping the original `F` arbitrary. Expose only
  the useful canonical result and equations; avoid compatibility wrappers and duplicated transport
  constructions.
- **Pointed/copointed forgetful functors:** transport the structure map along a base isomorphism,
  prove the unit/counit law using naturality and the original law, and construct the lifted
  isomorphism using the existing `Hom.ext` API. Reuse the #67569 proof pattern without duplicating
  its four instances. Check both identity structures in an ordinary-import consumer.

Both directions start from one coordinator-prepared combined head containing the current #70400
and #67569 sources, with disjoint assigned files. Exact-head warning-fatal builds/replays,
exact-base lint, native LocalAxioms, standard-only principal axioms, ordinary consumers and Q1–Q5
are required before acceptance. At most 50 lines per declaration, 100 characters per source line,
and 1,250 lines per new file.

## Constraints and non-claims

Wait for acceptance of all four fifth-note review repairs before launching this target. Then take
AL §3.2.2, using §3.2.1 and the existing strict-pullback API rather than reproving either supplier.

No code for AL §3.2.1 has been written by this preflight. No full verifier, external CI, push, PR,
issue or comment is claimed. MC §4.2.3 remains stopped; Reedy, collars, gluing and other excluded
rows remain off limits. Every new swarm must explicitly use two `moonshotai/kimi-k3.1-pro`
members, 400 steps and 720 minutes at maximum reasoning. Disk must be at least 15 GiB before each
build/replay and never below 10 GiB.
