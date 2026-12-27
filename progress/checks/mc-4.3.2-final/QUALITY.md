# MC §4.3.2 integrated quality-pass addendum

The complete theorem-by-theorem matrices are `direct-QUALITY.md` and `generator-QUALITY.md`.
This addendum covers the integration changes; it does not replace those matrices.

checked Q1 — the moved generic functor results were searched against the pinned Mathlib and Tau Ceti
sources. No existing `Functor.obj_surjective_of_isEquivalence` or
`Functor.isIsofibration_and_isEquivalence_iff` was present. Their proof is retained once, in the
canonical isofibration module, rather than duplicated in the direct and generator modules.

checked Q2 — the generator's public Cat-specialized theorem keeps its original statement and calls
the generic functor result in one line. The direct duplicate and the reverse model-category import
are deleted. No compatibility alias or second proof remains. The library consumer module is absent
from integration.

checked Q3 — direct matrix C1 covers both premises of the moved object-surjectivity theorem and the
equivalence/isofibration characterization. The generator matrix supplies countermodels for the two
conditional class-equality premises and marks each unconstructed combined-package countermodel as
`declined`. The integrated consumer actually instantiates the large-category case at `Cat.{0,0}`;
it does not leave the six finite categories at undetermined universes.

checked Q4 — moving the generic results to the existing `Type*`/`Category*` section weakens no
premise and adds no section variable. Their only instances are `IsEquivalence`, `IsIsofibration`,
`Full` and `Faithful` as stated. The combined consumer scopes the canonical instance only around the
canonical conclusions, so the conditional interface uses its explicit model argument.

changed Q5 — integrated declaration spans are at most 49 for every library declaration and at most
32 for the combined consumer. The actual long-lines tool and `git diff --check` pass. The three
`pathObject` fields now have documentation; the consumer-only underscore finding is not in the
library integration.

| Declaration/change | Q1 | Q2 | Q3 | Q4 | Q5 |
|---|---|---|---|---|---|
| `Functor.obj_surjective_of_isEquivalence` | checked | checked | checked C1 | checked | checked (10) |
| `Functor.isIsofibration_and_isEquivalence_iff` | checked | checked | checked C1 | checked | checked (17) |
| `Generating.isIsofibration_and_isEquivalence_iff` | checked | one-line specialization | checked C1 | checked | checked (5) |
| `CanonicalModel.pathObject` fields | n/a | n/a | n/a | checked | documentation added |
| Deleted `CanonicalModel` duplicate | checked | one generic proof remains | n/a | n/a | deleted |
| Combined consumer | n/a | n/a | direct/generator matrices | checked | checked (32) |
