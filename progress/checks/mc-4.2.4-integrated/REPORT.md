# Direction B: left proper Smith form

## Result

Worktree `verify-accessibility-completeness-r3`, branch `al/left-proper-smith`, HEAD
`561b9205f45`, based on `6f3faf4e7cc0f0d96a978051a9b35c78368e118a`. The tree is clean.
Direction A's commits `666b8c8c850` and `0c1a850ff41` were cherry-picked as
`c219bc24d24` and `17e68f68e8d`; Direction B's commits are `7c7ed57f44f` and
`561b9205f45`.

The principal theorem is
`HomotopicalAlgebra.exists_leftProperModelCategory_of_hasSmallFilteredGenerator` in
`TauCeti/AlgebraicTopology/ModelCategory/LeftProperSmith.lean`.
For locally presentable `C`, small `I`, `W` containing isomorphisms and having
two-out-of-three, `W.IsStableUnderFilteredColimits`, small filtered generation
`W.objectPropertyArrow.HasSmallFilteredGenerator`, `I.rlp ≤ W`, and
`I ≤ verticalPushoutStabilizer W`, it returns a model category with exactly:

* weak equivalences `W`;
* cofibrations `I.rlp.llp`;
* fibrations `(I.rlp.llp ⊓ W).rlp`;
* a small `J` with `J.rlp.llp = I.rlp.llp ⊓ W`;
* `IsLeftProper C` for that model structure.

`mem_verticalPushoutStabilizer_iff` unfolds the last premise to exactly the required
vertical composite of two pushout squares: the top map is the generator, the lower-left
vertical map is in `W`, and the conclusion is that the lower-right vertical map is in `W`.
Small filtered generation is Direction A's precise essentially-small-full-subcategory /
`ObjectProperty.ind` representation, not a bare accessibility substitute.

## Proof structure

`TauCeti/CategoryTheory/MorphismProperty/CobaseChangeStabilizer.lean` defines the
one-square stabilizer and the strong stabilizer (every bottom pushout of a map is a
one-square stabilizer). It proves containment of the latter in the former, iso transport,
pushout closure, transfinite-composition closure, retract closure, and coproduct closure.
The transfinite proof uses the existing cobase-change-of-transfinite-composition API and
applies filtered-colimit stability to the natural transformation of stage diagrams.
Retracts use the existing retract-of-pushout-square lemma twice.

The small-object characterization then gives `I.rlp.llp ≤ verticalPushoutStabilizer W`.
For stability of `I.rlp.llp ⊓ W` under pushouts, the proof factors the top horizontal map
as a cofibration followed by an `I`-injective map, uses `IsPushout.of_left'`, and applies
left-proper stabilization and two-out-of-three. Transfinite stability follows from the
intersection of the corresponding closures. The assembly uses
`exists_isSmall_isDenseBetween`, `smithModelCategory`, and its exact class-identification
lemmas; left properness follows from the one-square stabilizer inclusion.

Direction A's `isStableUnderRetracts_of_isStableUnderFilteredColimits` and
`solutionSetConditionAt_of_isStableUnderFilteredColimits` discharge the remaining Smith
premises. The file also contains the independent solution-set and accessibility variants,
plus an all-maps-on-`Type u` example. `LeftProperSmithConsumer.lean` is an ordinary-import
consumer of the exact small-filtered-generation theorem.

## Checks run

* Named `lake --wfail build` of all seven changed modules: **3016 jobs, pass**.
* Exact-source `lake env lean -DwarningAsError=true` replays of all three Direction B
  modules: **pass**.
* Ordinary-import consumer builds; all six principal `#print axioms` reports contain only
  `propext`, `Classical.choice`, and `Quot.sound`.
* Native LocalAxioms on the three Direction B modules: **23 declarations, 0 violations**.
* `lake lint -- --base 6f3faf4e7cc0f0d96a978051a9b35c78368e118a`: **pass**, seven changed
  modules, 58 declarations, 13 environment linters, no findings. An initial invocation was
  blocked only by the unbuilt Direction A consumer olean; building all seven modules fixed
  that and the rerun passed.
* `git diff --check`, forbidden-construct scan, actual line lengths `≤ 100`, new files
  `< 1250` lines, exact-base ancestry, and clean status: **pass**.
* Disk stayed at 16 GiB available in the recorded checks.

No full verifier receipt or external CI was run. No MC §4.2.3 source, `pr/sub-*` ref, remote
ref, PR, issue, or comment was changed. There is no remaining mathematical gap in the
stated small-filtered-generation theorem.
