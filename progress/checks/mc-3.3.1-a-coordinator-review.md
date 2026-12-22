# ModelCategories §3.3.1 Direction A — coordinator acceptance

Candidate `aa83aa3175ca749dee0ebbcc39670c8cfead1e9f` on `pr/properness-over-under`, base
`24869322a9108e15c50b3b1279c6d286145f1907`, adds one 110-line `Proper.lean`, source SHA-256
`24945813c2bfbc23fa7a07c67c86ac1ca4c2d5936b756baefb3290453b5926e9`.

The two classes have the exact suggested fields. Both opposite directions use the correct
`sq.unop`/`sq.op` transports, and all four Over/Under instances apply the base class field to actual
forgetful `sq.map` squares with only the intended properness hypothesis.

Independent checks passed: warning-fatal copied replay, **2060-job** selected build, ordinary
public-import consumer, official native checking (**19 declarations, zero violations**), and nine
principal axiom reports containing only propext/Classical.choice/Quot.sound. Independent Q5 audit
found seven explicit declarations with maximum span **14 lines**; all 110 lines are within the file
and column limits and contain no forbidden construct.

This is a complete local alternative, not a full verification receipt. Its combined selected test
stopped at missing whole-library module-system artifacts after the native axiom pass; scoped lint
then passed with `complete=false`. Delivery review preferred B's documented reusable transport API;
A's four repeated instance constructions and roadmap-process docstring sentence were not selected
for delivery. Coordinator replay is under `.scratch/coordinator-review-smxxwjlcn-m1/`.
