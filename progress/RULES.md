# Stage 2 programme rules

## 1. When you are stuck

This replaces the rule about three attempts.

- **When you are stuck**, first find out whether the mathematics or the Lean formulation is the
  problem. Write the proof in ordinary mathematical steps, and then each step as a Lean lemma with
  `sorry`, until that outline compiles. Prove the lemmas one by one.
  - If a step is a standard fact that Mathlib lacks, make it a target of its own, in its own file.
  - If the mathematics is clear but Lean resists (`eqToHom`, `erw`, `HEq`, goals that are not type-correct,
    long case distinctions), do not go on repairing tactics. Change the definitions so that the objects
    agree by construction, and search Mathlib for a general lemma that replaces the computation.
- If two different formulations have failed, write an entry in `progress/HELP.md`: the proof in words,
  the compiling Lean outline with `sorry` at the missing step, and why each formulation failed. Mark
  the target blocked, push, and take the next one. A person reads this file and adds outlines. Return to
  a blocked target when it has received one, or when new results arrive.

## 2. Mistakes

Keep a file `progress/MISTAKES.md` with every mistake found in your work or a member's, by anyone: you, a
checker, the build, a reviewer. One short entry each: what was wrong, how it was found, its kind
(statement, definition, hypothesis, duplicate, unusable definition, false proof idea, Lean formulation,
process), and the rule that avoids it. At the top, keep a list of at most 20 rules, the most frequent
first. Read that list before each target, and copy it into the task of every Ultramath run. Begin with
the mistakes of Stage 1 and of the first theorem, and with Section 3.

## 3. What the first review asked for

Your recognition theorem, MC §4.1.4, was reviewed. The mathematics was approved. These changes were
requested, and they apply to all further work:

- *Existence theorems that hide data.* Do not state a construction only as `∃ M : ModelCategory C, ...`.
  Give a named definition (`@[instance_reducible] def`), lemmas that identify its weak equivalences,
  cofibrations, fibrations, trivial cofibrations and trivial fibrations, and then the existence
  statement of the roadmap as a short corollary.
- *Names.* `T.rlp.llp` is called `llp_rlp` in names, not `llp`.
- *Documentation.* A docstring states all hypotheses that the result needs. Do not mention a converse or
  a generalization that is not proved in the file, unless you say that it is not formalized.
- *Counterexamples.* For check Q3, give for every hypothesis a counterexample without it. "It follows
  from the conclusion" is not enough. Without a counterexample, begin the line with `declined` and say why.
- *Unfolding.* Every `change` that unfolds a definition needs a comment, or better a lemma.

The branch `model-category-recognition` is corrected separately. Do not edit it. It already has weaker
hypotheses than your version. Merge it into `programme` now, and again at every milestone if it changed.

## 4. Number of members

Two members are enough. The usage limit is what stops this programme, not the number of members.

