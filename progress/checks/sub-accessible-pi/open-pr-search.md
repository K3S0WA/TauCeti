Live unauthenticated GitHub issue-search API checks, 2026-12-25T03:06:14Z.

- `isCardinalAccessibleCategory_pi` returned zero with `incomplete_results=false`
  (`open-pr-accessible.json`).
- `isCardinalPresentable_pi_iff` returned zero with `incomplete_results=false`
  (`open-pr-presentable.json`).
- `components_presentable_but_product_not` returned zero with `incomplete_results=false`
  (`open-pr-counterexample.json`).

`OrdinalChains.lean` was excluded: its theorem merely conjoins existing accessibility and
accessible-functor results, and its only other declaration is an anonymous specialization. The
anonymous type example and its now-unused AlephOne import were also removed from Pi.lean.
