# Read-only open-PR reuse check — MC §6.2.5

Performed through the public GitHub Search API on 2026-12-30, without creating or modifying any
PR, issue, or comment.

- Query `repo:TauCetiProject/TauCeti is:pr is:open "isHomotopyColimitCocone"`: **1 result**,
  TauCeti#70397, `feat: homotopy colimit cocones and homotopy limit cones`. Its body identifies
  ModelCategories §3.1.1, the foundational predicate and comparison API used by the accepted base;
  it is not the §6.2.5 terminal/final/projection package.
  API: https://api.github.com/search/issues?q=repo%3ATauCetiProject%2FTauCeti+is%3Apr+is%3Aopen+%22isHomotopyColimitCocone%22&per_page=5
- Query `repo:TauCetiProject/TauCeti is:pr is:open "homotopyConstRestrictionIso"`: **0 results**.
  API: https://api.github.com/search/issues?q=repo%3ATauCetiProject%2FTauCeti+is%3Apr+is%3Aopen+%22homotopyConstRestrictionIso%22&per_page=5
- Query `repo:TauCetiProject/TauCeti is:pr is:open "isCofibrant_whiskerLeft"`: **0 results**.
  API: https://api.github.com/search/issues?q=repo%3ATauCetiProject%2FTauCeti+is%3Apr+is%3Aopen+%22isCofibrant_whiskerLeft%22&per_page=5
- Query `repo:TauCetiProject/TauCeti is:pr is:open "A.2.8.10"`: **0 results**.
  API: https://api.github.com/search/issues?q=repo%3ATauCetiProject%2FTauCeti+is%3Apr+is%3Aopen+%22A.2.8.10%22&per_page=5

Disposition: no open-PR duplication of the new terminal, restriction, localized-constant, or
projection declarations was found. The sole broad hit is the already used §3.1.1 prerequisite.
This supplements, and does not alter, the candidate's local TauCeti/Mathlib reuse searches.
