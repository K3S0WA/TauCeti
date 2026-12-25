# MC §6.1.1 readiness audit

- Source: cached canonical TauCetiRoadmap at `2301c1f8cd05c1bf9fef1d89bfe6b9055fe5f007`;
  `ModelCategoryTheory/ModelCategories/README.md:689–692` states the small-product model category
  with componentwise classes and accessibility, needing MC §4.1.1 and WFS §3.2.3.
- `Suggested.lean` has no declaration for §6.1.1, so the statement must expose a named construction
  and exact componentwise classes rather than copying a nonexistent roadmap signature.
- MC §4.1.1 is integrated at `b589c2a55aff613ab7e0b10454f78a88fe3bea4e`; the local WFS product
  implementation is `TauCeti/CategoryTheory/MorphismProperty/Accessible/Pi.lean`.
- Newest fetched upstream `5d07c806703200990c3b7c9d464524d2cb4528f6`: no matching target file or
  declaration under ModelCategory/MorphismProperty.
- `api/open-pr-product-model-categories.json`: 0, `incomplete_results=false`.
- `api/open-pr-accessible-model-product.json`: 0, `incomplete_results=false`.
- `api/open-pr-modelcategory-pi.json`: #66093 and #66336, `incomplete_results=false`. #66093 covers
  induced WFS on products, a prerequisite rather than the model-category/accessibility package;
  do not duplicate or stack on it. #66336 is Auslander's lemma and unrelated.
- `api/intentions-modelcategories-6-1-1.json`: only #7256, `incomplete_results=false`; its body
  explicitly includes Part ModelCategories §6.1.1. This is our claim, not a collision.
- ReedyCategories #8241 is a different part and remains excluded. TauCetiRoadmap #285 is permanently
  excluded. No public write was made by this audit.
