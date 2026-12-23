Canonical source: TauCetiRoadmap origin/main 6a08b506946b64b1a6cbdf32bbddf62fb0b1e0f4, ModelCategories README lines 340–357.

### 3.2 Squares and sequences

**3.2.1.** Prove: for any model category `C`, the categories of arrows, of spans and of commutative squares
in `C` carry the projective model structure, with levelwise weak equivalences and fibrations; a map of
arrows `f ⟶ g` is a cofibration exactly when its source component and the map from the pushout to the
target of `g` are cofibrations; a span is cofibrant exactly when its three objects are cofibrant and its
two legs are cofibrations. (Cisinski, Props 2.3.11, 2.3.12, Rem. 2.3.24.)

*Needs:* Mathlib `ModelCategory.mk'`.

**3.2.2.** Define: a commutative square is *homotopy cocartesian* when it exhibits its terminal corner as a
homotopy colimit of the span formed by the other three corners, and *homotopy cartesian* dually.
(Cisinski, Def. 2.3.22.)

**3.2.3.** Prove: a pushout square in which all maps are cofibrations between cofibrant objects is homotopy
cocartesian; a square is homotopy cocartesian exactly when it is isomorphic in the homotopy category of
squares to such a pushout square, and exactly when its transpose is. (Cisinski, Ex. 2.3.23, Rem. 2.3.24,
Prop. 2.3.25.)
