module

public import PowerFree.Exponents
public import PowerFree.Integral

/-!
# Power-free words from lists

The statements are in `Check.lean`. Lemma numbers are those of the paper.

* Lemma 1, growth: `Growth`, `W_ratio`
* Lemma 2, lower bound after a given word: `Growth`, `F_lower`, `lower_snoc`
* Lemma 3, one vertex: `Vertex`, `vertex`
* The first payer and its fee: `Vertex`, `exists_dec`, `first_le`
* Lemma 4, a letter of `S`: `Gap`, `gap_old`
* Lemma 5, the letter `o` comes back: `Gap`, `gap_return`
* Sum over the tree; Theorem 1: `Main`, `account`, `treeBound_of_not_dvd`
* Lemma 6, one last new letter; Lemma 7(a), long words: `Long`,
  `gap_return_marked`, `gap_return_twice`
* Lemma 8, the second payer; Theorem 2 for `k`-th powers: `SecondPayer`,
  `second_le`, `treeBound_mul`
* Exponents and overlaps as match sequences: `Exponents`, `good_ceil_iff`, `good_overlap_iff`
* `k`-th powers as a match sequence: `Integral`, `good_mul_iff`
-/
