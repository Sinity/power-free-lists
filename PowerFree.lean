module

public import PowerFree.BelowTwo
public import PowerFree.Circular
public import PowerFree.Equality
public import PowerFree.Exponents
public import PowerFree.Infinite
public import PowerFree.Integral
public import PowerFree.ListGrowth
public import PowerFree.RandomWords
public import PowerFree.ThreeHigh
public import PowerFree.ThreeLow
public import PowerFree.Threshold
public import PowerFree.ThueMorse
public import PowerFree.TwoLetters
public import PowerFree.TwoLow

/-!
# Power-free words from lists

The statements are in `Check.lean`, `CheckMore.lean`, `CheckRandom.lean` and `CheckLimits.lean`.
Lemma numbers are those of the paper.

* Lemma 1, growth: `Growth`, `W_lower`, `W_step_run`; its constants: `Constants`,
  `Constants.rates`
* Lemma 2, lower bound after a given word: `Growth`, `F_lower`, `lower_snoc`
* Lemma 3, one vertex: `Vertex`, `vertex`
* The first payer and its fee: `Vertex`, `exists_dec`, `first_le`
* Lemma 4, a letter of `S`: `Gap`, `gap_old`
* Lemma 5, the letter `o` comes back: `Gap`, `gap_return_of_not_dvd`, `gap_return_of_dvd`
* Sum over the tree: `Main`, `account`
* Exponents and overlaps as match sequences: `Exponents`, `ExponentSeq`, `good_ceil_iff`,
  `good_overlap_iff`; the values of `c` after a number that divides `c N`: `LongStep`
* Lemma 6, one last new letter; Lemma 7, long words: `Long`, `gap_return_marked`,
  `gap_return_twice`, `gap_return_between`; the comparison with the fee: `SecondPayer`, `gap_long`
* Lemma 8, the second payer: `SecondPayer`, `Late.facts`, `treeBound_of_payers`
* Theorem 1, and Theorem 2 for all exponents above 2 (`q ≥ 4`) and from 3 on (`q = 3`):
  `SecondPayer`, `treeBound_three_le`, `ExponentSeq.treeBound`
* Three letters, exponents from `5/2⁺` to 3: `Slope`, `ThreeHigh`, `treeBound_slope`
* Three letters, exponents from `2⁺` to `5/2`: `ThreeLow`, `treeBound_low`; the counts:
  `ThreeGrowth`, `LowSeq.growth`; the gaps: `ThreeGap`, `ThreeOld`, `ThreeReturn`
* Lemma 10; two letters and all exponents from 4 on: `TwoLetters`, `Late.left_two`,
  `treeBound_two`, `ExponentSeq.treeBound_two`
* Two letters, exponents from 3⁺ to below 4, with the constants of the Lean proof: the lost words
  `TwoWords`, `TwoLoss`, `lossBound`; the programs `TwoRate`, `TwoNumbers`; growth `TwoGrowth`,
  `slow_all`; Lemma 17, gaps: `TwoGaps`, `Class.gap_return`, `Class.gap_same`; Lemma 18, payers:
  `TwoPayers`, `Late.turn`, `Class.treeBound`; the seven classes: `TwoNear`, `TwoClass1` to
  `TwoClass7`; all exponents above 3: `TwoRun`, `TwoSeq`, `TwoLow`, `twoSeq_ceil`, `twoSeq_floor`
* Equality only for equal lists: `Equality`, `Rates.runLt`, `LowSeq.runLt`, `runLt_two`,
  `Class.runLt`, `le_of_minimal`, `fixed_eq`; two letters: `ThueMorse`, `exists_good_run`, and
  `le_countFrom_below`
* Growth for lists: `ListGrowth`, `mul_countFrom_le`, `countFrom_growth`, `sum_div_le`
* Counterexamples below exponent 2: `BelowTwo`, `fewest`, `exists_choices`
* `k`-th powers as a match sequence: `Integral`, `good_mul_iff`
* Theorem 4, random letters: `RandomAverage`, `exists_choices`; `RandomLists`, `uniform_of_le`;
  `RandomWords`, `prob_ge`, `prob_eq_iff`
* Infinite words: `Infinite`, `exists_infinite`; the upper bound of Theorem 5: `Threshold`,
  `sqrt_add_sum_le`
* Theorem 6, circular words: `Circular`, `pow_mul_line_le`, `card_across_le`, `circle_ge`
-/
