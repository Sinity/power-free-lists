module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Power-free words from lists

Suppose that every step offers a list of `q` letters, which may depend on the whole word written so
far, and the next letter must come from it. The theorems say that at least as many power-free
words of length `n` can be written as over one fixed alphabet of `q` letters:

* `power_free`, `cube_free`: words without `k`-th powers, for `k ≥ 3` and `q ≥ 3`, or `k ≥ 4` and
  `q = 2`;
* `overlap_free`: overlap-free words, `q ≥ 3`;
* `exponent_free`, `exponent_plus_free`: all exponents above 2 for `q ≥ 3`, and above 3 for
  `q = 2`;
* `match_sequences`, `match_sequences_three`: a common generalization, `q ≥ 3`;
* `below`, `power_free_below`: the same when a word has already been written;
* `fixed_lists`: one list for each position;
* `constant`: equality if the same letters are offered every time;
* `five_thirds`, `eight_fifths`, `eight_fifths_plus`, `three_halves_plus`, `three_halves`,
  `seven_fifths_plus`: below exponent 2 constant lists do not always give the least number of words.
* `fixed_lists_eq`, `power_free_eq`, `exponent_free_eq`, `exponent_plus_free_eq`: if one list is
  fixed for each position, only equal lists attain the least number of words, from the first length
  at which a word is excluded. For `q = 2` the exponents here start at 4.
* `growth`, `growth_nil`: the number of good continuations grows at least by a constant factor.
* `long_words`: words of every length without exponents above `1 + 1/t` from lists of `q` letters,
  if `t + 2 √t ≤ q`.

This file has the definitions and the statements. The proofs are in `Check.lean` and
`CheckMore.lean`, which repeat both, and in `PowerFree/`.
-/

namespace Check

/-- Words of length `n` in which the letter written after each prefix `u` is in `choices u`.
These are the root-to-leaf paths of a tree of depth `n`. -/
def paths {α : Type} (choices : List α → Finset α) (n : ℕ) : Set (List α) :=
  {w | w.length = n ∧ ∀ u a v, w = u ++ a :: v → a ∈ choices u}

/-- Words `v` of length `k` that follow `u` when the letter written after each prefix `w`
is in `choices w`. -/
def pathsFrom {α : Type} (choices : List α → Finset α) (u : List α) (k : ℕ) : Set (List α) :=
  {v | v.length = k ∧ ∀ x a y, v = x ++ a :: y → a ∈ choices (u ++ x)}

/-- No factor `a u a u a`, where `a` is a letter and `u` a word. -/
def OverlapFree {α : Type} (w : List α) : Prop :=
  ∀ x a u y, w ≠ x ++ a :: u ++ a :: u ++ a :: y

/-- No factor `u u ⋯ u` of `k` equal nonempty blocks. -/
def KthPowerFree {α : Type} (k : ℕ) (w : List α) : Prop :=
  ∀ x u y, u ≠ [] → w ≠ x ++ (List.replicate k u).flatten ++ y

/-- No factor `u u u` with `u` nonempty. -/
def CubeFree {α : Type} (w : List α) : Prop :=
  ∀ x u y, u ≠ [] → w ≠ x ++ u ++ u ++ u ++ y

/-- Letters at distance `p` are equal. -/
def HasPeriod {α : Type} (v : List α) (p : ℕ) : Prop :=
  ∀ i, i + p < v.length → v[i]? = v[i+p]?

/-- `β`-free: every factor of period `p` is shorter than `β p`. -/
def ExponentFree {α : Type} (β : ℝ) (w : List α) : Prop :=
  ∀ v, v <:+: w → ∀ p, 0 < p → HasPeriod v p → (v.length : ℝ) < β * p

/-- `β⁺`-free: every factor of period `p` has length at most `β p`. -/
def ExponentPlusFree {α : Type} (β : ℝ) (w : List α) : Prop :=
  ∀ v, v <:+: w → ∀ p, 0 < p → HasPeriod v p → (v.length : ℝ) ≤ β * p

/-- Every factor of period `p` is shorter than `p + c p`. -/
def Good {α : Type} (c : ℕ → ℕ) (w : List α) : Prop :=
  ∀ v, v <:+: w → ∀ p, 0 < p → HasPeriod v p → v.length < p + c p

/-! ## Match sequences -/

/-- Four or more letters, and `c` strictly increasing. -/
theorem match_sequences (c : ℕ → ℕ) (h1 : 2 ≤ c 1) (hc : ∀ p, 1 ≤ p → c p + 1 ≤ c (p+1))
    (q : ℕ) (hq : 4 ≤ q) (hd : ∀ N, c (q-1) + (q-1) ≤ N → ¬ N ∣ c N)
    (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} ≤
      Set.ncard {w ∈ paths choices n | Good c w} := by
  sorry

/-- Three letters, and steps of at least 2. -/
theorem match_sequences_three (c : ℕ → ℕ) (h1 : 2 ≤ c 1) (hc : ∀ p, 1 ≤ p → c p + 2 ≤ c (p+1))
    (hd : ∀ N, c 2 + 2 ≤ N → ¬ N ∣ c N) (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = 3) :
    Set.ncard {w : List (Fin 3) | w.length = n ∧ Good c w} ≤
      Set.ncard {w ∈ paths choices n | Good c w} := by
  sorry

/-- After a good word `u` with at most `q` different letters. The map `e` names these letters in
the constant alphabet. -/
theorem below (c : ℕ → ℕ) (h1 : 2 ≤ c 1) (q : ℕ)
    (hc : 4 ≤ q ∧ (∀ p, 1 ≤ p → c p + 1 ≤ c (p+1)) ∨
      q = 3 ∧ (∀ p, 1 ≤ p → c p + 2 ≤ c (p+1)))
    (hd : ∀ N, c (q-1) + (q-1) ≤ N → ¬ N ∣ c N)
    (k : ℕ) (α : Type) (choices : List α → Finset α) (u : List α) (hu : Good c u)
    (e : α → Fin q) (he : ∀ a ∈ u, ∀ b ∈ u, e a = e b → a = b)
    (h : ∀ v : List α, v.length < k → (choices (u ++ v)).card = q) :
    Set.ncard {v : List (Fin q) | v.length = k ∧ Good c (u.map e ++ v)} ≤
      Set.ncard {v ∈ pathsFrom choices u k | Good c (u ++ v)} := by
  sorry

/-- One list for each position. -/
theorem fixed_lists (c : ℕ → ℕ) (h1 : 2 ≤ c 1) (q : ℕ)
    (hc : 4 ≤ q ∧ (∀ p, 1 ≤ p → c p + 1 ≤ c (p+1)) ∨
      q = 3 ∧ (∀ p, 1 ≤ p → c p + 2 ≤ c (p+1)))
    (hd : ∀ N, c (q-1) + (q-1) ≤ N → ¬ N ∣ c N)
    (n : ℕ) (α : Type) (L : ℕ → Finset α) (hL : ∀ i < n, (L i).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} ≤
      Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ Good c w} := by
  sorry

/-- Equality if the same letters are offered every time. -/
theorem constant (c : ℕ → ℕ) (n : ℕ) (α : Type) (A : Finset α) :
    Set.ncard {w ∈ paths (fun _u => A) n | Good c w} =
      Set.ncard {w : List (Fin A.card) | w.length = n ∧ Good c w} := by
  sorry

/-! ## Powers -/

/-- Words without `k`-th powers: `k ≥ 3` for three or more letters, `k ≥ 4` for two letters. -/
theorem power_free (k q : ℕ) (hq : 3 ≤ q ∧ 3 ≤ k ∨ q = 2 ∧ 4 ≤ k) (n : ℕ) (α : Type)
    (choices : List α → Finset α) (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ KthPowerFree k w} ≤
      Set.ncard {w ∈ paths choices n | KthPowerFree k w} := by
  sorry

/-- Cube-free words, three or more letters. -/
theorem cube_free (q : ℕ) (hq : 3 ≤ q) (n : ℕ) (α : Type)
    (choices : List α → Finset α) (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ CubeFree w} ≤
      Set.ncard {w ∈ paths choices n | CubeFree w} := by
  sorry

/-- After a word `u` without `k`-th powers and with at most `q` different letters. -/
theorem power_free_below (k q : ℕ) (hq : 3 ≤ q ∧ 3 ≤ k ∨ q = 2 ∧ 4 ≤ k) (l : ℕ) (α : Type)
    (choices : List α → Finset α) (u : List α) (hu : KthPowerFree k u)
    (e : α → Fin q) (he : ∀ a ∈ u, ∀ b ∈ u, e a = e b → a = b)
    (h : ∀ v : List α, v.length < l → (choices (u ++ v)).card = q) :
    Set.ncard {v : List (Fin q) | v.length = l ∧ KthPowerFree k (u.map e ++ v)} ≤
      Set.ncard {v ∈ pathsFrom choices u l | KthPowerFree k (u ++ v)} := by
  sorry

/-! ## Overlaps and exponents -/

/-- Overlap-free words, three or more letters. -/
theorem overlap_free (q : ℕ) (hq : 3 ≤ q) (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ OverlapFree w} ≤
      Set.ncard {w ∈ paths choices n | OverlapFree w} := by
  sorry

/-- `β`-free words: `β > 2` for three or more letters, and `β > 3` for two letters. -/
theorem exponent_free (β : ℝ) (q : ℕ) (hq : 3 ≤ q ∧ 2 < β ∨ q = 2 ∧ 3 < β)
    (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentFree β w} ≤
      Set.ncard {w ∈ paths choices n | ExponentFree β w} := by
  sorry

/-- `β⁺`-free words: `β ≥ 2` for three or more letters, and `β ≥ 3` for two letters. -/
theorem exponent_plus_free (β : ℝ) (q : ℕ) (hq : 3 ≤ q ∧ 2 ≤ β ∨ q = 2 ∧ 3 ≤ β)
    (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentPlusFree β w} ≤
      Set.ncard {w ∈ paths choices n | ExponentPlusFree β w} := by
  sorry

/-! ## Below exponent 2 -/

/-- Exponent `5/3`: some lists of three letters leave 24 words of length 8, one alphabet 30. -/
theorem five_thirds : ∃ choices : List ℕ → Finset ℕ, (∀ u, (choices u).card = 3) ∧
    Set.ncard {w ∈ paths choices 8 | ExponentFree (5/3) w} = 24 ∧
    Set.ncard {w : List (Fin 3) | w.length = 8 ∧ ExponentFree (5/3) w} = 30 := by
  sorry

/-- Exponent `8/5`. -/
theorem eight_fifths : ∃ choices : List ℕ → Finset ℕ, (∀ u, (choices u).card = 3) ∧
    Set.ncard {w ∈ paths choices 8 | ExponentFree (8/5) w} = 24 ∧
    Set.ncard {w : List (Fin 3) | w.length = 8 ∧ ExponentFree (8/5) w} = 30 := by
  sorry

/-- Exponent `8/5⁺`. -/
theorem eight_fifths_plus : ∃ choices : List ℕ → Finset ℕ, (∀ u, (choices u).card = 3) ∧
    Set.ncard {w ∈ paths choices 8 | ExponentPlusFree (8/5) w} = 24 ∧
    Set.ncard {w : List (Fin 3) | w.length = 8 ∧ ExponentPlusFree (8/5) w} = 30 := by
  sorry

/-- Exponent `3/2⁺`. -/
theorem three_halves_plus : ∃ choices : List ℕ → Finset ℕ, (∀ u, (choices u).card = 3) ∧
    Set.ncard {w ∈ paths choices 8 | ExponentPlusFree (3/2) w} = 24 ∧
    Set.ncard {w : List (Fin 3) | w.length = 8 ∧ ExponentPlusFree (3/2) w} = 30 := by
  sorry

/-- Exponent `3/2`: some lists of four letters leave 192 words of length 9, one alphabet 216. -/
theorem three_halves : ∃ choices : List ℕ → Finset ℕ, (∀ u, (choices u).card = 4) ∧
    Set.ncard {w ∈ paths choices 9 | ExponentFree (3/2) w} = 192 ∧
    Set.ncard {w : List (Fin 4) | w.length = 9 ∧ ExponentFree (3/2) w} = 216 := by
  sorry

/-- Exponent `7/5⁺`. -/
theorem seven_fifths_plus : ∃ choices : List ℕ → Finset ℕ, (∀ u, (choices u).card = 4) ∧
    Set.ncard {w ∈ paths choices 9 | ExponentPlusFree (7/5) w} = 192 ∧
    Set.ncard {w : List (Fin 4) | w.length = 9 ∧ ExponentPlusFree (7/5) w} = 216 := by
  sorry

/-! ## Growth for lists -/

/-- After a word whose last letter occurs in it only once, the number of good continuations
grows with every letter at least by the factor `b`. -/
theorem growth (c : ℕ → ℕ) (hc : ∀ p, 1 ≤ p → 1 ≤ c p) (q : ℕ) (b : ℝ) (hb : 1 ≤ b)
    (hs : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p) → b + ∑ p ∈ s, (1/b)^(c p - 1) ≤ q)
    (k : ℕ) (α : Type) (choices : List α → Finset α) (u : List α) (x : α) (hx : x ∉ u)
    (h : ∀ v : List α, v.length ≤ k → (choices (u ++ [x] ++ v)).card = q) :
    b * Set.ncard {v ∈ pathsFrom choices (u ++ [x]) k | Good c (u ++ [x] ++ v)} ≤
      Set.ncard {v ∈ pathsFrom choices (u ++ [x]) (k+1) | Good c (u ++ [x] ++ v)} := by
  sorry

/-- The same from the empty word. -/
theorem growth_nil (c : ℕ → ℕ) (hc : ∀ p, 1 ≤ p → 1 ≤ c p) (q : ℕ) (b : ℝ) (hb : 1 ≤ b)
    (hs : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p) → b + ∑ p ∈ s, (1/b)^(c p - 1) ≤ q)
    (k : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length ≤ k → (choices u).card = q) :
    b * Set.ncard {w ∈ paths choices k | Good c w} ≤
      Set.ncard {w ∈ paths choices (k+1) | Good c w} := by
  sorry

/-- Lists of `q ≥ t + 2 √t` letters allow words of every length without exponents above
`1 + 1/t`. -/
theorem long_words (t q : ℕ) (ht : 1 ≤ t) (hq : t + 2 * √t ≤ q) (n : ℕ) (α : Type)
    (choices : List α → Finset α) (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    ∃ w ∈ paths choices n, ExponentPlusFree (1 + 1/t) w := by
  sorry

/-! ## Equality for fixed lists -/

/-- Match sequences: if a list of `q` letters is fixed for each of `n ≥ c 1 + 1` positions, then
the least number of good words is attained only by equal lists. -/
theorem fixed_lists_eq (c : ℕ → ℕ) (h1 : 2 ≤ c 1) (q : ℕ)
    (hc : 4 ≤ q ∧ (∀ p, 1 ≤ p → c p + 1 ≤ c (p+1)) ∨
      q = 3 ∧ (∀ p, 1 ≤ p → c p + 2 ≤ c (p+1)))
    (hd : ∀ N, c (q-1) + (q-1) ≤ N → ¬ N ∣ c N)
    (n : ℕ) (hn : c 1 + 1 ≤ n) (α : Type) (L : ℕ → Finset α) (hL : ∀ i < n, (L i).card = q) :
    Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ Good c w} =
      Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} ↔ ∀ i < n, L i = L 0 := by
  sorry

/-- Words without `k`-th powers, `k ≥ 3` for three or more letters and `k ≥ 4` for two letters, from
`n = k` on. -/
theorem power_free_eq (k q : ℕ) (hq : 3 ≤ q ∧ 3 ≤ k ∨ q = 2 ∧ 4 ≤ k) (n : ℕ) (hn : k ≤ n) (α : Type)
    (L : ℕ → Finset α) (hL : ∀ i < n, (L i).card = q) :
    Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ KthPowerFree k w} =
      Set.ncard {w : List (Fin q) | w.length = n ∧ KthPowerFree k w} ↔ ∀ i < n, L i = L 0 := by
  sorry

/-- `β`-free words: `β > 2` for three or more letters, and `β ≥ 4` for two letters. From `n = ⌈β⌉`
on, some words of length `n` are excluded. -/
theorem exponent_free_eq (β : ℝ) (q : ℕ) (hq : 3 ≤ q ∧ 2 < β ∨ q = 2 ∧ 4 ≤ β) (n : ℕ)
    (hn : β ≤ n) (α : Type) (L : ℕ → Finset α) (hL : ∀ i < n, (L i).card = q) :
    Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ ExponentFree β w} =
      Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentFree β w} ↔ ∀ i < n, L i = L 0 := by
  sorry

/-- `β⁺`-free words: `β ≥ 2` for three or more letters, and `β ≥ 4` for two letters. For `β = 2`
these are the overlap-free words. -/
theorem exponent_plus_free_eq (β : ℝ) (q : ℕ) (hq : 3 ≤ q ∧ 2 ≤ β ∨ q = 2 ∧ 4 ≤ β) (n : ℕ)
    (hn : β < n) (α : Type) (L : ℕ → Finset α) (hL : ∀ i < n, (L i).card = q) :
    Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ ExponentPlusFree β w} =
      Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentPlusFree β w} ↔
        ∀ i < n, L i = L 0 := by
  sorry

end Check
