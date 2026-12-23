module

public import Mathlib

@[expose] public section

/-!
# Power-free words from lists

Suppose that every step offers a list of `q` letters, which may depend on the whole word written so
far, and the next letter must come from it. The theorems say that at least as many power-free
words of length `n` can be written as over one fixed alphabet of `q` letters:

* `power_free`, `cube_free`: words without `k`-th powers, `k ≥ 3`, `q ≥ 3`;
* `overlap_free`: overlap-free words, `q ≥ 4`;
* `exponent_large`, `exponent_plus_large`: exponents between 2 and `26/9`, `q ≥ 4`;
* `exponent_three`, `exponent_plus_three`: exponents between 3 and `31/8`, `q = 3`;
* `match_sequences`, `match_sequences_three`: a common generalization;
* `below`, `power_free_below`: the same when a word has already been written;
* `fixed_lists`: one list for each position;
* `constant`: equality if the same letters are offered every time.

This file has the definitions and the statements. The proofs are in `Check.lean`, which repeats
both, and in `PowerFree/`.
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
    Set.ncard {w ∈ paths (fun _ => A) n | Good c w} =
      Set.ncard {w : List (Fin A.card) | w.length = n ∧ Good c w} := by
  sorry

/-! ## Powers -/

/-- Words without `k`-th powers, three or more letters. -/
theorem power_free (k : ℕ) (hk : 3 ≤ k) (q : ℕ) (hq : 3 ≤ q) (n : ℕ) (α : Type)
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
theorem power_free_below (k : ℕ) (hk : 3 ≤ k) (q : ℕ) (hq : 3 ≤ q) (l : ℕ) (α : Type)
    (choices : List α → Finset α) (u : List α) (hu : KthPowerFree k u)
    (e : α → Fin q) (he : ∀ a ∈ u, ∀ b ∈ u, e a = e b → a = b)
    (h : ∀ v : List α, v.length < l → (choices (u ++ v)).card = q) :
    Set.ncard {v : List (Fin q) | v.length = l ∧ KthPowerFree k (u.map e ++ v)} ≤
      Set.ncard {v ∈ pathsFrom choices u l | KthPowerFree k (u ++ v)} := by
  sorry

/-! ## Overlaps and exponents -/

/-- Overlap-free words, four or more letters. -/
theorem overlap_free (q : ℕ) (hq : 4 ≤ q) (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ OverlapFree w} ≤
      Set.ncard {w ∈ paths choices n | OverlapFree w} := by
  sorry

/-- Exponents `2 < β < 26/9`, four or more letters. -/
theorem exponent_large (β : ℝ) (h2 : 2 < β) (hβ : β < 26/9) (q : ℕ) (hq : 4 ≤ q)
    (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentFree β w} ≤
      Set.ncard {w ∈ paths choices n | ExponentFree β w} := by
  sorry

/-- Exponents `2⁺ ≤ β⁺ < 26/9`, four or more letters. -/
theorem exponent_plus_large (β : ℝ) (h2 : 2 ≤ β) (hβ : β < 26/9) (q : ℕ) (hq : 4 ≤ q)
    (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentPlusFree β w} ≤
      Set.ncard {w ∈ paths choices n | ExponentPlusFree β w} := by
  sorry

/-- Exponents `3 < β < 31/8`, three letters. -/
theorem exponent_three (β : ℝ) (h3 : 3 < β) (hβ : β < 31/8)
    (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = 3) :
    Set.ncard {w : List (Fin 3) | w.length = n ∧ ExponentFree β w} ≤
      Set.ncard {w ∈ paths choices n | ExponentFree β w} := by
  sorry

/-- Exponents `3⁺ ≤ β⁺ < 31/8`, three letters. -/
theorem exponent_plus_three (β : ℝ) (h3 : 3 ≤ β) (hβ : β < 31/8)
    (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = 3) :
    Set.ncard {w : List (Fin 3) | w.length = n ∧ ExponentPlusFree β w} ≤
      Set.ncard {w ∈ paths choices n | ExponentPlusFree β w} := by
  sorry

end Check
