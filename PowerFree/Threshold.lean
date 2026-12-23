module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The sum for the threshold of lists

For `0 < y < 1` let `E x` be the integral of `y ^ ⌊t⌋` from 0 to `x`. This function is concave and
piecewise linear, and `chord y n` is its line between `n` and `n + 1`, so `E` is the least of these
lines. The sum of `a y ^ (⌈a p⌉ - 1)` over `p ≤ P` is at most `E (a P)`, hence less than
`1 / (1 - y)` (`sum_ceil_le`). With `a = 1 / (√q - 1) ^ 2` and `y = 1 / √q` this is the condition
for growth by the factor `√q` (`sqrt_add_sum_le`).
-/

namespace PowerFree

open Finset

/-- The line through the points of `E` at `n` and `n + 1`. -/
noncomputable def chord (y : ℝ) (n : ℕ) (x : ℝ) : ℝ := (1 - y^n)/(1-y) + (x-n)*y^n

section
variable {y : ℝ} (h0 : 0 < y) (h1 : y < 1)
include h1

theorem chord_succ (n : ℕ) (x : ℝ) :
    chord y (n+1) x = chord y n x + (n+1-x) * (y^n * (1-y)) := by
  have : 1 - y ≠ 0 := by linarith
  unfold chord
  push_cast
  field_simp
  ring

include h0

/-- Between `m` and `m + 1` the line of `m` is the lowest. -/
theorem chord_le {m : ℕ} {x : ℝ} (hm : m = 0 ∨ (m:ℝ) ≤ x) (hx : x ≤ m+1) (n : ℕ) :
    chord y m x ≤ chord y n x := by
  have hy : ∀ i, 0 ≤ y^i * (1-y) := fun i => mul_nonneg (by positivity) (by linarith)
  rcases le_total m n with h | h
  · induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have h2 : (m:ℝ) ≤ n := by exact_mod_cast hn
      rw [chord_succ h1]
      have := mul_nonneg (by linarith : (0:ℝ) ≤ n+1-x) (hy n)
      linarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have key : ∀ i ≤ d, chord y (n+i) x ≤ chord y n x := by
      intro i hi
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        have h2 : ((n+i:ℕ):ℝ) + 1 ≤ x := by
          rcases hm with hm | hm
          · omega
          · refine le_trans ?_ hm
            exact_mod_cast (by omega : n + i + 1 ≤ n + d)
        rw [← Nat.add_assoc, chord_succ h1]
        have := mul_nonneg (by linarith : 0 ≤ x - ((n+i:ℕ)+1)) (hy (n+i))
        linarith [ih (by omega)]
    exact key d le_rfl

theorem sum_le_chord {a : ℝ} (ha : 0 < a) (P n : ℕ) :
    a * ∑ p ∈ range P, y^(⌈a*(p+1:ℕ)⌉₊ - 1) ≤ chord y n (a*P) := by
  induction P generalizing n with
  | zero =>
    have := chord_le h0 h1 (m := 0) (x := 0) (.inl rfl) (by norm_num) n
    simpa [chord] using this
  | succ P ih =>
    have hx : 0 < a*(P+1:ℕ) := by positivity
    have h2 : ((⌈a*(P+1:ℕ)⌉₊ - 1 : ℕ):ℝ) = ⌈a*(P+1:ℕ)⌉₊ - 1 := by
      rw [Nat.cast_sub (Nat.ceil_pos.mpr hx), Nat.cast_one]
    refine le_trans ?_ (chord_le h0 h1 (m := ⌈a*(P+1:ℕ)⌉₊ - 1) (.inr ?_) ?_ n)
    · rw [sum_range_succ, mul_add]
      refine (add_le_add_left (ih (⌈a*(P+1:ℕ)⌉₊ - 1)) _).trans (le_of_eq ?_)
      unfold chord
      push_cast
      ring
    · rw [h2]
      linarith [Nat.ceil_lt_add_one hx.le]
    · rw [h2]
      linarith [Nat.le_ceil (a*(P+1:ℕ))]

theorem sum_ceil_le {a : ℝ} (ha : 0 < a) (s : Finset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) :
    a * ∑ p ∈ s, y^(⌈a*p⌉₊ - 1) ≤ 1/(1-y) := by
  obtain ⟨P, hP⟩ := s.exists_nat_subset_range
  have h2 : ∑ p ∈ s, y^(⌈a*p⌉₊ - 1) ≤ ∑ p ∈ range P, y^(⌈a*(p+1:ℕ)⌉₊ - 1) := by
    rw [← sum_image (s := range P) (g := (· + 1)) (f := fun p => y^(⌈a*(p:ℕ)⌉₊ - 1))
      fun _ _ _ _ h => Nat.succ_injective h]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
    have h3 := mem_range.mp (hP hp)
    have h4 := hs p hp
    exact mem_image.mpr ⟨p-1, mem_range.mpr (by omega), Nat.sub_add_cancel h4⟩
  refine (mul_le_mul_of_nonneg_left h2 ha.le).trans
    ((sum_le_chord h0 h1 ha P ⌈a*P⌉₊).trans ?_)
  have h3 := Nat.le_ceil (a*P)
  have h4 : (a*P - ⌈a*P⌉₊) * y^⌈a*P⌉₊ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have h5 : (1 - y^⌈a*P⌉₊)/(1-y) ≤ 1/(1-y) :=
    div_le_div_of_nonneg_right (by linarith [pow_pos h0 ⌈a*P⌉₊]) (by linarith)
  unfold chord
  linarith

end

/-- The condition for growth by the factor `√q`, for the exponent `1 + 1 / (√q - 1) ^ 2`. -/
theorem sqrt_add_sum_le {q : ℕ} (hq : 2 ≤ q) (s : Finset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) :
    √q + ∑ p ∈ s, (1/√q)^(⌈1/(√q-1)^2 * p⌉₊ - 1) ≤ q := by
  have hb : 1 < √(q:ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
    omega
  have hb' : √(q:ℝ) - 1 ≠ 0 := by linarith
  have h1 : √(q:ℝ) * √q = q := Real.mul_self_sqrt (Nat.cast_nonneg q)
  have ha : 0 < 1/(√(q:ℝ)-1)^2 := by positivity
  have h2 := sum_ceil_le (y := 1/√q) (by positivity) (by rw [div_lt_one (by linarith)]; exact hb)
    ha s hs
  have h3 : 1/(1 - 1/√(q:ℝ)) = 1/(√q-1)^2 * (q - √q) := by
    have : √(q:ℝ) ≠ 0 := by linarith
    rw [show (q:ℝ) - √q = √q * (√q - 1) by linear_combination -h1]
    field_simp
  rw [h3] at h2
  linarith [le_of_mul_le_mul_left h2 ha]

end PowerFree
