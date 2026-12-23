module

public import PowerFree.TwoLoss

@[expose] public section

/-!
# Two letters: sums over the periods

`rate` bounds, in units of `10⁻⁹`, the double sum over the periods which bounds a fee, and also the
share of the words lost through long periods.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (wordsOf mem_wordsOf)

/-- `b (4/7) ^ n` in units of `10⁻⁹`, rounded up. -/
def unit (b n : ℕ) : ℕ := b * 4^n * 10^9 / 7^n + 1

/-- An upper bound for the number of words of length `r` after a letter. -/
def wordBound (r : ℕ) : ℕ := if r ≤ 2 then 2^r else 7 * 2^(r-3)

/-- The periods `e + 1 + m` with `m ≥ m₀`, of which at most `A` letters lie before the last `e + 1`
letters of the history. -/
def rate (c₀ : ℕ → ℕ) (e m₀ A sub : ℕ) : ℕ :=
  5000 + ∑ m ∈ range 48, if m < m₀ then 0 else ∑ r ∈ range (m+1),
    if A < m - r then 0 else unit (wordBound r) (r + c₀ (e+1+m) - sub)

theorem unit_ge (b n : ℕ) : (10:ℝ)^9 * (b * (4/7)^n) ≤ unit b n := by
  have h1 : b * 4^n * 10^9 < 7^n * (b * 4^n * 10^9 / 7^n + 1) :=
    Nat.lt_mul_div_succ _ (by positivity)
  have h2 : (b:ℝ) * 4^n * 10^9 ≤ 7^n * unit b n := by
    unfold unit
    exact_mod_cast h1.le
  rw [div_pow, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

variable {c c₀ : ℕ → ℕ} {K : ℕ}

/-- The counts grow at least by the factor `7/4`, up to length `k`. -/
def StepTo (c : ℕ → ℕ) (k : ℕ) : Prop := ∀ j < k, 7 * W c (Fin 2) j ≤ 4 * W c (Fin 2) (j+1)

theorem StepTo.ratio {k : ℕ} (h : StepTo c k) {i : ℕ} (hi : i ≤ k) :
    (W c (Fin 2) (k-i) : ℝ) ≤ (4/7)^i * W c (Fin 2) k := by
  refine ratio_of_step (by norm_num) (fun j hj => ?_) hi
  have : (7:ℝ) * W c (Fin 2) j ≤ 4 * W c (Fin 2) (j+1) := by exact_mod_cast h j hj
  linarith

theorem W_succ_le_two (k : ℕ) : W c (Fin 2) (k+1) ≤ 2 * W c (Fin 2) k := by
  simpa using W_succ_le (c := c) (β := Fin 2) k

theorem F_two (h : List (Fin 2)) (k : ℕ) :
    F c h (k+1) = F c (h ++ [0]) k + F c (h ++ [1]) k := by
  rw [F_succ, Fin.sum_univ_two]

theorem four_bad (h1 : c 1 = 3) (x : Fin 2) : ¬ Good c [x, x, x, x] := by
  intro h
  refine h 0 1 ⟨one_pos, by simp [h1], fun i hi => ?_⟩
  rw [h1] at hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

theorem W_three_le (h1 : c 1 = 3) : W c (Fin 2) 3 ≤ 7 := by
  have h2 : ∀ s : List (Fin 2), F c s 0 ≤ 1 := fun s => by
    rw [F_zero]
    split <;> simp
  have h3 : F c [(0 : Fin 2), 0, 0, 0] 0 = 0 := F_bad (four_bad h1 0) 0
  rw [← F_single (0 : Fin 2) 3]
  simp only [F_two, List.cons_append, List.nil_append]
  have a1 := h2 [0, 0, 0, 1]
  have a2 := h2 [0, 0, 1, 0]
  have a3 := h2 [0, 0, 1, 1]
  have a4 := h2 [0, 1, 0, 0]
  have a5 := h2 [0, 1, 0, 1]
  have a6 := h2 [0, 1, 1, 0]
  have a7 := h2 [0, 1, 1, 1]
  omega

theorem W_le_wordBound (hc : MatchSeq c 2) (h1 : c 1 = 3) (r : ℕ) :
    W c (Fin 2) r ≤ wordBound r := by
  unfold wordBound
  split
  · simpa using W_le_pow (β := Fin 2) hc r
  · obtain ⟨i, rfl⟩ : ∃ i, r = i + 3 := ⟨r-3, by omega⟩
    rw [Nat.add_sub_cancel]
    induction i with
    | zero => simpa using W_three_le h1
    | succ i ih =>
      have h2 := W_succ_le_two (c := c) (i+3)
      have h3 := ih (by omega)
      rw [show i + 1 + 3 = i + 3 + 1 by omega, pow_succ]
      omega

/-- **The bound by `rate`.** Here `k` letters are left after `sub` letters. -/
theorem sum_pairs_le (hK : Known c c₀ K) {k : ℕ} (hs : StepTo c k) {e m₀ A sub : ℕ} (he : 1 ≤ e)
    (hsub : sub ≤ c e) (X : Finset (ℕ × ℕ))
    (hX : ∀ x ∈ X, m₀ ≤ x.1 + x.2 ∧ (A < 48 → x.1 ≤ A) ∧ x.2 + c (e+1+x.1+x.2) ≤ k + sub) :
    (10:ℝ)^9 * ∑ x ∈ X, (W c (Fin 2) x.2 : ℝ) *
        W c (Fin 2) (k + sub - (x.2 + c (e+1+x.1+x.2))) ≤
      rate c₀ e m₀ A sub * W c (Fin 2) k := by
  have hc := hK.seq
  set w : ℝ := (W c (Fin 2) k : ℝ) with hw
  have hw0 : 0 ≤ w := by positivity
  have hterm : ∀ x ∈ X, ∀ E, E + sub ≤ x.2 + c (e+1+x.1+x.2) →
      (W c (Fin 2) (k + sub - (x.2 + c (e+1+x.1+x.2))) : ℝ) ≤ (4/7)^E * w := by
    intro x hx E hE
    have h1 := (hX x hx).2.2
    have h2 := hs.ratio (i := x.2 + c (e+1+x.1+x.2) - sub) (by omega)
    rw [show k - (x.2 + c (e+1+x.1+x.2) - sub) = k + sub - (x.2 + c (e+1+x.1+x.2)) by omega] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hw0)
  have hgrow : ∀ m, sub + 2 * (1 + m) ≤ c (e+1+m) := fun m => by
    have := hc.add_mul_le he (1+m)
    rw [← Nat.add_assoc] at this
    omega
  let near := X.filter fun x => x.1 + x.2 < 48
  let far := X.filter fun x => ¬ x.1 + x.2 < 48
  have hfar : (10:ℝ)^9 * ∑ x ∈ far, (W c (Fin 2) x.2 : ℝ) *
      W c (Fin 2) (k + sub - (x.2 + c (e+1+x.1+x.2))) ≤ 5000 * w := by
    have h1 : ∀ x ∈ far, (W c (Fin 2) x.2 : ℝ) *
        W c (Fin 2) (k + sub - (x.2 + c (e+1+x.1+x.2))) ≤
          (3/4:ℝ)^48 * ((1/2)^x.1 * (1/2)^x.2) * w := by
      intro x hx
      obtain ⟨hx, h48⟩ := mem_filter.mp hx
      have h2 := hgrow (x.1+x.2)
      rw [show e + 1 + (x.1 + x.2) = e + 1 + x.1 + x.2 by omega] at h2
      have h3 := hterm x hx (3*x.2 + 2*x.1) (by omega)
      have h4 : (W c (Fin 2) x.2 : ℝ) ≤ 2^x.2 := by
        exact_mod_cast (by simpa using W_le_pow (β := Fin 2) hc x.2)
      calc _ ≤ (2:ℝ)^x.2 * ((4/7)^(3*x.2 + 2*x.1) * w) :=
            mul_le_mul h4 h3 (by positivity) (by positivity)
        _ = ((128/343:ℝ)^x.2 * (16/49)^x.1) * w := by
            rw [pow_add, pow_mul, pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow]
            norm_num
        _ ≤ ((3/8:ℝ)^x.2 * (3/8)^x.1) * w := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) hw0
            · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
            · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = (3/4:ℝ)^(x.1+x.2) * ((1/2)^x.1 * (1/2)^x.2) * w := by
            rw [show (3/8:ℝ) = 3/4 * (1/2) by norm_num, mul_pow, mul_pow, pow_add]
            ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hw0
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 := sum_pow_mul_pow_le (x := 1/2) (y := 1/2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) far
    calc _ ≤ (10:ℝ)^9 * ∑ x ∈ far, (3/4:ℝ)^48 * ((1/2)^x.1 * (1/2)^x.2) * w :=
          mul_le_mul_of_nonneg_left (sum_le_sum h1) (by positivity)
      _ = (10:ℝ)^9 * ((3/4:ℝ)^48 * ∑ x ∈ far, (1/2:ℝ)^x.1 * (1/2)^x.2) * w := by
          rw [mul_assoc]
          congr 1
          rw [mul_sum, sum_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hw0
          norm_num at h2 ⊢
          linarith
  have hnear : (10:ℝ)^9 * ∑ x ∈ near, (W c (Fin 2) x.2 : ℝ) *
      W c (Fin 2) (k + sub - (x.2 + c (e+1+x.1+x.2))) ≤
      ((∑ m ∈ range 48, if m < m₀ then 0 else ∑ r ∈ range (m+1),
        if A < m - r then 0 else unit (wordBound r) (r + c₀ (e+1+m) - sub) : ℕ) : ℝ) * w := by
    have hmap : ∀ x ∈ near, x.1 + x.2 ∈ range 48 := fun x hx =>
      mem_range.mpr (mem_filter.mp hx).2
    rw [← sum_fiberwise_of_maps_to hmap, mul_sum, Nat.cast_sum, sum_mul]
    refine sum_le_sum fun m _ => ?_
    split
    · rename_i hm
      rw [filter_false_of_mem fun x hx h => ?_]
      · simp
      · have := (hX x (mem_filter.mp hx).1).1
        omega
    have hin : ∀ x ∈ near.filter (fun x => x.1 + x.2 = m), (10:ℝ)^9 * ((W c (Fin 2) x.2 : ℝ) *
        W c (Fin 2) (k + sub - (x.2 + c (e+1+x.1+x.2)))) ≤
          ((if A < m - x.2 then 0 else unit (wordBound x.2) (x.2 + c₀ (e+1+m) - sub) : ℕ) : ℝ) *
            w := by
      intro x hx
      obtain ⟨hx, hm⟩ := mem_filter.mp hx
      obtain ⟨hxX, h48⟩ := mem_filter.mp hx
      rw [ite_eq_right (by have := (hX x hxX).2.1; omega)]
      have h1 := hK.le (e+1+m) (by omega)
      have h2 := hgrow m
      have h3 := hterm x hxX (x.2 + c₀ (e+1+m) - sub) (by
        rw [show e + 1 + x.1 + x.2 = e + 1 + m by omega]
        omega)
      have h4 : (W c (Fin 2) x.2 : ℝ) ≤ wordBound x.2 := by
        exact_mod_cast W_le_wordBound hc hK.one x.2
      have h5 := unit_ge (wordBound x.2) (x.2 + c₀ (e+1+m) - sub)
      calc _ ≤ (10:ℝ)^9 * (wordBound x.2 * ((4/7)^(x.2 + c₀ (e+1+m) - sub) * w)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h4 h3 (by positivity) (by positivity))
              (by positivity)
        _ = (10:ℝ)^9 * (wordBound x.2 * (4/7)^(x.2 + c₀ (e+1+m) - sub)) * w := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 hw0
    rw [mul_sum]
    refine (sum_le_sum hin).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hw0
    rw [Nat.cast_sum]
    rw [← sum_image (s := near.filter (fun x => x.1 + x.2 = m)) (g := Prod.snd)
      (f := fun r => ((if A < m - r then 0 else
        unit (wordBound r) (r + c₀ (e+1+m) - sub) : ℕ) : ℝ))]
    · refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun _ _ _ => by positivity
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
      have := (mem_filter.mp hx).2
      exact mem_range.mpr (by omega)
    · intro x hx y hy h
      have h1 := (mem_filter.mp hx).2
      have h2 := (mem_filter.mp hy).2
      exact Prod.ext (by omega) h
  have hsplit := sum_filter_add_sum_filter_not X (fun x => x.1 + x.2 < 48) fun x =>
    (W c (Fin 2) x.2 : ℝ) * W c (Fin 2) (k + sub - (x.2 + c (e+1+x.1+x.2)))
  rw [← hsplit, mul_add]
  unfold rate
  push_cast at hnear ⊢
  linarith

/-- The fee of a first payer that keeps the periods from `e + 1 + m₀` on. -/
theorem firstFee_le_rate (hK : Known c c₀ K) {k : ℕ} (hs : StepTo c k) {e m₀ sub : ℕ}
    (he : 1 ≤ e) (hsub : sub ≤ c e) :
    (10:ℝ)^9 * firstFee c (Fin 2) m₀ e (k + sub) ≤ rate c₀ e m₀ 48 sub * W c (Fin 2) k := by
  unfold firstFee
  refine sum_pairs_le hK hs he hsub _ fun x hx => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp hx
  exact ⟨h2, by omega, (mem_filter.mp h1).2⟩

end PowerFree
