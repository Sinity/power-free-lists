module

public import PowerFree.TwoNumbers
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Two letters: growth

For `c 1 = 3` and steps of at least 2 the counts grow at least by the factor `7/4` with each letter,
at most half of the words begin with a repeated letter, less than half from length 3 on, and at most
the share `139/250` with a new one. The induction starts with exact counts (`baseOk`); the step uses
`lossBound` after the words `00`, `01` and `0001`.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (wordsOf mem_wordsOf)

variable {c c₀ : ℕ → ℕ} {K : ℕ}

/-! ## Short words -/

theorem ends_of_power {w : List (Fin 2)} {s P : ℕ} (h : Power c w s P) (hle : c₀ P ≤ c P)
    (he : s + P + c P = w.length) : ends c₀ P w = true := by
  unfold ends
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨by omega, List.ext_getElem? fun i => ?_⟩
  rcases Nat.lt_or_ge i (c₀ P) with hi | hi
  · rw [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_drop]
    have h1 := h.2.2 (c P - c₀ P + i) (by omega)
    rw [show w.length - c₀ P + i = s + P + (c P - c₀ P + i) by omega, ← h1]
    congr 1; omega
  · rw [List.getElem?_eq_none (by rw [List.length_drop]; omega),
      List.getElem?_eq_none (by rw [List.length_take]; omega)]

theorem good_of_ends (hle : ∀ p, 1 ≤ p → c₀ p ≤ c p) {w : List (Fin 2)} {x : Fin 2}
    (hw : Good c w) (h : endsAny c₀ (w ++ [x]) = false) : Good c (w ++ [x]) := by
  intro s P hP
  have hl := hP.2.1
  have hP0 := hP.1
  rw [List.length_append, List.length_singleton] at hl
  by_cases h1 : s + P + c P ≤ w.length
  · exact hw s P (hP.congr fun i hi => (List.getElem?_append_left (by omega)).symm)
  · have h2 := ends_of_power hP (hle P hP0) (by simp; omega)
    unfold endsAny at h
    rw [List.any_eq_false] at h
    refine h (P-1) (List.mem_range.mpr (by simp; omega)) ?_
    rwa [show P - 1 + 1 = P by omega]

theorem low_le (hle : ∀ p, 1 ≤ p → c₀ p ≤ c p) {w : List (Fin 2)} (hw : Good c w) (x : Fin 2)
    (k : ℕ) : low c₀ (w ++ [x]) k ≤ F c (w ++ [x]) k := by
  induction k generalizing w x with
  | zero =>
    unfold low
    split
    · exact Nat.zero_le _
    · rename_i h
      rw [F_zero, ite_eq_left (good_of_ends hle hw (by simpa using h))]
  | succ k ih =>
    unfold low
    split
    · exact Nat.zero_le _
    · rename_i h
      have h1 := good_of_ends hle hw (by simpa using h)
      rw [F_two]
      exact Nat.add_le_add (ih h1 0) (ih h1 1)

theorem le_low (hK : Known c c₀ K) {N : ℕ} (hN : ∀ p, K < p → N < p + c₀ p) (h : List (Fin 2))
    (k : ℕ) (hk : h.length + k ≤ N) : F c h k ≤ low c₀ h k := by
  have hbad : ∀ w : List (Fin 2), w.length ≤ N → endsAny c₀ w = true → ¬ Good c w := by
    intro w hw he
    unfold endsAny at he
    rw [List.any_eq_true] at he
    obtain ⟨i, -, h1⟩ := he
    have h2 := h1
    unfold ends at h2
    rw [Bool.and_eq_true, decide_eq_true_eq] at h2
    have h3 : i + 1 ≤ K := by
      by_contra hn
      have := hN (i+1) (by omega)
      omega
    exact not_good_of_ends (by omega) (hK.eq _ (by omega) h3) h1
  induction k generalizing h with
  | zero =>
    unfold low
    split
    · rename_i he
      rw [F_bad (hbad h (by omega) he)]
    · rw [F_zero]
      split <;> simp
  | succ k ih =>
    unfold low
    split
    · rename_i he
      rw [F_bad (hbad h (by omega) he)]
    · rw [F_two]
      exact Nat.add_le_add (ih _ (by simp; omega)) (ih _ (by simp; omega))

theorem F_le_two_pow (h : List (Fin 2)) (k : ℕ) : F c h k ≤ 2^k := by
  induction k generalizing h with
  | zero =>
    rw [F_zero]
    split <;> simp
  | succ k ih =>
    rw [F_two, pow_succ]
    have := ih (h ++ [0])
    have := ih (h ++ [1])
    omega

theorem F_swap_same (x : Fin 2) (k : ℕ) : F c [x, x] k = F c [(0 : Fin 2), 0] k := by
  have := F_perm (c := c) (Equiv.swap x 0) [x, x] k
  simpa using this.symm

theorem F_swap_diff {x y : Fin 2} (h : x ≠ y) (k : ℕ) : F c [x, y] k = F c [(0 : Fin 2), 1] k := by
  have h1 : ∀ x y : Fin 2, x ≠ y → (Equiv.swap x 0) y = 1 := by decide
  have := F_perm (c := c) (Equiv.swap x 0) [x, y] k
  rw [← this]
  simp [h1 x y h]

theorem W_eq (k : ℕ) : W c (Fin 2) (k+1) = F c [(0 : Fin 2), 0] k + F c [(0 : Fin 2), 1] k := by
  rw [← F_single (0 : Fin 2), F_two]
  rfl

/-! ## What is proved about the counts -/

/-- The bounds for all words of length up to `j + 1`. -/
structure Slow (c : ℕ → ℕ) (j : ℕ) : Prop where
  step : StepTo c j
  pair : ∀ k < j, 2 * F c [(0 : Fin 2), 0] k ≤ W c (Fin 2) (k+1)
  strict : ∀ k < j, 2 ≤ k → 2 * F c [(0 : Fin 2), 0] k < W c (Fin 2) (k+1)
  change : ∀ k < j, 3 ≤ k → 250 * F c [(0 : Fin 2), 1] k ≤ 139 * W c (Fin 2) (k+1)
  upper : ∀ k < j, 4 ≤ k → 25 * W c (Fin 2) (k+1) ≤ 48 * W c (Fin 2) k

/-- Enough short words. -/
def Few (c : ℕ → ℕ) : Prop := ∀ n < 13, fewWords.getD n 0 ≤ W c (Fin 2) n

theorem Slow.mono {i j : ℕ} (h : Slow c j) (hij : i ≤ j) : Slow c i :=
  ⟨fun k hk => h.step k (by omega), fun k hk => h.pair k (by omega),
    fun k hk => h.strict k (by omega), fun k hk => h.change k (by omega),
    fun k hk => h.upper k (by omega)⟩

theorem part_ge (a b n : ℕ) (hb : 0 < b) : (10:ℝ)^9 * (a / b * (4/7)^n) ≤ part a b n := by
  have h1 : a * 4^n * 10^9 < b * 7^n * (a * 4^n * 10^9 / (b * 7^n) + 1) :=
    Nat.lt_mul_div_succ _ (by positivity)
  have h2 : (a:ℝ) * 4^n * 10^9 ≤ b * 7^n * part a b n := by
    unfold part
    exact_mod_cast h1.le
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [div_pow, div_mul_div_comm, mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

/-- `x (4/7) ^ n` with `x = a / b` bounds a share `m / W k`. -/
theorem le_part {a b n m w : ℕ} (hb : 0 < b) (h : (m:ℝ) ≤ a / b * (4/7)^n * w) :
    10^9 * m ≤ part a b n * w := by
  have h1 := mul_le_mul_of_nonneg_right (part_ge a b n hb) (Nat.cast_nonneg (α := ℝ) w)
  have h2 : (10:ℝ)^9 * m ≤ part a b n * w := by
    refine le_trans ?_ h1
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  exact_mod_cast h2

theorem Slow.same_le {k n : ℕ} (h : Slow c k) (h1 : n < k) (x : Fin 2) :
    (F c [x, x] (k-n-1) : ℝ) ≤ 1/2 * (4/7)^n * W c (Fin 2) k := by
  have h2 := h.pair (k-n-1) (by omega)
  have h3 := h.step.ratio (i := n) (by omega)
  rw [show k - n - 1 + 1 = k - n by omega] at h2
  rw [F_swap_same]
  have h4 : (2:ℝ) * F c [(0 : Fin 2), 0] (k-n-1) ≤ W c (Fin 2) (k-n) := by exact_mod_cast h2
  linarith

theorem Slow.diff_le {k n : ℕ} (h : Slow c k) (hw : Few c) (hk : 4 ≤ k) (h1 : n < k)
    {x y : Fin 2} (hxy : x ≠ y) :
    (F c [x, y] (k-n-1) : ℝ) ≤ 139/250 * (4/7)^n * W c (Fin 2) k := by
  rw [F_swap_diff hxy]
  rcases Nat.lt_or_ge (k-n-1) 3 with h2 | h2
  · -- at most `2 ^ i` words, and at least 13 of length 4
    have h3 := h.step.ratio (i := k-4) (by omega)
    rw [show k - (k-4) = 4 by omega] at h3
    have h4 : (13:ℝ) ≤ W c (Fin 2) 4 := by exact_mod_cast hw 4 (by omega)
    have h5 := F_le_two_pow (c := c) [0, 1] (k-n-1)
    obtain ⟨i, hi⟩ : ∃ i, i = k - n - 1 := ⟨_, rfl⟩
    rw [← hi] at h5 h2 ⊢
    have h6 : (F c [(0 : Fin 2), 1] i : ℝ) ≤ 2^i := by exact_mod_cast h5
    have h7 : (4/7:ℝ)^n = (4/7)^(k-4) * (4/7)^(3-i) := by
      rw [← pow_add]
      congr 1; omega
    rw [h7]
    have h8 := h4.trans h3
    generalize (4/7:ℝ)^(k-4) = u at h8 ⊢
    rw [show 139/250 * (u * (4/7)^(3-i)) * (W c (Fin 2) k : ℝ) =
      139/250 * (4/7)^(3-i) * (u * W c (Fin 2) k) by ring]
    generalize u * (W c (Fin 2) k : ℝ) = t at h8 ⊢
    generalize F c [(0 : Fin 2), 1] i = f at h6 ⊢
    clear hi h5 h7
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num at h6 ⊢ <;>
      have h9 := (Nat.cast_le (α := ℝ)).mpr h6 <;> push_cast at h9 <;> linarith
  · have h3 := h.change (k-n-1) (by omega) h2
    have h4 := h.step.ratio (i := n) (by omega)
    rw [show k - n - 1 + 1 = k - n by omega] at h3
    have h5 : (250:ℝ) * F c [(0 : Fin 2), 1] (k-n-1) ≤ 139 * W c (Fin 2) (k-n) := by
      exact_mod_cast h3
    linarith

theorem Slow.any_le {k n : ℕ} (h : Slow c k) (hw : Few c) (hk : 4 ≤ k) (h1 : n < k)
    (x y : Fin 2) : (F c [x, y] (k-n-1) : ℝ) ≤ 139/250 * (4/7)^n * W c (Fin 2) k := by
  by_cases hxy : x = y
  · subst hxy
    refine (h.same_le h1 x).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · exact h.diff_le hw hk h1 hxy

/-- The bounds for one letter, in the range of the exact counts. -/
theorem few_ge {n : ℕ} (h4 : 4 ≤ n) (h12 : n < 12) :
    part 139 250 n ≤ 10^9 / fewWords.getD n 1 + 1 := by
  interval_cases n <;> decide +kernel

theorem valid_aux {k : ℕ} (h : Slow c k) (hw : Few c) (hk : 4 ≤ k) (one : ℕ → ℕ)
    (h1 : ∀ n < k, part 139 250 n ≤ one n ∨ one n = unit 1 (n+1))
    (h2 : 10^9 ≤ one k * W c (Fin 2) k) :
    (Table.mk (fun n => part 1 2 (n-1)) (fun n => part 139 250 (n-1)) one).Valid c k where
  same n hn hnk x := by
    refine le_part (by norm_num) ?_
    have := h.same_le (n := n-1) (by omega) x
    rw [show k - (n-1) - 1 = k - n by omega] at this
    exact_mod_cast this
  diff n hn hnk x y hxy := by
    refine le_part (by norm_num) ?_
    have := h.diff_le hw hk (n := n-1) (by omega) hxy
    rw [show k - (n-1) - 1 = k - n by omega] at this
    exact_mod_cast this
  one n hn hnk x y := by
    have h3 := h.any_le hw hk hnk x y
    rcases h1 n hnk with h4 | h4
    · refine (le_part (a := 139) (b := 250) (by norm_num) (by exact_mod_cast h3)).trans
        (Nat.mul_le_mul_right _ h4)
    · simp only [h4]
      have h5 := unit_ge 1 (n+1)
      have h6 : (10:ℝ)^9 * F c [x, y] (k-n-1) ≤ unit 1 (n+1) * W c (Fin 2) k := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right h5 (by positivity))
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right ?_
          (by positivity))) (by positivity)
        rw [pow_succ]
        have : (0:ℝ) ≤ (4/7)^n := by positivity
        push_cast
        linarith
      exact_mod_cast h6
  last _ := h2

theorem last_aux {k : ℕ} (h : Slow c k) (hw : Few c) (hk : 4 ≤ k) :
    10^9 ≤ (if k < 12 then 10^9 / fewWords.getD k 1 + 1 else unit 1 (k+1)) * W c (Fin 2) k := by
  split
  · rename_i h12
    have h1 := hw k (by omega)
    have h2 : fewWords.getD k 0 = fewWords.getD k 1 ∧ 0 < fewWords.getD k 1 := by
      interval_cases k <;> decide
    rw [h2.1] at h1
    refine le_trans ?_ (Nat.mul_le_mul_left _ h1)
    rw [Nat.mul_comm]
    exact (Nat.lt_mul_div_succ _ h2.2).le
  · have h1 := h.step.ratio (i := k-12) (by omega)
    rw [show k - (k-12) = 12 by omega] at h1
    have h2 : (1468:ℝ) ≤ W c (Fin 2) 12 := by exact_mod_cast hw 12 (by omega)
    have h3 := unit_ge 1 (k+1)
    have h4 : (4/7:ℝ)^(k+1) = (4/7)^(k-12) * (4/7)^13 := by
      rw [← pow_add]
      congr 1; omega
    have h5 : (1:ℝ) ≤ (4/7)^(k+1) * W c (Fin 2) k := by
      rw [h4]
      have h6 : (1:ℝ) ≤ (4/7)^13 * 1468 := by norm_num
      nlinarith [show (0:ℝ) < (4/7)^13 by positivity]
    have h7 : (10:ℝ)^9 ≤ unit 1 (k+1) * W c (Fin 2) k := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 (by positivity))
      push_cast
      rw [one_mul, mul_assoc]
      linarith
    exact_mod_cast h7

theorem Slow.short {k : ℕ} (h : Slow c k) (hw : Few c) (hk : 4 ≤ k) : tableShort.Valid c k := by
  refine valid_aux h hw hk _ (fun n _ => ?_) ?_
  · split
    · exact Or.inl le_rfl
    · split
      · exact Or.inl (few_ge (by omega) (by omega))
      · exact Or.inr rfl
  · rw [ite_eq_right (by omega)]
    exact last_aux h hw hk

theorem Slow.long {k : ℕ} (h : Slow c k) (hw : Few c) (hk : 9 ≤ k) : tableLong.Valid c k := by
  refine valid_aux h hw (by omega) _ (fun n _ => ?_) ?_
  · split
    · exact Or.inl le_rfl
    · split
      · exact Or.inl (few_ge (by omega) (by omega))
      · exact Or.inr rfl
  · rw [ite_eq_right (by omega)]
    exact last_aux h hw (by omega)

/-- The lower bound after a history, for the program `lost`. -/
theorem lost_le (hK : Known c c₀ K) {T : Table} {k : ℕ} (hT : T.Valid c k) (hs : StepTo c k)
    {Q : ℕ} (hQ : 2 ≤ Q) {h : List (Fin 2)} (hh : h ≠ []) (hg : Good c h) :
    10^9 * W c (Fin 2) k ≤ 10^9 * F c h k + lost T c₀ K Q h * W c (Fin 2) k := by
  obtain ⟨t, l, rfl⟩ : ∃ t l, h = t ++ [l] := ⟨_, _, (List.dropLast_append_getLast hh).symm⟩
  have h1 := firstFee_le_rate (m₀ := Q-2) (sub := 0) hK hs le_rfl (Nat.zero_le _)
  have h2 := lossBound hK hT hQ h1 hg
  have h3 : (t ++ [l]).getD ((t ++ [l]).length - 1) 0 = l := by
    simp [List.getD_eq_getElem?_getD]
  unfold lost
  rwa [h3]

/-! ## The induction -/

theorem good_short (hK : Known c c₀ K) {w : List (Fin 2)} (hw : w.length ≤ 3) : Good c w := by
  rintro s p ⟨h1, h2, -⟩
  have h3 := hK.seq.add_sub_le le_rfl h1
  have := hK.one
  omega

theorem Slow.succ (hK : Known c c₀ 4) (hw : Few c) {Q : ℕ} (hQ : 2 ≤ Q)
    (hok : growthOk c₀ Q = true) {j : ℕ} (hj : 9 ≤ j) (h : Slow c j) : Slow c (j+1) := by
  unfold growthOk at hok
  simp only [decide_eq_true_eq] at hok
  obtain ⟨o1, o2, o3, o4⟩ := hok
  have hg4 : Good c [(0 : Fin 2), 0, 0, 1] := by
    rintro s p ⟨h1, h2, h3⟩
    have h4 := hK.seq.add_sub_le le_rfl h1
    have h5 := hK.one
    simp only [List.length_cons, List.length_nil] at h2
    obtain rfl : p = 1 := by omega
    obtain rfl : s = 0 := by omega
    have := h3 2 (by omega)
    simp at this
  have hx := lost_le hK (h.long hw hj) h.step hQ (h := [0, 0]) (by simp)
    (good_short hK (by simp))
  have hy := lost_le hK (h.long hw hj) h.step hQ (h := [0, 1]) (by simp)
    (good_short hK (by simp))
  have h3 := h.mono (show j - 3 ≤ j by omega)
  have hz := lost_le hK (h3.short hw (by omega)) h3.step hQ (h := [0, 0, 0, 1]) (by simp) hg4
  obtain ⟨x, ex⟩ : ∃ x, x = lost tableLong c₀ 4 Q [0, 0] := ⟨_, rfl⟩
  obtain ⟨y, ey⟩ : ∃ y, y = lost tableLong c₀ 4 Q [0, 1] := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ z, z = lost tableShort c₀ 4 Q [0, 0, 0, 1] := ⟨_, rfl⟩
  rw [← ex] at o1 o2 hx
  rw [← ey] at o1 o3 hy
  rw [← ez] at o3 o4 hz
  -- all words `0 0 . . .` with `0 0` before them are lost
  have hd := F_drop (c := c) (x := [(0 : Fin 2)]) (s := [0]) (p := [0, 0]) (four_bad hK.one 0)
    (k := j) (by simp; omega)
  have hd2 : F c [(0 : Fin 2), 0, 0, 1] (j-3) ≤ F c [(0 : Fin 2), 0, 0] (j-2) := by
    rw [show j - 2 = j - 3 + 1 by omega, F_two]
    exact Nat.le_add_left _ _
  have hd3 : F c [(0 : Fin 2), 0] j + F c [(0 : Fin 2), 0, 0, 1] (j-3) ≤ W c (Fin 2) j := by
    rw [← F_single (0 : Fin 2) j]
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hd
    exact (Nat.add_le_add_left hd2 _).trans hd
  have w1 := W_succ_le_two (c := c) (j-1)
  have w2 := W_succ_le_two (c := c) (j-2)
  have w3 := W_succ_le_two (c := c) (j-3)
  rw [show j - 1 + 1 = j by omega] at w1
  rw [show j - 2 + 1 = j - 1 by omega] at w2
  rw [show j - 3 + 1 = j - 2 by omega] at w3
  have hW := W_eq (c := c) j
  have hy1 : F c [(0 : Fin 2), 1] j ≤ W c (Fin 2) j := F_le_W (by simp) j
  obtain ⟨a, ea⟩ : ∃ a, a = F c [(0 : Fin 2), 0] j := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, b = F c [(0 : Fin 2), 1] j := ⟨_, rfl⟩
  obtain ⟨d, ed⟩ : ∃ d, d = F c [(0 : Fin 2), 0, 0, 1] (j-3) := ⟨_, rfl⟩
  rw [← ea] at hx hd3 hW
  rw [← eb] at hy hy1 hW
  rw [← ed] at hz hd3
  have q1 := Nat.mul_le_mul_right (W c (Fin 2) j) o1
  have q2 := Nat.mul_le_mul_right (W c (Fin 2) j) o2
  have q3 := Nat.mul_le_mul_right (W c (Fin 2) j) o3
  have q4 := Nat.mul_le_mul_right (W c (Fin 2) (j-3)) o4
  have e1 : 25 * W c (Fin 2) j ≤ 192 * W c (Fin 2) (j-3) := by
    have := h.upper (j-1) (by omega) (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    omega
  have e2 : 0 < W c (Fin 2) (j-3) := by
    have h5 := h.step.ratio (i := j) le_rfl
    rw [Nat.sub_self, W_zero hK.seq] at h5
    have h6 : (0:ℝ) < W c (Fin 2) j :=
      pos_of_mul_pos_right (one_pos.trans_le (by exact_mod_cast h5)) (by positivity)
    have h7 : 0 < W c (Fin 2) j := by exact_mod_cast h6
    omega
  -- the words with `0 0 0 1` are more than the share `y`
  have q5 : 10^9 * d + z * W c (Fin 2) (j-3) ≥ 10^9 * W c (Fin 2) (j-3) := hz
  have q6 : y * W c (Fin 2) j < 10^9 * d := by
    have s1 := Nat.mul_le_mul_left y e1
    have s2 := Nat.mul_le_mul_right (W c (Fin 2) (j-3)) o3
    rw [Nat.add_mul] at s2
    have s3 : y * (192 * W c (Fin 2) (j-3)) = 24 * (8 * y * W c (Fin 2) (j-3)) := by ring
    have s4 : y * (25 * W c (Fin 2) j) = 25 * (y * W c (Fin 2) j) := by ring
    rw [Nat.add_mul] at q4
    omega
  have hab : a < b := by
    have : 10^9 * a < 10^9 * b := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk hk2 => ?_, fun k hk hk3 => ?_,
    fun k hk hk4 => ?_⟩
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hk
    · rw [Nat.add_mul] at q1
      omega
    · exact h.step k hk
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hk
    · omega
    · exact h.pair k hk
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hk
    · omega
    · exact h.strict k hk hk2
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hk
    · omega
    · exact h.change k hk hk3
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hk
    · rw [Nat.add_mul] at q4
      omega
    · exact h.upper k hk hk4

theorem slow_nine (hK : Known c c₀ 4) (h4 : ∀ p, 4 < p → 11 < p + c₀ p)
    (hok : baseOk c₀ = true) : Slow c 9 := by
  have h1 : ∀ k ≤ 9, W c (Fin 2) k = low c₀ [0] k := fun k hk => by
    rw [← F_single (0 : Fin 2)]
    exact le_antisymm (le_low hK h4 _ _ (by simp; omega))
      (low_le hK.le (w := []) (good_short hK (by simp)) 0 k)
  have h2 : ∀ (x : Fin 2), ∀ k ≤ 9, F c [0, x] k = low c₀ [0, x] k := fun x k hk =>
    le_antisymm (le_low hK h4 _ _ (by simp; omega))
      (low_le hK.le (w := [0]) (good_short hK (by simp)) x k)
  unfold baseOk at hok
  rw [List.all_eq_true] at hok
  have h3 : ∀ k < 9, _ := fun k hk => of_decide_eq_true (hok k (List.mem_range.mpr hk))
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [h1 k (by omega), h1 (k+1) (by omega)]
    exact (h3 k hk).1
  · rw [h2 0 k (by omega), h1 (k+1) (by omega)]
    exact (h3 k hk).2.1
  · rw [h2 0 k (by omega), h1 (k+1) (by omega)]
    exact (h3 k hk).2.2.1
  · rw [h2 1 k (by omega), h1 (k+1) (by omega)]
    exact (h3 k hk).2.2.2.1
  · rw [h1 k (by omega), h1 (k+1) (by omega)]
    exact (h3 k hk).2.2.2.2

theorem few_of_known (hK : Known c c₀ K) : Few c := by
  have h1 : ∀ p, 1 ≤ p → least 0 1 p ≤ c p := fun p hp => by
    have h2 := hK.seq.add_mul_le le_rfl (p-1)
    rw [show 1 + (p-1) = p by omega, hK.one] at h2
    unfold least
    omega
  have h2 : ∀ n < 13, fewWords.getD n 0 ≤ low (least 0 1) [0] n := by decide +kernel
  intro n hn
  rw [← F_single (0 : Fin 2)]
  exact (h2 n hn).trans (low_le h1 (w := []) (good_short hK (by simp)) 0 n)

/-- **Growth**, for all lengths. -/
theorem slow_all (hK : Known c c₀ 4) (h4 : ∀ p, 4 < p → 11 < p + c₀ p)
    (hbase : baseOk c₀ = true) {Q : ℕ} (hQ : 2 ≤ Q) (hok : growthOk c₀ Q = true) (j : ℕ) :
    Slow c j := by
  have h : ∀ i, Slow c (9+i) := by
    intro i
    induction i with
    | zero => exact slow_nine hK h4 hbase
    | succ i ih => exact ih.succ hK (few_of_known hK) hQ hok (Nat.le_add_right 9 i)
  exact (h j).mono (by omega)

end PowerFree
