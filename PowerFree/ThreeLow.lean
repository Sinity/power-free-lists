module

public import PowerFree.SecondPayer
public import PowerFree.ThreeReturn

@[expose] public section

/-!
# Three letters and exponents up to `5/2`

Let `N = |S| + 1`. If `c N ≥ N + 2`, the first payer cannot always pay for the shortest periods
`N + 1` and `N + 2`. How many of them go to the second payer depends on `c` (`LowClass`). A second
payer has a short current word, and all it takes over costs at most
`(lam + lam ^ 2) * lam ^ (N - N')` times the number of words left, where `N'` belongs to that
current word (`LowSeq.second_le`).
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (suf Fresh)

variable {α β : Type} [Fintype β] [Inhabited β] {c : ℕ → ℕ}

/-! ## The costs of a second payer -/

/-- What a fresh edge with `N' = |S'| + 1` takes over as second payer, if `m N` periods from
`N + 1` on are moved and `m N ≤ 2`. All these words come from the same first payer. -/
theorem LowSeq.second_le (hs : LowSeq c) (hq : Fintype.card β = 3) {m : ℕ → ℕ} (hm : ∀ N, m N ≤ 2)
    {n : ℕ} {v : List α} {t : α} {Ω : Finset (List α)} {u : List α → List α} {z : List α → α}
    {Y Z : List α → List α} {P : List α → ℕ} (hv : Good c v) (hne : Ω.Nonempty)
    (h : ∀ w ∈ Ω, w.length ≤ n ∧ Dec c 3 w (u w) (z w) (Y w) (P w) ∧
      Second c 3 w v t (u w) (z w) (Y w) (Z w) (P w) ∧
      P w ≤ (suf 2 (u w)).length + 1 + m ((suf 2 (u w)).length + 1)) :
    ∃ N r, 3 ≤ N ∧ r < m N ∧ (suf 2 v).length ≤ r + 3 ∧
      (c ((suf 2 v).length+1) + (N - ((suf 2 v).length+1)) + 1 ≤ c N →
        c ((suf 2 v).length+1) ≤ n - (v.length+1) ∧
        ∑ w ∈ Ω, cost c β n w ≤ (197/500 + (197/500)^2) *
          (197/500)^(N - ((suf 2 v).length+1)) *
            W c β (n - (v.length+1) - c ((suf 2 v).length+1))) := by
  have hc := hs.matchSeq
  obtain ⟨N, r, hN3, hr, hv2, hw, hinj⟩ := second_family hs.one hv hne fun w hw => (h w hw).2
  obtain ⟨N', hN'⟩ : ∃ N', N' = (suf 2 v).length + 1 := ⟨_, rfl⟩
  have hmN := hm N
  refine ⟨N, r, hN3, hr, hv2, fun hcN => ?_⟩
  rw [← hN'] at hcN ⊢
  obtain ⟨j, hj⟩ : ∃ j, j = n - (v.length+1) := ⟨_, rfl⟩
  rw [← hj]
  let g : List α → ℕ := fun w => (Y w).length + (P w - (N + 1 + r))
  have hw' : ∀ w ∈ Ω, c N' + (N - N') + 1 + g w ≤ w.length - (v.length+1) ∧ w.length ≤ n := by
    intro w hw'
    obtain ⟨h1, h2, h3, h4⟩ := hw w hw'
    have h5 := hc.add_sub_le (show 1 ≤ N by omega) (show N ≤ P w by omega)
    simp only [g]
    exact ⟨by omega, (h w hw').1⟩
  have hcost : ∀ w ∈ Ω, cost c β n w ≤
      (197/500)^(g w) * ((197/500)^(N - N' + 1) * W c β (j - c N')) := by
    intro w hw''
    obtain ⟨h4, h5⟩ := hw' w hw''
    have h6 := (hs.growthRate hq (β := β)).ratio (k := j - c N')
      (i := w.length - (v.length+1) - c N') (by omega)
    rw [show j - c N' - (w.length - (v.length+1) - c N') = n - w.length by omega] at h6
    have h7 : (197/500 : ℝ)^(w.length - (v.length+1) - c N') ≤ (197/500)^(g w + (N - N' + 1)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    refine (h6.trans (mul_le_mul_of_nonneg_right h7 (by positivity))).trans_eq ?_
    rw [pow_add, mul_assoc]
  have hinj' : Set.InjOn g (Ω : Set (List α)) := by
    intro w h1 w' h2 hg
    obtain ⟨a1, a2, a3, -⟩ := hw w h1
    obtain ⟨b1, b2, b3, -⟩ := hw w' h2
    simp only [g] at hg
    exact hinj h1 h2 (Prod.ext (by simp only; omega) (by simp only; omega))
  have hsum : ∑ w ∈ Ω, (197/500 : ℝ)^(g w) ≤ 1 + 197/500 := by
    rw [← sum_image (f := fun i => (197/500 : ℝ)^i) hinj']
    calc _ ≤ ∑ i ∈ range 2, (197/500 : ℝ)^i :=
          sum_le_sum_of_subset_of_nonneg (fun i hi => by
            obtain ⟨w, h1, rfl⟩ := mem_image.mp hi
            obtain ⟨a1, a2, a3, -⟩ := hw w h1
            simp only [g, mem_range]
            omega) fun _ _ _ => by positivity
      _ = _ := by rw [sum_range_succ, sum_range_one, pow_zero, pow_one]
  constructor
  · obtain ⟨w, h1⟩ := hne
    obtain ⟨h4, h5⟩ := hw' w h1
    omega
  · calc ∑ w ∈ Ω, cost c β n w ≤
          ∑ w ∈ Ω, (197/500 : ℝ)^(g w) * ((197/500)^(N - N' + 1) * W c β (j - c N')) :=
          sum_le_sum hcost
      _ = (∑ w ∈ Ω, (197/500 : ℝ)^(g w)) * ((197/500)^(N - N' + 1) * W c β (j - c N')) := by
          rw [sum_mul]
      _ ≤ (1 + 197/500) * ((197/500)^(N - N' + 1) * W c β (j - c N')) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-! ## Fees and gaps at one edge -/

/-- What an edge takes over from edges with `N + d` or more. -/
def TakesOver (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] (N d k : ℕ) (f : ℝ) : Prop :=
  f ≤ 0 ∨ f ≤ (197/500 + (197/500)^2) * (197/500)^d * W c β (k - c N)

/-- One letter is left after `c N` letters: only one pair fits. -/
theorem LowSeq.crossing_one_le (hs : LowSeq c) {N : ℕ} (hN : 1 ≤ N) :
    crossing c β N (c N + 1) ≤ 1 := by
  have hc := hs.matchSeq
  have h1 : crossingPairs c N (c N + 1) ⊆ {(0, 0)} := by
    rintro ⟨a, i⟩ hx
    have h2 := (mem_filter.mp hx).2
    have h3 := hc.add_sub_le hN (show N ≤ N + 1 + a + i by omega)
    simp only at h2
    simp only [mem_singleton, Prod.mk.injEq]
    omega
  refine (sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => by positivity).trans ?_
  have h2 := hc.add_sub_le hN (show N ≤ N + 1 by omega)
  rw [sum_singleton, W_zero hc, show c N + 1 - (0 + c (N+1+0+0)) = 0 by
    simp only [Nat.add_zero]; omega, W_zero hc]
  norm_num

/-- The gap for `c N = N + 2` with the numbers put in: `u = 0`, or `u = 1` if `c p ≥ p + 2` for
`p ≥ 4`. -/
theorem LowSeq.gap_return_one_of (hs : LowSeq c) (hq : Fintype.card β = 3) {u l3 : ℕ}
    (hu : ∀ p, 4 ≤ p → p + 1 + u ≤ c p) {S : List β} {o : β} (hS : Good c S) (ho : o ∉ S)
    (hL : 2 ≤ S.length) (hN : c (S.length+1) = S.length + 3)
    (hl3 : l3 + 2 ≤ c 3 ∨ S.length = 3 ∧ l3 + 1 ≤ c 3) {g : ℝ}
    (hg : u = 0 ∧ l3 = 2 ∧ g = 89/100 ∨ u = 1 ∧ l3 = 2 ∧ g = 1 ∨ u = 1 ∧ l3 = 3 ∧ g = 109/100)
    {k d m : ℕ} (hk : c (S.length+1) ≤ k) (hd : 1 ≤ d) {f : ℝ}
    (hf : TakesOver c β (S.length+1) d k f)
    (hfee : firstFee c β m (S.length+1) k + f ≤ g * W c β (k - c (S.length+1))) :
    (F c (o :: S ++ [o]) k : ℝ) + (f + firstFee c β m (S.length+1) k) ≤ F c (S ++ [o]) k := by
  have hW : (0:ℝ) ≤ W c β (k - c (S.length+1)) := by positivity
  by_cases hk1 : k = c (S.length+1) + 1
  · -- one letter is left
    have h1 : firstFee c β m (S.length+1) k ≤ 1 :=
      (firstFee_le m (S.length+1) k).trans (by rw [hk1]; exact hs.crossing_one_le (by omega))
    have h2 : (W c β (k - c (S.length+1)) : ℝ) = 3 := by
      rw [hk1, Nat.add_sub_cancel_left, (hs.first (β := β) hq).1]
      rfl
    have h3 : f ≤ 65/100 := by
      rcases hf with hf | hf
      · linarith
      · have h4 : (197/500 : ℝ)^d ≤ (197/500)^1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
        rw [h2] at hf
        norm_num at h4 hf ⊢
        linarith
    have h4 : ∀ n, k - c (S.length+1) = n + 1 →
        (doubled c β n : ℝ) ≤ 753/2000 * W c β (k - c (S.length+1)) := fun n hn => by
      rw [hn, ← F_pair (default : β)]
      exact hs.F_pair_le hq _ _ n
    rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have h5 := hs.gap_return_one hq hu hS ho hL hN hl3 (K := 1951/10000) (by norm_num)
        (by norm_num) hk (by norm_num) h4 (H := 3/10) (by norm_num [longRate]) (by norm_num)
      rw [h2] at h5
      norm_num [longRate] at h5 ⊢
      linarith
    · have h5 := hs.gap_return_one hq hu hS ho hL hN hl3 (K := 1951/10000) (by norm_num)
        (by norm_num) hk (by norm_num) h4 (H := 3/10) (by norm_num [longRate]) (by norm_num)
      rw [h2] at h5
      norm_num [longRate] at h5 ⊢
      linarith
    · have h5 := hs.gap_return_one hq hu hS ho hL hN hl3 (K := 1951/10000) (by norm_num)
        (by norm_num) hk (by norm_num) h4 (H := 3/10) (by norm_num [longRate]) (by norm_num)
      rw [h2] at h5
      norm_num [longRate] at h5 ⊢
      linarith
  · have h4 : ∀ n, k - c (S.length+1) = n + 1 →
        (doubled c β n : ℝ) ≤ 117/400 * W c β (k - c (S.length+1)) := fun n hn => by
      rw [hn]
      exact (hs.growth hq n).2.2 (by omega)
    have h5 : (F c (o :: S ++ [o]) k : ℝ) + g * W c β (k - c (S.length+1)) ≤
        F c (S ++ [o]) k := by
      rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hW))
          (hs.gap_return_one hq hu hS ho hL hN hl3 (K := 1951/10000) (by norm_num)
            (by norm_num) hk (by norm_num) h4 (H := 391/1000) (by norm_num [longRate])
            (by norm_num))
        norm_num [longRate]
      · refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hW))
          (hs.gap_return_one hq hu hS ho hL hN hl3 (K := 171/1000) (by norm_num)
            (by norm_num) hk (by norm_num) h4 (H := 457/1000) (by norm_num [longRate])
            (by norm_num))
        norm_num [longRate]
      · refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hW))
          (hs.gap_return_one hq hu hS ho hL hN hl3 (K := 769/10000) (by norm_num)
            (by norm_num) hk (by norm_num) h4 (H := 551/1000) (by norm_num [longRate])
            (by norm_num))
        norm_num [longRate]
    linarith

/-! ## Sums of weights for the fees -/

theorem LowSeq.weight_zero (hs : LowSeq c) : ∑ x ∈ {(0, 0)}, pairWeight c β x = 1 := by
  rw [sum_singleton]
  simp [pairWeight, W_zero hs.matchSeq]

theorem LowSeq.weight_one (hs : LowSeq c) (hq : Fintype.card β = 3) :
    ∑ x ∈ {(1, 0), (0, 1)}, pairWeight c β x = 859708/1000000 := by
  rw [sum_insert (by simp), sum_singleton]
  simp only [pairWeight, W_zero hs.matchSeq, (hs.first (β := β) hq).1]
  norm_num

theorem LowSeq.weight_two (hs : LowSeq c) (hq : Fintype.card β = 3) :
    ∑ x ∈ {(2, 0), (1, 1), (0, 2)}, pairWeight c β x ≤ 53152/100000 := by
  have w2 : (W c β 2 : ℝ) ≤ 8 := by simpa using hs.W_two_add_le (β := β) hq 0
  rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]
  simp only [pairWeight, W_zero hs.matchSeq, (hs.first (β := β) hq).1]
  norm_num
  linarith

/-- The fee without moved words, if `c` grows by one more from the pairs with `a + i ≥ s` on. -/
theorem LowSeq.firstFee_all_le (hs : LowSeq c) (hq : Fintype.card β = 3) {N k s : ℕ}
    (hN : 1 ≤ N) (hk : c N ≤ k) (hj : ∀ n, s ≤ n → c N + (1 + n) + 1 ≤ c (N+1+n)) {g : ℝ}
    (hg : s = 0 ∧ g = 462/1000 ∨ s = 1 ∧ g = 701/1000 ∨ s = 2 ∧ g = 9059/10000 ∨
      s = 3 ∧ g = 10328/10000) : firstFee c β 0 N k ≤ g * W c β (k - c N) := by
  have hW : (0:ℝ) ≤ W c β (k - c N) := by positivity
  have h0 := hs.weight_zero (β := β)
  have h1 := hs.weight_one (β := β) hq
  have h2 := hs.weight_two (β := β) hq
  have key : ∀ (E : Finset (ℕ × ℕ)) (b : ℝ),
      (∀ x : ℕ × ℕ, 0 ≤ x.1 + x.2 → x.1 + x.2 < s → x ∈ E) → ∑ x ∈ E, pairWeight c β x ≤ b →
      197/500 * ((197/500) * (29744/10000) + (1 - 197/500) * b) ≤ g →
      firstFee c β 0 N k ≤ g * W c β (k - c N) := by
    intro E b hE hb hbg
    refine (hs.fee_le hq hN hk hj ∅ E (by simp) hE (a := 0) (by simp) hb).trans
      (mul_le_mul_of_nonneg_right ?_ hW)
    rwa [sub_zero, pow_one]
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key ∅ 0 (fun x _ hx => absurd hx (Nat.not_lt_zero _)) (by simp) (by norm_num)
  · refine key {(0, 0)} 1 ?_ h0.le (by norm_num)
    rintro ⟨a, i⟩ - hx
    simp only [mem_singleton, Prod.mk.injEq] at hx ⊢
    omega
  · refine key ({(0, 0)} ∪ {(1, 0), (0, 1)}) (1 + 859708/1000000) ?_ ?_ (by norm_num)
    · rintro ⟨a, i⟩ - hx
      simp only [mem_union, mem_insert, mem_singleton, Prod.mk.injEq] at hx ⊢
      omega
    · rw [sum_union (by simp), h0, h1]
  · refine key ({(0, 0)} ∪ {(1, 0), (0, 1)} ∪ {(2, 0), (1, 1), (0, 2)})
      (1 + 859708/1000000 + 53152/100000) ?_ ?_ (by norm_num)
    · rintro ⟨a, i⟩ - hx
      simp only [mem_union, mem_insert, mem_singleton, Prod.mk.injEq] at hx ⊢
      omega
    · rw [sum_union (by simp), sum_union (by simp), h0, h1]
      linarith

/-- The fee if one period is moved. -/
theorem LowSeq.firstFee_one_le (hs : LowSeq c) (hq : Fintype.card β = 3) {N k : ℕ}
    (hN : 1 ≤ N) (hk : c N ≤ k) : firstFee c β 1 N k ≤ 778/1000 * W c β (k - c N) := by
  refine (hs.fee_le hq hN hk (m := 1) (s := 1) (j := 0) (fun n _ => ?_) {(0, 0)} ∅ (by simp)
    (fun x h1 h2 => by omega) hs.weight_zero.ge (b := 0) (by simp)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have := hs.matchSeq.add_sub_le hN (show N ≤ N + 1 + n by omega)
  omega

/-- The fee if one period is moved and `c` grows by one more from three steps on. -/
theorem LowSeq.firstFee_one_le' (hs : LowSeq c) (hq : Fintype.card β = 3) {N k : ℕ}
    (hN : 1 ≤ N) (hk : c N ≤ k) (h3 : c N + 4 ≤ c (N+3)) :
    firstFee c β 1 N k ≤ 512/1000 * W c β (k - c N) := by
  refine (hs.fee_le hq hN hk (m := 1) (s := 2) (j := 1) (fun n hn => ?_) {(0, 0)}
    {(1, 0), (0, 1)} (by simp) (fun x h1 h2 => ?_) hs.weight_zero.ge
    (hs.weight_one hq).le).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · have := hs.matchSeq.add_sub_le (show 1 ≤ N + 3 by omega) (show N + 3 ≤ N + 1 + n by omega)
    omega
  · obtain ⟨a, i⟩ := x
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h1 h2 ⊢
    omega

/-- The fee if two periods are moved. -/
theorem LowSeq.firstFee_two_le (hs : LowSeq c) (hq : Fintype.card β = 3) {N k : ℕ}
    (hN : 1 ≤ N) (hk : c N ≤ k) : firstFee c β 2 N k ≤ 44/100 * W c β (k - c N) := by
  have h1 : ∑ x ∈ {(0, 0)} ∪ {(1, 0), (0, 1)}, pairWeight c β x = 1 + 859708/1000000 := by
    rw [sum_union (by simp), hs.weight_zero, hs.weight_one hq]
  refine (hs.fee_le hq hN hk (m := 2) (s := 2) (j := 0) (fun n _ => ?_)
    ({(0, 0)} ∪ {(1, 0), (0, 1)}) ∅ (fun x hx => ?_) (fun x h1 h2 => by omega) h1.ge (b := 0)
    (by simp)).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · have := hs.matchSeq.add_sub_le hN (show N ≤ N + 1 + n by omega)
    omega
  · simp only [mem_union, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num

/-! ## The three classes of match sequences -/

/-- The match sequences for exponents up to `5/2` are of three kinds. The function `m` says how many
periods from `N + 1` on the second payer takes over. -/
inductive LowClass (c : ℕ → ℕ) (m : ℕ → ℕ) : Prop
  | low (h3 : c 3 = 4) (h4 : c 4 = 5) (h8 : c 8 ≤ 10) (hm : ∀ N, m N = min 2 (c N - N - 1))
  | middle (h3 : c 3 = 4) (h4 : c 4 = 6) (h6 : c 6 ≤ 8) (h8 : 11 ≤ c 8)
      (hm : ∀ N, m N = if N + 3 ≤ c N then 2 else 0)
  | high (h3 : c 3 = 5) (h4 : c 4 = 6) (hstep : ∀ N, 1 ≤ N → c N + 4 ≤ c (N+3))
      (hm : ∀ N, m N = if N + 3 ≤ c N then 1 else 0)

theorem LowClass.le_two {m : ℕ → ℕ} (h : LowClass c m) (N : ℕ) : m N ≤ 2 := by
  cases h with
  | low _ _ _ hm => rw [hm]; exact min_le_left _ _
  | middle _ _ _ _ hm => rw [hm]; split <;> omega
  | high _ _ _ hm => rw [hm]; split <;> omega

/-- The first payer is far from the second: `N` belongs to the first and `N'` to the second. -/
theorem LowClass.second {m : ℕ → ℕ} (h : LowClass c m) (hs : LowSeq c) {N N' r : ℕ} (hN : 3 ≤ N)
    (hr : r < m N) (hN' : 3 ≤ N') (hr' : N' ≤ r + 4) :
    N' < N ∧ c N' + (N - N') + 1 ≤ c N ∧ c N' ≤ N' + 2 ∧
      (c N' = N' + 2 → (c 3 = 5 → N' ≤ 4 ∧ 5 ≤ N) ∧ (c 3 = 4 → N' ≤ 5 ∧ 7 ≤ N)) := by
  have hc := hs.matchSeq
  have hmono : ∀ a b, 1 ≤ a → a ≤ b → c a + (b - a) ≤ c b := fun a b h1 h2 => hc.add_sub_le h1 h2
  have hN5 : N' = 3 ∨ N' = 4 ∨ N' = 5 := by
    have := h.le_two N
    omega
  cases h with
  | low h3 h4 h8 hm =>
    rw [hm] at hr
    have g5 := hmono 5 8 (by omega) (by omega)
    have g8 := fun h : N ≤ 8 => hmono N 8 (by omega) h
    have g3 : N ≠ 3 := by rintro rfl; omega
    have g4 : N ≠ 4 := by rintro rfl; omega
    have g9 := hmono 4 5 (by omega) (by omega)
    rcases hN5 with rfl | rfl | rfl
    · omega
    · omega
    · have : 9 ≤ N := by
        by_contra hn
        have := g8 (by omega)
        omega
      omega
  | middle h3 h4 h6 h8 hm =>
    rw [hm] at hr
    have g0 : N + 3 ≤ c N := by
      by_contra hn
      rw [ite_eq_right hn] at hr
      omega
    have g5 := hmono 5 6 (by omega) (by omega)
    have g6 : 7 ≤ N := by
      by_contra hn
      have := hmono N 6 (by omega) (by omega)
      omega
    rcases hN5 with rfl | rfl | rfl <;> omega
  | high h3 h4 hstep hm =>
    rw [hm] at hr
    have g0 : N + 3 ≤ c N ∧ r = 0 := by
      split at hr <;> omega
    have g4 : 5 ≤ N := by
      by_contra hn
      have := hmono N 4 (by omega) (by omega)
      omega
    rcases hN5 with rfl | rfl | rfl <;> omega

/-- The gap for the letter that returns covers the first payer's fee and what the edge takes
over as second payer, if `c N ≥ N + 2`. -/
theorem LowClass.gap_return {m : ℕ → ℕ} (h : LowClass c m) (hs : LowSeq c)
    (hq : Fintype.card β = 3) (hhalf : ∀ p, 1 ≤ p → 2 * c p ≤ 3 * p + 1) {S : List β} {o : β}
    (hS : Good c S) (ho : o ∉ S) (hL : 2 ≤ S.length) (hN : S.length + 3 ≤ c (S.length+1)) {k : ℕ}
    (hk : c (S.length+1) ≤ k) {f : ℝ}
    (hf : f ≤ 0 ∨ c (S.length+1) = S.length + 3 ∧ ∃ d, 1 ≤ d ∧
      (c 3 = 5 → S.length ≤ 3 ∧ 4 ≤ S.length + d) ∧ (c 3 = 4 → S.length ≤ 4 ∧ 6 ≤ S.length + d) ∧
      f ≤ (197/500 + (197/500)^2) * (197/500)^d * W c β (k - c (S.length+1))) :
    (F c (o :: S ++ [o]) k : ℝ) + (f + firstFee c β (m (S.length+1)) (S.length+1) k) ≤
      F c (S ++ [o]) k := by
  have hc := hs.matchSeq
  have hW : (0:ℝ) ≤ W c β (k - c (S.length+1)) := by positivity
  have hmono : ∀ a b, 1 ≤ a → a ≤ b → c a + (b - a) ≤ c b := fun a b h1 h2 => hc.add_sub_le h1 h2
  have hh := hhalf (S.length+1) (by omega)
  -- a bound for what is taken over
  have htake : ∀ e : ℕ, (∀ d, (c 3 = 5 → S.length ≤ 3 ∧ 4 ≤ S.length + d) →
      (c 3 = 4 → S.length ≤ 4 ∧ 6 ≤ S.length + d) → e ≤ d) →
      f ≤ (197/500 + (197/500)^2) * (197/500)^e * W c β (k - c (S.length+1)) := by
    intro e he
    rcases hf with hf | ⟨-, d, -, h1, h2, h3⟩
    · exact hf.trans (by positivity)
    · refine h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (he d h1 h2)) (by norm_num)) hW)
  have htake' : TakesOver c β (S.length+1) 1 k f := by
    rcases hf with hf | ⟨-, d, hd, h1, h2, h3⟩
    · exact Or.inl hf
    · exact Or.inr (h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd) (by norm_num)) hW))
  rcases Nat.lt_or_ge (S.length + 3) (c (S.length+1)) with hN2 | hN1
  · -- `c N ≥ N + 3`: nothing is taken over
    have hf0 : f ≤ 0 := hf.resolve_right fun h => by omega
    obtain ⟨i, hi⟩ : ∃ i, c (S.length+1) = S.length + 2 + i := ⟨c (S.length+1) - S.length - 2,
      by omega⟩
    have key : ∀ K g : ℝ, (K = 753/2000 ∨ K = (197/500)^2 ∧ ∀ p, 3 ≤ p → p + 2 ≤ c p) →
        firstFee c β (m (S.length+1)) (S.length+1) k ≤ g * W c β (k - c (S.length+1)) →
        g ≤ 83/100 - K → (F c (o :: S ++ [o]) k : ℝ) +
          (f + firstFee c β (m (S.length+1)) (S.length+1) k) ≤ F c (S ++ [o]) k := by
      intro K g hK h1 h2
      have h3 := hs.gap_return_two hq hS ho hi (by omega) (by omega) (by omega) hk hK
      have h4 := mul_le_mul_of_nonneg_right h2 hW
      linarith
    cases h with
    | low h3 h4 h8 hm =>
      refine key (753/2000) (44/100) (Or.inl rfl) ?_ (by norm_num)
      rw [hm, show min 2 (c (S.length+1) - (S.length+1) - 1) = 2 by omega]
      exact hs.firstFee_two_le hq (by omega) hk
    | middle h3 h4 h6 h8 hm =>
      refine key (753/2000) (44/100) (Or.inl rfl) ?_ (by norm_num)
      rw [hm, ite_eq_left (by omega)]
      exact hs.firstFee_two_le hq (by omega) hk
    | high h3 h4 hstep hm =>
      refine key ((197/500)^2) (512/1000) (Or.inr ⟨rfl, fun p hp => ?_⟩) ?_ (by norm_num)
      · have := hmono 3 p (by omega) hp
        omega
      · rw [hm, ite_eq_left (by omega)]
        exact hs.firstFee_one_le' hq (by omega) hk (hstep _ (by omega))
  · -- `c N = N + 2`
    have hN' : c (S.length+1) = S.length + 3 := by omega
    cases h with
    | low h3 h4 h8 hm =>
      have g1 : S.length ≠ 2 := fun h => by simp only [h, Nat.reduceAdd] at hN'; omega
      have g2 : S.length ≠ 3 := fun h => by simp only [h, Nat.reduceAdd] at hN'; omega
      refine hs.gap_return_one_of hq (u := 0) (l3 := 2) (fun p hp => ?_) hS ho hL hN'
        (Or.inl (by omega)) (Or.inl ⟨rfl, rfl, rfl⟩) hk le_rfl htake' ?_
      · have := hmono 4 p (by omega) hp
        omega
      · have h5 := htake 2 fun d _ h6 => by have := h6 h3; omega
        rw [hm, show min 2 (c (S.length+1) - (S.length+1) - 1) = 1 by omega]
        have h6 := hs.firstFee_one_le (β := β) hq (show 1 ≤ S.length + 1 by omega) hk
        norm_num at h5 h6 ⊢
        linarith
    | middle h3 h4 h6 h8 hm =>
      have g1 : S.length ≠ 2 := fun h => by simp only [h, Nat.reduceAdd] at hN'; omega
      have g7 : S.length ≤ 6 := by
        by_contra hn
        have := hmono 8 (S.length+1) (by omega) (by omega)
        omega
      have hu : ∀ p, 4 ≤ p → p + 1 + 1 ≤ c p := fun p hp => by
        have := hmono 4 p (by omega) hp
        omega
      have h9 := fun n (h : 8 ≤ S.length + 1 + 1 + n) => hmono 8 (S.length+1+1+n) (by omega) h
      rw [hm, ite_eq_right (by omega)]
      rcases Nat.lt_or_ge 3 S.length with h10 | h10
      · refine hs.gap_return_one_of hq (u := 1) (l3 := 2) hu hS ho hL hN'
          (Or.inl (by omega)) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hk le_rfl htake' ?_
        rcases Nat.lt_or_ge 4 S.length with h11 | h11
        · have h5 : f ≤ 0 := hf.resolve_right fun ⟨_, d, _, _, h7, _⟩ => by
            have := h7 h3
            omega
          have h6 := hs.firstFee_all_le (β := β) hq (show 1 ≤ S.length + 1 by omega) hk (s := 1)
            (fun n hn => by have := h9 n (by omega); omega) (Or.inr (Or.inl ⟨rfl, rfl⟩))
          linarith
        · have h5 := htake 2 fun d _ h6 => by have := h6 h3; omega
          have h6 := hs.firstFee_all_le (β := β) hq (show 1 ≤ S.length + 1 by omega) hk (s := 2)
            (fun n hn => by have := h9 n (by omega); omega)
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          norm_num at h5 h6 ⊢
          linarith
      · refine hs.gap_return_one_of hq (u := 1) (l3 := 3) hu hS ho hL hN'
          (Or.inr ⟨by omega, by omega⟩) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hk le_rfl htake' ?_
        have h5 := htake 3 fun d _ h6 => by have := h6 h3; omega
        have h6 := hs.firstFee_all_le (β := β) hq (show 1 ≤ S.length + 1 by omega) hk (s := 3)
          (fun n hn => by have := h9 n (by omega); omega)
          (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        norm_num at h5 h6 ⊢
        linarith
    | high h3 h4 hstep hm =>
      have g6 : c 3 + 4 ≤ c 6 := hstep 3 (by omega)
      have hu : ∀ p, 4 ≤ p → p + 1 + 1 ≤ c p := fun p hp => by
        have := hmono 4 p (by omega) hp
        omega
      have h9 := fun n (h : 6 ≤ S.length + 1 + 1 + n) => hmono 6 (S.length+1+1+n) (by omega) h
      have g7 : S.length ≤ 4 := by
        by_contra hn
        have := hmono 6 (S.length+1) (by omega) (by omega)
        omega
      rw [hm, ite_eq_right (by omega)]
      refine hs.gap_return_one_of hq (u := 1) (l3 := 3) hu hS ho hL hN' (Or.inl (by omega))
        (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hk le_rfl htake' ?_
      rcases Nat.lt_or_ge 2 S.length with h10 | h10
      · have h5 := htake 1 fun d h6 _ => by have := h6 h3; omega
        have h6 := hs.firstFee_all_le (β := β) hq (show 1 ≤ S.length + 1 by omega) hk (s := 1)
          (fun n hn => by have := h9 n (by omega); omega) (Or.inr (Or.inl ⟨rfl, rfl⟩))
        norm_num at h5 h6 ⊢
        linarith
      · have h5 := htake 2 fun d h6 _ => by have := h6 h3; omega
        have h6 := hs.firstFee_all_le (β := β) hq (show 1 ≤ S.length + 1 by omega) hk (s := 2)
          (fun n hn => by have := h9 n (by omega); omega)
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        norm_num at h5 h6 ⊢
        linarith

/-! ## The theorem for three letters -/

theorem treeBound_low {m : ℕ → ℕ} (hs : LowSeq c) (h : LowClass c m) (hq : Fintype.card β = 3)
    (hhalf : ∀ p, 1 ≤ p → 2 * c p ≤ 3 * p + 1) : TreeBound c β α := by
  have hc := hs.matchSeq
  have h3 : c 3 = 4 ∨ c 3 = 5 ∧ (∀ p, 4 ≤ p → p + 2 ≤ c p) ∧ ∀ p, 6 ≤ p → p + 3 ≤ c p := by
    cases h with
    | low h3 => exact Or.inl h3
    | middle h3 => exact Or.inl h3
    | high h3 h4 hstep =>
      refine Or.inr ⟨h3, fun p hp => ?_, fun p hp => ?_⟩
      · have := hc.add_sub_le (show 1 ≤ 4 by omega) hp
        omega
      · have := hc.add_sub_le (show 1 ≤ 6 by omega) hp
        have : c 3 + 4 ≤ c 6 := hstep 3 (by omega)
        omega
  refine treeBound_of_pays hc (hs.oldLe hq h3) (by omega) (fun u => m ((suf 2 u).length + 1))
    fun {n u₀ a} Ω u z Y Z P hu hf hΩ => ?_
  obtain ⟨L, hL⟩ : ∃ L, L = (suf 2 u₀).length := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = n - (u₀.length+1) := ⟨_, rfl⟩
  obtain ⟨f, hf'⟩ : ∃ f, f = ∑ w ∈ Ω, cost c β n w := ⟨_, rfl⟩
  simp only [hq, Nat.reduceSub] at hΩ
  have hL2 : 2 ≤ L := by
    rw [hq] at hf
    obtain ⟨-, -, -, -, g, -, -⟩ := hf.split (by omega)
    have := List.toFinset_card_le (suf 2 u₀)
    simp only [Nat.reduceSub] at g
    omega
  have hcL := hc.lt (show 1 ≤ L + 1 by omega)
  -- what the edge takes over
  have htake : f ≤ 0 ∨ ∃ N, L + 1 < N ∧ c (L+1) + (N - (L+1)) + 1 ≤ c N ∧ c (L+1) ≤ L + 3 ∧
      (c (L+1) = L + 3 → (c 3 = 5 → L + 1 ≤ 4 ∧ 5 ≤ N) ∧ (c 3 = 4 → L + 1 ≤ 5 ∧ 7 ≤ N)) ∧
      c (L+1) ≤ j ∧
      f ≤ (197/500 + (197/500)^2) * (197/500)^(N - (L+1)) * W c β (j - c (L+1)) := by
    rcases Ω.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl (by rw [hf', sum_empty])
    · obtain ⟨N, r, a1, a2, a3, a4⟩ := hs.second_le hq h.le_two hu hne hΩ
      rw [← hL] at a3
      rw [← hL, ← hj, ← hf'] at a4
      obtain ⟨b1, b2, b3, b4⟩ := h.second hs a1 a2 (show 3 ≤ L + 1 by omega) (by omega)
      obtain ⟨d1, d2⟩ := a4 b2
      exact Or.inr ⟨N, b1, b2, b3, b4, d1, d2⟩
  have habs : Absorbed c β (L+1) j f := by
    rcases htake with h1 | ⟨N, b1, b2, -, -, d1, d2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨d1, N, b1, b2, d2.trans ?_⟩
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  have hfirst := firstFee_le (c := c) (β := β) (m (L+1)) (L+1) j
  have hgoal : Pays c β u₀ j (f + firstFee c β (m (L+1)) (L+1) j) := by
    refine pays_of_gaps (by omega) hu hf (fun S y o hSl hS ho hy => ?_)
      fun e o hS ho hcard _ => ?_
    · simp only [hq, Nat.reduceSub, ← hL] at hSl
      have h1 := hs.gap_old hq h3 hS ho hy (k := j) (f := f) (by rwa [hSl])
      rw [hSl] at h1
      linarith
    · simp only [hq, Nat.reduceSub] at hS ho hcard ⊢
      have hSl : ((suf 2 u₀).map e).length = L := by rw [List.length_map, hL]
      rcases Nat.lt_or_ge (L + 2) (c (L+1)) with hN | hN
      · rcases Nat.lt_or_ge j (c (L+1)) with hk | hk
        · rw [crossing_eq_zero hc (by omega) hk.le] at hfirst
          have h1 := htake.resolve_right fun ⟨_, _, _, _, _, h2, _⟩ => by omega
          have h2 : (F c (e o :: (suf 2 u₀).map e ++ [e o]) j : ℝ) ≤
              F c ((suf 2 u₀).map e ++ [e o]) j := by
            exact_mod_cast F_append [e o] ((suf 2 u₀).map e ++ [e o]) j
          linarith
        · have h1 := h.gap_return hs hq hhalf hS ho (by omega) (by rw [hSl]; omega)
            (by rwa [hSl]) (k := j) (f := f) (by
              rw [hSl]
              rcases htake with h1 | ⟨N, b1, b2, b3, b4, d1, d2⟩
              · exact Or.inl h1
              · obtain ⟨b5, b6⟩ := b4 (by omega)
                refine Or.inr ⟨by omega, N - (L+1), by omega, fun h => ?_, fun h => ?_, d2⟩
                · have := b5 h
                  omega
                · have := b6 h
                  omega)
          rwa [hSl] at h1
      · have h1 := hs.gap_return_zero hq hS ho (k := j) (f := f) (by rw [hSl]; omega)
          (by rwa [hSl])
        rw [hSl] at h1
        linarith
  simpa only [hq, Nat.reduceSub, hL, hj, hf'] using hgoal

/-- Exponents give almost additive match sequences. For three letters, `c 1 = 2` and `c 2 = 3` are
all that is needed besides. -/
structure AlmostAdd (c : ℕ → ℕ) : Prop where
  one : c 1 = 2
  two : c 2 = 3
  le_add : ∀ p q, 1 ≤ p → 1 ≤ q → c (p+q) ≤ c p + c q
  add_le : ∀ p q, 1 ≤ p → 1 ≤ q → c p + c q ≤ c (p+q) + 1

theorem AlmostAdd.lowSeq (h : AlmostAdd c) : LowSeq c := ⟨h.one, h.two, fun p hp => by
  have h1 := h.one
  have h2 := h.add_le p 1 hp le_rfl
  omega⟩

theorem AlmostAdd.treeBound (h : AlmostAdd c) (hq : Fintype.card β = 3) : TreeBound c β α := by
  have hs := h.lowSeq
  obtain ⟨h1, h2, hle, hge⟩ := h
  have a1 := hle 2 1 (by omega) (by omega)
  have a2 := hge 2 1 (by omega) (by omega)
  have a3 := hle 2 2 (by omega) (by omega)
  have a4 := hge 2 2 (by omega) (by omega)
  have a5 := hs.step 3 (by omega)
  norm_num at a1 a2 a3 a4 a5
  have hhalf : ∀ p, 1 ≤ p → 2 * c p ≤ 3 * p + 1 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp
      rcases (by omega : p = 1 ∨ p = 2 ∨ 3 ≤ p) with rfl | rfl | h3
      · omega
      · omega
      · have b1 := ih (p-2) (by omega) (by omega)
        have b2 := hle (p-2) 2 (by omega) (by omega)
        rw [show p - 2 + 2 = p by omega] at b2
        omega
  by_cases h3 : c 3 = 5
  · exact treeBound_low hs (.high h3 (by omega) (fun N hN => by
      have := hge N 3 hN (by omega)
      omega) fun _ => rfl) hq hhalf
  · by_cases h4 : c 4 = 5
    · have b1 := hle 4 4 (by omega) (by omega)
      norm_num at b1
      exact treeBound_low hs (.low (by omega) h4 (by omega) fun _ => rfl) hq hhalf
    · have b1 := hge 4 4 (by omega) (by omega)
      have b2 := hle 3 3 (by omega) (by omega)
      norm_num at b1 b2
      exact treeBound_low hs (.middle (by omega) (by omega) (by omega) (by omega) fun _ => rfl)
        hq hhalf

/-- The exponents above 2 and up to `5/2`. -/
theorem almostAdd_ceil {a : ℝ} (h1 : 1 < a) (h2 : a ≤ 3/2) : AlmostAdd (fun p => ⌈a*p⌉₊) := by
  have h0 : ∀ p : ℕ, 0 ≤ a * p := fun p => mul_nonneg (by linarith) (Nat.cast_nonneg p)
  refine ⟨?_, ?_, fun p q _ _ => ?_, fun p q _ _ => ?_⟩
  · rw [Nat.ceil_eq_iff (by omega)]
    norm_num
    constructor <;> linarith
  · rw [Nat.ceil_eq_iff (by omega)]
    norm_num
    constructor <;> linarith
  · rw [Nat.cast_add, mul_add]
    exact Nat.ceil_add_le _ _
  · have b1 := Nat.ceil_lt_add_one (h0 p)
    have b2 := Nat.ceil_lt_add_one (h0 q)
    have b3 := Nat.le_ceil (a*p + a*q)
    have b4 : ((⌈a*p⌉₊ + ⌈a*q⌉₊ : ℕ) : ℝ) < ((⌈a*p + a*q⌉₊ + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    rw [Nat.cast_add, mul_add]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast b4)

theorem treeBound_ceil_low {a : ℝ} (h1 : 1 < a) (h2 : a ≤ 3/2) (hq : Fintype.card β = 3) :
    TreeBound (fun p => ⌈a*p⌉₊) β α :=
  (almostAdd_ceil h1 h2).treeBound hq

/-- The exponents `β⁺` from `2⁺` on, for `β < 5/2`. -/
theorem almostAdd_floor {a : ℝ} (h1 : 1 ≤ a) (h2 : a < 3/2) :
    AlmostAdd (fun p => ⌊a*p⌋₊ + 1) := by
  have h0 : ∀ p : ℕ, 0 ≤ a * p := fun p => mul_nonneg (by linarith) (Nat.cast_nonneg p)
  refine ⟨?_, ?_, fun p q _ _ => ?_, fun p q _ _ => ?_⟩
  · have : ⌊a*(1:ℕ)⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (h0 1)]
      norm_num
      constructor <;> linarith
    exact congrArg (· + 1) this
  · have : ⌊a*(2:ℕ)⌋₊ = 2 := by
      rw [Nat.floor_eq_iff (h0 2)]
      norm_num
      constructor <;> linarith
    exact congrArg (· + 1) this
  · have b1 := Nat.lt_floor_add_one (a*p)
    have b2 := Nat.lt_floor_add_one (a*q)
    have b3 := Nat.floor_le (h0 (p+q))
    rw [Nat.cast_add, mul_add] at b3
    have b4 : ((⌊a*((p:ℝ)+q)⌋₊ : ℕ) : ℝ) < ((⌊a*p⌋₊ + ⌊a*q⌋₊ + 2 : ℕ) : ℝ) := by
      push_cast
      rw [mul_add]
      linarith
    have b5 : ⌊a*((p:ℝ)+q)⌋₊ < ⌊a*p⌋₊ + ⌊a*q⌋₊ + 2 := by exact_mod_cast b4
    rw [Nat.cast_add]
    omega
  · have b1 : ⌊a*p⌋₊ + ⌊a*q⌋₊ ≤ ⌊a*((p+q : ℕ) : ℝ)⌋₊ := by
      apply Nat.le_floor
      push_cast
      rw [mul_add]
      exact add_le_add (Nat.floor_le (h0 p)) (Nat.floor_le (h0 q))
    omega

theorem treeBound_floor_low {a : ℝ} (h1 : 1 ≤ a) (h2 : a < 3/2) (hq : Fintype.card β = 3) :
    TreeBound (fun p => ⌊a*p⌋₊ + 1) β α :=
  (almostAdd_floor h1 h2).treeBound hq

end PowerFree
