module

public import PowerFree.Long
public import PowerFree.SecondPayer
public import PowerFree.Slope

@[expose] public section

/-!
# Three letters and exponents from `5/2` to `3`, continued

If `c N = 2 N` for `N = |S| + 1`, the word that repeats `S o` ends where the next letter is `o`. For
`N ≥ 5` the shortest periods go to the second payer (`highMoved`): period `N + 1` for `N ≤ 7`, and
three periods from `N = 8` on. For `N ≤ 7` some letter of `S` can come next, and then `o`
(`SlopeSeq.gap_middle`). For `N ≥ 8` the gaps for long words apply (`SlopeSeq.gap_high`).
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (suf suf_split Fresh mid_left)

variable {α β : Type} {c : ℕ → ℕ}

/-! ## Fees -/

/-- Lower bounds for `c (N + m) - 2 N` if `c N = 2 N`. -/
def highWeight (m : ℕ) : ℕ := if m = 3 then 5 else 3*m/2

theorem sum_high_le {M : ℕ} {g : ℝ}
    (hM : M = 0 ∧ g = 5502/10000 ∨ M = 1 ∧ g = 17/100 ∨ M = 3 ∧ g = 249/10000) (K : ℕ) :
    ∑ m ∈ (range K).filter (M < ·), (100/263 : ℝ)^(highWeight m) *
      ∑ i ∈ range m, (300/263 : ℝ)^i ≤ g := by
  have h := sum_weights_le (4+K)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (range_mono (Nat.le_add_left K 4)))
    fun _ _ _ => by positivity).trans ?_
  rw [sum_range_add] at h
  rw [sum_filter, sum_range_add]
  have h3 : ∀ x ∈ range K, (if M < 4 + x then (100/263 : ℝ)^(highWeight (4+x)) *
      ∑ i ∈ range (4+x), (300/263 : ℝ)^i else 0) =
      (100/263 : ℝ)^(3*(4+x)/2) * ∑ i ∈ range (4+x), (300/263 : ℝ)^i := fun x _ => by
    rw [ite_eq_left (by omega), highWeight, ite_eq_right (by omega)]
  rw [sum_congr rfl h3]
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ x ∈ range K,
    (100/263 : ℝ)^(3*(4+x)/2) * ∑ i ∈ range (4+x), (300/263 : ℝ)^i := ⟨_, rfl⟩
  rw [← hT] at h ⊢
  rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · norm_num [sum_range_succ, highWeight] at h ⊢
    linarith

variable [Fintype β] [Inhabited β]

theorem SlopeSeq.firstFee_high_le (hs : SlopeSeq c) (hq : Fintype.card β = 3) {M : ℕ} {g : ℝ}
    (hM : M = 0 ∧ g = 5502/10000 ∨ M = 1 ∧ g = 17/100 ∨ M = 3 ∧ g = 249/10000) {e r t : ℕ} (k : ℕ)
    (ht : ∀ m, M < m → t ≤ highWeight m) (hw : ∀ m, M < m → r + highWeight m ≤ c (e+m) + t) :
    (100/263)^t * firstFee c β M e k ≤ g * W c β (k-r) :=
  firstFee_le_of hs.matchSeq (by norm_num) (by norm_num) (hs.W_step hq) (by rw [hq]; norm_num) k
    ht hw (sum_high_le hM)

/-- The fee after `c e` letters if `c (e + 3) ≥ c e + 5`. -/
theorem SlopeSeq.firstFee_high_le' (hs : SlopeSeq c) (hq : Fintype.card β = 3) {M : ℕ} {g : ℝ}
    (hM : M = 0 ∧ g = 5502/10000 ∨ M = 1 ∧ g = 17/100 ∨ M = 3 ∧ g = 249/10000) {e : ℕ} (k : ℕ)
    (he : 1 ≤ e) (h5 : c e + 5 ≤ c (e+3)) : firstFee c β M e k ≤ g * W c β (k - c e) := by
  have h := hs.firstFee_high_le (β := β) hq hM (e := e) (r := c e) (t := 0) k
    (fun _ _ => Nat.zero_le _) fun m _ => by
      unfold highWeight
      split_ifs with h
      · rwa [h]
      · exact hs.step e m he
  rwa [pow_zero, one_mul] at h

/-! ## The gap for `N ≤ 7` -/

omit [Fintype β] [Inhabited β] in
/-- If a short word `S` cannot be followed by `y`, its last letter but one is `y`. -/
theorem SlopeSeq.eq_of_not_good (hs : SlopeSeq c) {S : List β} {y : β} (hS : Good c S)
    (hL : S.length ≤ 6) (h : ¬ Good c (S ++ [y])) : S[S.length-2]? = some y := by
  obtain ⟨s, P, hP⟩ := not_good h
  have hP0 := hP.1
  have hl := hP.2.1
  rw [List.length_append, List.length_singleton] at hl
  have hend : s + P + c P = S.length + 1 := by
    by_contra hne
    exact hS s P (hP.congr fun i hi => (getElem?_concat_of_lt (by omega)).symm)
  have h1 := hs.lower P hP0
  have h2 := hs.upper P hP0
  have hy : (S ++ [y])[S.length]? = some y := List.getElem?_concat_length
  obtain rfl | rfl : P = 1 ∨ P = 2 := by omega
  · have a1 := hP.2.2 0 (by omega)
    have a2 := hP.2.2 1 (by omega)
    rw [show s + 1 + 1 = S.length by omega, hy] at a2
    rw [show s + 1 + 0 = s + 1 by omega, a2, show s + 0 = S.length - 2 by omega,
      getElem?_concat_of_lt (by omega)] at a1
    exact a1
  · have a1 := hP.2.2 3 (by omega)
    rw [show s + 2 + 3 = S.length by omega, hy, show s + 3 = S.length - 2 by omega,
      getElem?_concat_of_lt (by omega)] at a1
    exact a1

omit [Fintype β] [Inhabited β] in
theorem SlopeSeq.exists_next (hs : SlopeSeq c) {S : List β} (hS : Good c S)
    (hcard : S.toFinset.card = 2) (hL : S.length ≤ 6) : ∃ y ∈ S, Good c (S ++ [y]) := by
  obtain ⟨a, b, hab, h⟩ := card_eq_two.mp hcard
  by_contra hn
  push Not at hn
  have h1 := hs.eq_of_not_good hS hL (hn a (List.mem_toFinset.mp (by rw [h]; simp)))
  have h2 := hs.eq_of_not_good hS hL (hn b (List.mem_toFinset.mp (by rw [h]; simp)))
  exact hab (Option.some.inj (h1.symm.trans h2))

omit [Fintype β] [Inhabited β] in
/-- Let `c N = 2 N` for `N = |S| + 1`. The word `S o S o S` can be followed by `y` if `S` can. -/
theorem SlopeSeq.good_return_snoc (hs : SlopeSeq c) {S p : List β} {o y : β} (ho : o ∉ S)
    (hy : y ∈ S) (hSy : Good c (S ++ [y])) (hd : c (S.length+1) = 2*(S.length+1))
    (hpl : p.length + 1 = c (S.length+1))
    (hp : ∀ i, S.length + 1 ≤ i → i < S.length + 1 + p.length →
      (S ++ o :: p)[i]? = (S ++ o :: p)[i-(S.length+1)]?)
    (hw : Good c (S ++ o :: p)) : Good c (S ++ o :: p ++ [y]) := by
  obtain ⟨N, hN⟩ : ∃ N, N = S.length + 1 := ⟨_, rfl⟩
  have hyo : y ≠ o := by rintro rfl; exact ho hy
  have hwl : (S ++ o :: p).length = 3*N - 1 := by simp; omega
  have hoi : ∀ i, i < 3*N - 1 → ((S ++ o :: p ++ [y])[i]? = some o ↔ N ∣ i + 1) := fun i hi => by
    rw [getElem?_concat_of_lt (by omega), letter_iff hp ho rfl (by omega), hN]
  have hlast : (S ++ o :: p ++ [y])[3*N-1]? = some y := by
    rw [← hwl]
    exact List.getElem?_concat_length
  intro s P hP
  have hP0 := hP.1
  have hcP := hs.matchSeq.lt hP0
  have hl := hP.2.1
  rw [List.length_append, List.length_singleton, hwl] at hl
  have hend : s + P + c P = 3*N := by
    by_contra hne
    exact hw s P (hP.congr fun i hi => (getElem?_concat_of_lt (by omega)).symm)
  rcases Nat.lt_or_ge (2*N-1) s with h2 | h2
  · -- the power lies in the last `S y`
    refine hSy (s-2*N) P (hP.congr fun i hi => ?_)
    obtain ⟨j, hj⟩ : ∃ j, j = s - 2*N + i := ⟨_, rfl⟩
    rw [← hj, show s + i = 2*N + j by omega]
    rcases Nat.lt_or_ge j S.length with h3 | h3
    · rw [getElem?_concat_of_lt h3, getElem?_concat_of_lt (by omega), hp _ (by omega) (by omega),
        show 2*N + j - (S.length+1) = N + j by omega, hp _ (by omega) (by omega),
        show N + j - (S.length+1) = j by omega, mid_left h3]
    · rw [show 2*N + j = 3*N - 1 by omega, hlast, show j = S.length by omega]
      exact List.getElem?_concat_length
  · have h0 := (hoi (2*N-1) (by omega)).mpr (by rw [show 2*N-1+1 = N*2 by omega]; exact ⟨2, rfl⟩)
    rcases hP.partner hcP.le (i := 2*N-1) h2 (by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h0] at h4
      by_cases h5 : 2*N - 1 + P = 3*N - 1
      · rw [h5, hlast] at h4
        exact hyo (Option.some.inj h4).symm
      · have h6 := (hoi _ (by omega)).mp h4.symm
        rw [show 2*N - 1 + P + 1 = N*2 + P by omega] at h6
        have := Nat.le_of_dvd hP0 ((Nat.dvd_add_right ⟨2, rfl⟩).mp h6)
        omega
    · rw [h0] at h4
      obtain ⟨t, ht⟩ := (hoi _ (by omega)).mp h4
      have h5 : P = N := by
        obtain rfl | rfl | h : t = 0 ∨ t = 1 ∨ 2 ≤ t := by omega
        · omega
        · omega
        · have := Nat.mul_le_mul_left N h
          omega
      subst h5
      have h6 := hP.2.2 (2*P-1) (by rw [hN, hd]; omega)
      rw [hN, hd, ← hN] at hend
      rw [show s + (2*P-1) = 2*P-1 by omega, h0, show s + P + (2*P-1) = 3*P-1 by omega,
        hlast] at h6
      exact hyo (Option.some.inj h6).symm

/-- The gap for `c N = 2 N`, where `N = |S| + 1` is 5, 6 or 7. Some letter of `S` follows, and then
`o`. -/
theorem SlopeSeq.gap_middle (hs : SlopeSeq c) (hq : Fintype.card β = 3) {S : List β} {o : β}
    (hS : Good c S) (ho : o ∉ S) (hcard : S.toFinset.card = 2)
    (hd : c (S.length+1) = 2*(S.length+1)) (h4 : 4 ≤ S.length) (h6 : S.length ≤ 6) {k : ℕ}
    (hk : c (S.length+1) + 1 ≤ k) :
    (F c (o :: S ++ [o]) k : ℝ) + 94/100 * W c β (k - (c (S.length+1) + 1)) ≤
      F c (S ++ [o]) k := by
  have hc := hs.matchSeq
  obtain ⟨y, hy, hSy⟩ := hs.exists_next hS hcard h6
  obtain ⟨p, hpl, hp, hw, hn⟩ := exists_return hc hS ho
  have hg := hs.good_return_snoc ho hy hSy hd hpl hp hw
  obtain ⟨N, hN⟩ : ∃ N, N = S.length + 1 := ⟨_, rfl⟩
  have hyo : y ≠ o := by rintro rfl; exact ho hy
  have hpl' : (p ++ [y] ++ [o]).length = c (S.length+1) + 1 := by simp; omega
  have h1 := F_drop (x := [o]) (s := S ++ [o]) (p := p ++ [y] ++ [o])
    (fun h => hn y (Good.left (y := [o]) (by simpa using h))) (k := k) (by omega)
  rw [hpl', show S ++ [o] ++ (p ++ [y] ++ [o]) = S ++ o :: p ++ [y] ++ [o] by simp] at h1
  have h2 : (F c (o :: S ++ [o]) k : ℝ) + F c (S ++ o :: p ++ [y] ++ [o])
      (k - (c (S.length+1) + 1)) ≤ F c (S ++ [o]) k := by exact_mod_cast h1
  have hwl : (S ++ o :: p).length = 3*N - 1 := by simp; omega
  have hwl' : (S ++ o :: p ++ [y]).length = 3*N := by
    rw [List.length_append, hwl, List.length_singleton]
    omega
  have hoi : ∀ i, i < 3*N - 1 → ((S ++ o :: p ++ [y] ++ [o])[i]? = some o ↔ N ∣ i + 1) :=
    fun i hi => by
      rw [getElem?_concat_of_lt (by omega), getElem?_concat_of_lt (by omega),
        letter_iff hp ho rfl (by omega), hN]
  have hy' : (S ++ o :: p ++ [y] ++ [o])[3*N-1]? = some y := by
    rw [getElem?_concat_of_lt (by omega), ← hwl]
    exact List.getElem?_concat_length
  have ho' : (S ++ o :: p ++ [y] ++ [o])[3*N]? = some o := by
    rw [← hwl']
    exact List.getElem?_concat_length
  refine le_trans (add_le_add le_rfl ?_) h2
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (lower_snoc hc (hs.rates hq le_rfl (by norm_num)).toGrowthRate hg {N+1, 2*N+1}
      (fun P => if P = N + 1 then 5 else 6) (fun P d a1 a2 a3 a4 => ?_)
      (K := (100/263)^5 + (100/263)^6) ?_ _)
  · norm_num
  · rw [hwl'] at a3 a4
    have b1 := a4 0 (by omega)
    rw [Nat.sub_zero, ho'] at b1
    have hP1 : P ≠ 1 := by
      rintro rfl
      rw [hy'] at b1
      exact hyo (Option.some.inj b1).symm
    obtain ⟨t, ht⟩ := (hoi _ (by omega)).mp b1.symm
    obtain rfl | rfl | rfl | h : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t := by omega
    · omega
    · obtain rfl : P = 2*N + 1 := by omega
      have b2 := hs.lower (2*N+1) (by omega)
      simp only [ite_eq_right (show ¬ 2*N + 1 = N + 1 by omega)]
      exact ⟨by simp, by omega, by omega⟩
    · obtain rfl : P = N + 1 := by omega
      have b2 := (hs.aligned _ hd).2 (N+1) (by omega)
      have b3 : d ≤ N := by
        by_contra hn
        have b4 := a4 N (by omega)
        rw [show 3*N - N - (N+1) = N - 1 by omega,
          (hoi (N-1) (by omega)).mpr (by rw [Nat.sub_add_cancel (by omega)]),
          show 3*N - N = 2*N by omega] at b4
        have b5 := (hoi (2*N) (by omega)).mp b4
        rw [show 2*N + 1 = N*2 + 1 by omega] at b5
        have := Nat.le_of_dvd one_pos ((Nat.dvd_add_right ⟨2, rfl⟩).mp b5)
        omega
      simp only [ite_true]
      exact ⟨by simp, by omega, by omega⟩
    · have := Nat.mul_le_mul_left N h
      omega
  · rw [sum_pair (by omega), ite_eq_left rfl, ite_eq_right (by omega)]

/-! ## The gap for `N ≥ 8` -/

/-- The gap for `c N = 2 N`, where `N = |S| + 1 ≥ 8`, covers the periods from `N + 4` on. -/
theorem SlopeSeq.gap_high (hs : SlopeSeq c) (hq : Fintype.card β = 3) {S : List β} {o : β}
    (hS : Good c S) (ho : o ∉ S) (hcard : S.toFinset.card = 2)
    (hd : c (S.length+1) = 2*(S.length+1)) (hL : 7 ≤ S.length) (k : ℕ) :
    (F c (o :: S ++ [o]) k : ℝ) + firstFee c β 3 (S.length+1) k ≤ F c (S ++ [o]) k := by
  have hc := hs.matchSeq
  have hl := hs.rates hq le_rfl (by norm_num)
  have hW : ∀ j, (0:ℝ) ≤ W c β j := fun j => by positivity
  have h0 : (F c (o :: S ++ [o]) k : ℝ) ≤ F c (S ++ [o]) k := by
    exact_mod_cast F_append [o] (S ++ [o]) k
  have hal := (hs.aligned _ hd).2
  have hfar : ∀ m, 3 < m → 2*S.length + 3 + highWeight m ≤ c (S.length+1+m) := fun m hm => by
    have h1 := hal (S.length+1+4) (by omega)
    have h2 := hs.step (S.length+1+4) (m-4) (by omega)
    rw [show S.length+1+4+(m-4) = S.length+1+m by omega] at h2
    rw [highWeight, ite_eq_right (by omega)]
    omega
  have hw3 : ∀ m, 3 < m → 6 ≤ highWeight m := fun m hm => by
    rw [highWeight, ite_eq_right (by omega)]
    omega
  have hlQ : ∀ P Q, 1 ≤ Q → 2*Q ≤ P → c Q + Q ≤ c P := fun P Q h1 h2 => by
    have := hc.add_sub_le h1 (show Q ≤ P by omega)
    omega
  have hK : ∀ M : Finset ℕ, (∀ P ∈ M, S.length + 1 ≤ P) →
      ∑ P ∈ M, (100/263 : ℝ)^(P-1) ≤ (100/263)^7/(1 - 100/263) := fun M hM =>
    sum_pow_le (by norm_num) (by norm_num) M (fun P => P-1) 7 (fun a ha b hb h => by
      have := hM a ha
      have := hM b hb
      omega) fun a ha => by
      have := hM a ha
      omega
  have h1 := hal (S.length+2) (by omega)
  have h2 := hs.upper (S.length+2) (by omega)
  by_cases h3 : c (S.length+2) = 2*(S.length+2)
  · rcases Nat.lt_or_ge k (c (S.length+2)) with hk | hk
    · rw [firstFee_eq_zero fun m hm => by have := hfar m hm; have := hw3 m hm; omega, add_zero]
      exact h0
    · have h4 := gap_return_twice hc hl hS ho (by omega) ⟨2, by omega⟩ (fun P => P-1)
        (fun P hP _ => by
          have := hc.lt (show 1 ≤ P by omega)
          refine ⟨by omega, by omega, fun h => ?_⟩
          have := hlQ P (S.length+2) (by omega) h
          omega) hK hk
      have h5 := hs.firstFee_high_le (β := β) hq (Or.inr (Or.inr ⟨rfl, rfl⟩)) (e := S.length+1)
        (r := c (S.length+2)) (t := 1) k (fun m hm => by have := hw3 m hm; omega)
        fun m hm => by have := hfar m hm; omega
      have h6 := hW (k - c (S.length+2))
      norm_num at h4 h5 ⊢
      linarith
  · have h4 := hal (S.length+3) (by omega)
    have h5 := hs.upper (S.length+3) (by omega)
    have h6 : c (S.length+3) ≠ 2*(S.length+3) := fun h => by
      have := (hs.aligned _ h).1 (S.length+2) (by omega)
      omega
    rcases Nat.lt_or_ge k (c (S.length+3) + 1) with hk | hk
    · rw [firstFee_eq_zero fun m hm => by have := hfar m hm; have := hw3 m hm; omega, add_zero]
      exact h0
    · have h7 := gap_return_between hc hl hS ho (by omega) (hs.lower 2 (by omega)) ⟨2, by omega⟩
        (fun P => P-1) (fun P hP _ => by
          have := hc.lt (show 1 ≤ P by omega)
          refine ⟨by omega, by omega, fun h => ?_⟩
          have := hlQ P (S.length+3) (by omega) h
          omega) hK hk
      have h8 := hs.firstFee_high_le (β := β) hq (Or.inr (Or.inr ⟨rfl, rfl⟩)) (e := S.length+1)
        (r := c (S.length+3) + 1) (t := 3) k (fun m hm => by have := hw3 m hm; omega)
        fun m hm => by have := hfar m hm; omega
      have h9 := hW (k - (c (S.length+3) + 1))
      rw [hcard] at h7
      norm_num at h7 h8 ⊢
      linarith

/-! ## Two payers -/

/-- The number of periods from `N + 1` on that the second payer takes over. -/
def highMoved (c : ℕ → ℕ) (N : ℕ) : ℕ :=
  if c N = 2*N then if 8 ≤ N then 3 else if 5 ≤ N then 1 else 0 else 0

/-- What a fresh edge with `N' = |S'| + 1` takes over as second payer. -/
theorem SlopeSeq.second_le (hs : SlopeSeq c) (hq : Fintype.card β = 3) {n : ℕ} {v : List α} {t : α}
    {Ω : Finset (List α)} {u : List α → List α} {z : List α → α} {Y Z : List α → List α}
    {P : List α → ℕ} (hv : Good c v) (hne : Ω.Nonempty)
    (h : ∀ w ∈ Ω, w.length ≤ n ∧ Dec c 3 w (u w) (z w) (Y w) (P w) ∧
      Second c 3 w v t (u w) (z w) (Y w) (Z w) (P w) ∧
      P w ≤ (suf 2 (u w)).length + 1 + highMoved c ((suf 2 (u w)).length + 1))
    {N' j : ℕ} (hN' : N' = (suf 2 v).length + 1) (hj : j = n - (v.length+1)) :
    c N' = 2*N' ∧ c N' + 5 ≤ c (N'+3) ∧ c N' ≤ j ∧
      (N' ≤ 4 ∧ ∑ w ∈ Ω, cost c β n w ≤ 1446/10000 * W c β (j - c N') ∨
        N' ≤ 6 ∧ c N' + 6 ≤ j ∧ ∑ w ∈ Ω, cost c β n w ≤ 272/10000 * W c β (j - c N')) := by
  have hc := hs.matchSeq
  obtain ⟨N, r, hN3, hr, hv2, hw, hinj⟩ := second_family hs.one hv hne fun w hw => (h w hw).2
  have hW : (0:ℝ) ≤ W c β (j - c N') := by positivity
  have hcost : ∀ E, (∀ w ∈ Ω, c N' + E ≤ w.length - (v.length+1)) →
      c N' + E ≤ j ∧ ∑ w ∈ Ω, cost c β n w ≤ Ω.card * ((100/263)^E * W c β (j - c N')) := by
    intro E hE
    constructor
    · obtain ⟨w, h1⟩ := hne
      have := hE w h1
      have := (h w h1).1
      omega
    · rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun w h1 => ?_
      have h2 := hE w h1
      have h3 := (h w h1).1
      have h5 := hc.lt (show 1 ≤ N' by omega)
      have h4 := (hs.rates hq (β := β) le_rfl (by norm_num)).ratio (k := j - c N')
        (i := w.length - (v.length+1) - c N') (by omega)
      rw [show j - c N' - (w.length - (v.length+1) - c N') = n - w.length by omega] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hW)
  have hPw : ∀ w ∈ Ω, c (N+1+r) ≤ c (P w) := fun w h1 => by
    have := hc.add_sub_le (show 1 ≤ N + 1 + r by omega) (hw w h1).2.1
    omega
  unfold highMoved at hr
  split_ifs at hr with a1 a2 a3
  · -- `N ≥ 8`
    obtain ⟨b1, b2⟩ := hs.aligned N a1
    have b3 := b1 N' (by omega)
    have b4 := hs.upper N' (by omega)
    have b5 := b2 (N'+3) (by omega)
    have b6 := b2 (N+1+r) (by omega)
    obtain ⟨d1, d2⟩ := hcost 6 fun w h1 => by
      have := hPw w h1
      have := (hw w h1).2.2.2
      omega
    have hm : highMoved c N = 3 := by rw [highMoved, ite_eq_left a1, ite_eq_left a2]
    have d3 : Ω.card ≤ 9 := by
      have := card_le_card_of_injOn (t := range 3 ×ˢ Icc (N+1) (N+3)) _ (fun w h1 => by
        obtain ⟨e1, e2, e3, -⟩ := hw w h1
        rw [hm] at e3
        simp only [coe_product, Set.mem_prod, mem_coe, mem_range, mem_Icc]
        omega) hinj
      rwa [card_product, card_range, Nat.card_Icc, show N + 3 + 1 - (N+1) = 3 by omega] at this
    have d4 : (Ω.card : ℝ) ≤ 9 := by exact_mod_cast d3
    refine ⟨by omega, by omega, by omega, Or.inr ⟨by omega, d1, d2.trans ?_⟩⟩
    refine (mul_le_mul_of_nonneg_right d4 (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) hW
  · -- `5 ≤ N ≤ 7`
    obtain ⟨b1, b2⟩ := hs.aligned N a1
    have b3 := b1 N' (by omega)
    have b4 := hs.upper N' (by omega)
    have b5 := b2 (N'+3) (by omega)
    have b6 := b2 (N+1+r) (by omega)
    obtain ⟨d1, d2⟩ := hcost 2 fun w h1 => by
      have := hPw w h1
      have := (hw w h1).2.2.2
      omega
    have hm : highMoved c N = 1 := by
      rw [highMoved, ite_eq_left a1, ite_eq_right a2, ite_eq_left a3]
    have d3 : Ω.card ≤ 1 := card_le_one.mpr fun w h1 w' h2 => by
      obtain ⟨e1, e2, e3, -⟩ := hw w h1
      obtain ⟨e1', e2', e3', -⟩ := hw w' h2
      rw [hm] at e3 e3'
      exact hinj h1 h2 (Prod.ext (by simp only; omega) (by simp only; omega))
    have d4 : (Ω.card : ℝ) ≤ 1 := by exact_mod_cast d3
    refine ⟨by omega, by omega, by omega, Or.inl ⟨by omega, d2.trans ?_⟩⟩
    refine (mul_le_mul_of_nonneg_right d4 (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) hW
  · omega
  · omega

/-- The gap for the letter `o` that returns. The edge pays the first payer's fee, and `f` as second
payer. -/
theorem SlopeSeq.gap_return (hs : SlopeSeq c) (hq : Fintype.card β = 3) {S : List β} {o : β}
    (hS : Good c S) (ho : o ∉ S) (hcard : S.toFinset.card = 2) {j : ℕ} {f : ℝ}
    (hf : f ≤ 0 ∨ c (S.length+1) = 2*(S.length+1) ∧
      (S.length + 1 ≤ 4 ∨ S.length + 1 ≤ 6 ∧ c (S.length+1) + 6 ≤ j ∧
        f ≤ 272/10000 * W c β (j - c (S.length+1))))
    (hfee : FeeLe c β (695/1000) (S.length+1) j
      (f + firstFee c β (highMoved c (S.length+1)) (S.length+1) j)) :
    (F c (o :: S ++ [o]) j : ℝ) +
      (f + firstFee c β (highMoved c (S.length+1)) (S.length+1) j) ≤ F c (S ++ [o]) j := by
  have hc := hs.matchSeq
  have hSl := List.toFinset_card_le S
  have h0 : (F c (o :: S ++ [o]) j : ℝ) ≤ F c (S ++ [o]) j := by
    exact_mod_cast F_append [o] (S ++ [o]) j
  rcases Nat.lt_or_ge j (c (S.length+1)) with hj | hj
  · linarith [hfee.1 hj]
  by_cases hal : c (S.length+1) = 2*(S.length+1)
  swap
  · -- `N` does not divide `c N`
    have hf0 : f ≤ 0 := hf.resolve_right fun h => hal h.1
    refine hs.gap_of_not_dvd hq hS ho (by omega) (fun hd => hal (hs.eq_of_dvd (by omega) hd)) hj
      ⟨fun h => by omega, fun _ => ?_⟩
    have h1 := (hs.rates hq (β := β) le_rfl (by norm_num)).crossing_le _ _ (by omega) hj
    have h2 := firstFee_le (c := c) (β := β) (highMoved c (S.length+1)) (S.length+1) j
    linarith
  rcases Nat.lt_or_ge S.length 4 with h4 | h4
  · obtain ⟨D, b, h1, h2, h3⟩ := suf_split (m := 1) (u := S) (by omega)
    have h5 := List.toFinset_card_le (suf 1 S)
    exact hs.gap_of_dvd hq hS ho hal (by omega) h1 h2 (by omega) hj hfee
  rcases Nat.lt_or_ge S.length 7 with h7 | h7
  · -- `5 ≤ N ≤ 7`
    have hm : highMoved c (S.length+1) = 1 := by
      rw [highMoved, ite_eq_left hal, ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [hm]
    have h5 := (hs.aligned _ hal).2 (S.length+1+3) (by omega)
    rcases Nat.eq_or_lt_of_le hj with hj | hj
    · have hf0 : f ≤ 0 := hf.resolve_right fun ⟨_, h⟩ => by omega
      rw [firstFee_eq_zero fun m hm => by
        have := hc.add_sub_le (show 1 ≤ S.length+1 by omega)
          (show S.length+1 ≤ S.length+1+m by omega)
        omega]
      linarith
    · have h1 := hs.gap_middle hq hS ho hcard hal h4 (by omega) hj
      have h2 := hs.firstFee_high_le' (β := β) hq (Or.inr (Or.inl ⟨rfl, rfl⟩)) j
        (show 1 ≤ S.length+1 by omega) (by omega)
      have h3 : (W c β (j - c (S.length+1)) : ℝ) ≤ 3 * W c β (j - (c (S.length+1) + 1)) := by
        have := W_succ_le (c := c) (β := β) (j - (c (S.length+1) + 1))
        rw [show j - (c (S.length+1) + 1) + 1 = j - c (S.length+1) by omega, hq] at this
        exact_mod_cast this
      have h6 : f ≤ 272/10000 * W c β (j - c (S.length+1)) := by
        rcases hf with hf | ⟨-, hf | ⟨-, -, hf⟩⟩
        · exact hf.trans (by positivity)
        · omega
        · exact hf
      have h8 : (0:ℝ) ≤ W c β (j - (c (S.length+1) + 1)) := by positivity
      linarith
  · -- `N ≥ 8`
    have hf0 : f ≤ 0 := hf.resolve_right fun ⟨_, h⟩ => by omega
    have hm : highMoved c (S.length+1) = 3 := by
      rw [highMoved, ite_eq_left hal, ite_eq_left (by omega)]
    have h1 := hs.gap_high hq hS ho hcard hal h7 j
    rw [hm]
    linarith

/-- **Three letters and slope from `3/2` to 2.** -/
theorem treeBound_slope (hs : SlopeSeq c) (hq : Fintype.card β = 3) : TreeBound c β α := by
  have hc := hs.matchSeq
  have hl := hs.rates (β := β) hq (ω := 695/1000) (by norm_num) (by norm_num)
  refine treeBound_of_pays hc (oldLe_of_rates hc hl) (by omega)
    (fun u => highMoved c ((suf 2 u).length + 1)) fun {n u₀ a} Ω u z Y Z P hu hf hΩ => ?_
  obtain ⟨L, hL⟩ : ∃ L, L = (suf 2 u₀).length := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = n - (u₀.length+1) := ⟨_, rfl⟩
  obtain ⟨f, hf'⟩ : ∃ f, f = ∑ w ∈ Ω, cost c β n w := ⟨_, rfl⟩
  simp only [hq, Nat.reduceSub] at hΩ
  have hW : (0:ℝ) ≤ W c β (j - c (L+1)) := by positivity
  have hfirst := firstFee_le (c := c) (β := β) (highMoved c (L+1)) (L+1) j
  have hrec : f ≤ 0 ∨ c (L+1) = 2*(L+1) ∧ c (L+1) + 5 ≤ c (L+1+3) ∧ c (L+1) ≤ j ∧
      (L + 1 ≤ 4 ∧ f ≤ 1446/10000 * W c β (j - c (L+1)) ∨
        L + 1 ≤ 6 ∧ c (L+1) + 6 ≤ j ∧ f ≤ 272/10000 * W c β (j - c (L+1))) := by
    rcases Ω.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl (by rw [hf', sum_empty])
    · rw [hf']
      exact Or.inr (hs.second_le hq hu hne hΩ (by rw [hL]) hj)
  have hfee : FeeLe c β (695/1000) (L+1) j
      (f + firstFee c β (highMoved c (L+1)) (L+1) j) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [crossing_eq_zero hc (by omega) h.le] at hfirst
      have := hrec.resolve_right fun h' => by omega
      linarith
    · rcases hrec with h1 | ⟨-, h1, -, h2⟩
      · have := hl.crossing_le _ _ (show 1 ≤ L + 1 by omega) h
        linarith
      · have h3 := hs.firstFee_high_le' (β := β) hq (Or.inl ⟨rfl, rfl⟩) j
          (show 1 ≤ L + 1 by omega) h1
        rw [firstFee_zero] at h3
        rcases h2 with ⟨-, h2⟩ | ⟨-, -, h2⟩ <;> linarith
  have hgoal : Pays c β u₀ j (f + firstFee c β (highMoved c (L+1)) (L+1) j) := by
    refine pays_of_return hc hl (by omega) hu hf
      (by simpa only [hq, Nat.reduceSub, ← hL] using hfee) fun e o hS ho hcard _ => ?_
    simp only [hq, Nat.reduceSub] at hS ho hcard ⊢
    have hSl : ((suf 2 u₀).map e).length = L := by rw [List.length_map, hL]
    have h1 := hs.gap_return hq hS ho hcard (j := j) (f := f) (by
      rw [hSl]
      exact hrec.imp id fun ⟨h1, _, _, h2⟩ => ⟨h1, h2.imp And.left id⟩) (by rwa [hSl])
    rwa [hSl] at h1
  simpa only [hq, Nat.reduceSub, hL, hj, hf'] using hgoal

end PowerFree
