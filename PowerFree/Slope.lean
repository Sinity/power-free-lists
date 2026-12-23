module

public import PowerFree.Exponents

@[expose] public section

/-!
# Three letters and exponents from `5/2` to `3`

Here the match sequences have steps of 1, but the slope is at least `3/2` (`SlopeSeq`). The sums
over the periods are geometric in pairs of periods (`sum_slope_le`), and the counts grow by the
factor `2.63`. Period 1 costs at most `1/3` by `pairLe_inv`. This file has the gaps for
`N = |S| + 1` if `N` does not divide `c N`, and if `c N = 2 N` with `N ≤ 4`. The other `N` with
`c N = 2 N` follow in `ThreeHigh`.
-/

namespace PowerFree

open Finset
open scoped Classical

variable {β : Type} {c : ℕ → ℕ} {lam : ℝ}

/-! ## Sums with slope `3/2` -/

theorem sum_pow_slope_le (h0 : 0 ≤ lam) (h1 : lam < 1) (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    ∑ p ∈ s, lam^(3*p/2) ≤ (1 + lam) * (lam^3/(1-lam^3)) := by
  have hz : lam^3 < 1 := pow_lt_one₀ h0 h1 three_ne_zero
  have key : ∀ r < 2, ∑ p ∈ s.filter (fun p => p % 2 = r), (lam^3)^(p/2) ≤ lam^3/(1-lam^3) := by
    intro r hr
    have := sum_pow_le (pow_nonneg h0 3) hz (s.filter (fun p => p % 2 = r)) (fun p => p/2) 1
      (fun a ha b hb h => by
        have := (mem_filter.mp ha).2
        have := (mem_filter.mp hb).2
        omega) fun a ha => by
        have := hs a (mem_filter.mp ha).1
        omega
    rwa [pow_one] at this
  have h2 : ∑ p ∈ s.filter (fun p => p % 2 = 0), lam^(3*p/2) =
      ∑ p ∈ s.filter (fun p => p % 2 = 0), (lam^3)^(p/2) := by
    refine sum_congr rfl fun p hp => ?_
    have := (mem_filter.mp hp).2
    rw [← pow_mul]
    congr 1; omega
  have h3 : ∑ p ∈ s.filter (fun p => ¬ p % 2 = 0), lam^(3*p/2) =
      lam * ∑ p ∈ s.filter (fun p => p % 2 = 1), (lam^3)^(p/2) := by
    rw [mul_sum]
    refine sum_congr (filter_congr fun p _ => by omega) fun p hp => ?_
    have := (mem_filter.mp hp).2
    rw [← pow_mul, ← pow_succ']
    congr 1; omega
  rw [← sum_filter_add_sum_filter_not s (fun p => p % 2 = 0), h2, h3, add_mul, one_mul]
  exact add_le_add (key 0 (by omega)) (mul_le_mul_of_nonneg_left (key 1 (by omega)) h0)

/-- The double sum in `crossing_le_of` for weights that grow by 3 in every second step. -/
theorem sum_slope_le (h0 : 0 ≤ lam) {x : ℝ} (hx : 1 < x) (hz : lam^3 * x^2 < 1) {w : ℕ → ℕ}
    {a b : ℕ} (ha : ∀ j, w (2*j) = a + 3*j) (hb : ∀ j, w (2*j+1) = b + 3*j) {φ : ℝ}
    (hφ : (lam^a + lam^b*x)/(1 - lam^3*x^2) - (lam^a + lam^b)/(1-lam^3) ≤ (x-1)*φ) (K : ℕ) :
    ∑ m ∈ range K, lam^(w m) * ∑ i ∈ range m, x^i ≤ φ := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : lam^3 ≤ lam^3 * x^2 := le_mul_of_one_le_right (pow_nonneg h0 3) (one_le_pow₀ hx.le)
  obtain ⟨P, hP⟩ : ∃ P, P = (lam^a + lam^b*x)/(1 - lam^3*x^2) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (lam^a + lam^b)/(1-lam^3) := ⟨_, rfl⟩
  have hRP : R ≤ P := by
    rw [hP, hR]
    exact div_le_div₀ (by positivity)
      (by linarith [le_mul_of_one_le_right (pow_nonneg h0 b) hx.le])
      (by linarith) (by linarith)
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact div_nonneg (by positivity) (by linarith)
  have p1 : P * (1 - lam^3*x^2) = lam^a + lam^b*x := by
    rw [hP]; exact div_mul_cancel₀ _ (by linarith)
  have p2 : R * (1-lam^3) = lam^a + lam^b := by
    rw [hR]; exact div_mul_cancel₀ _ (by linarith)
  rw [← hP, ← hR] at hφ
  have key : ∀ J, (x-1) * ∑ m ∈ range (2*J), lam^(w m) * ∑ i ∈ range m, x^i +
      (lam^3)^J * (P * x^(2*J) - R) = P - R := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      have g0 : (x-1) * ∑ i ∈ range (2*J), x^i = x^(2*J) - 1 := mul_geom_sum x (2*J)
      have g1 : (x-1) * ∑ i ∈ range (2*J+1), x^i = x^(2*J+1) - 1 := mul_geom_sum x (2*J+1)
      have e1 : lam^(a + 3*J) = lam^a * (lam^3)^J := by rw [pow_add, pow_mul]
      have e2 : lam^(b + 3*J) = lam^b * (lam^3)^J := by rw [pow_add, pow_mul]
      rw [show 2*(J+1) = 2*J+1+1 by ring,
        sum_range_succ (fun m => lam^(w m) * ∑ i ∈ range m, x^i),
        sum_range_succ (fun m => lam^(w m) * ∑ i ∈ range m, x^i), ha, hb, e1, e2]
      linear_combination ih + lam^a * (lam^3)^J * g0 + lam^b * (lam^3)^J * g1 -
        (lam^3)^J * x^(2*J) * p1 + (lam^3)^J * p2
  have h2 : ∑ m ∈ range K, lam^(w m) * ∑ i ∈ range m, x^i ≤
      ∑ m ∈ range (2*K), lam^(w m) * ∑ i ∈ range m, x^i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ =>
      mul_nonneg (pow_nonneg h0 _) (sum_nonneg fun _ _ => pow_nonneg hx0 _)
  have h3 : 0 ≤ (lam^3)^K * (P * x^(2*K) - R) := by
    have := le_mul_of_one_le_right hP0 (one_le_pow₀ (n := 2*K) hx.le)
    exact mul_nonneg (pow_nonneg (pow_nonneg h0 3) K) (by linarith)
  have h4 := key K
  exact h2.trans (le_of_mul_le_mul_left (by linarith) (show 0 < x - 1 by linarith))

/-! ## The match sequences -/

/-- Match sequences of slope between `3/2` and 2. If `c N = 2 N`, the slope is close to 2. -/
structure SlopeSeq (c : ℕ → ℕ) : Prop where
  lower : ∀ p, 1 ≤ p → 3*p/2 + 1 ≤ c p
  upper : ∀ p, 1 ≤ p → c p ≤ 2*p
  step : ∀ p k, 1 ≤ p → c p + 3*k/2 ≤ c (p+k)
  aligned : ∀ N, c N = 2*N → (∀ p < N, 2*p ≤ c p) ∧ ∀ p < 2*N, 2*p ≤ c p + 1

theorem SlopeSeq.one (hs : SlopeSeq c) : c 1 = 2 :=
  le_antisymm (hs.upper 1 le_rfl) (hs.lower 1 le_rfl)

theorem SlopeSeq.matchSeq (hs : SlopeSeq c) : MatchSeq c 1 :=
  ⟨le_rfl, hs.one.ge, fun p hp => by simpa using hs.step p 1 hp⟩

theorem SlopeSeq.eq_of_dvd (hs : SlopeSeq c) {N : ℕ} (hN : 1 ≤ N) (hd : N ∣ c N) :
    c N = 2*N := by
  obtain ⟨t, ht⟩ := hd
  have h1 := hs.lower N hN
  have h2 := hs.upper N hN
  obtain h | h | h : t ≤ 1 ∨ t = 2 ∨ 3 ≤ t := by omega
  · have := Nat.mul_le_mul_left N h
    omega
  · rw [ht, h, Nat.mul_comm]
  · have := Nat.mul_le_mul_left N h
    omega

theorem ExponentSeq.aligned {a : ℝ} (h : ExponentSeq a c) (N : ℕ) (hN : c N = 2*N) :
    (∀ p < N, 2*p ≤ c p) ∧ ∀ p < 2*N, 2*p ≤ c p + 1 :=
  ⟨fun p hp => Nat.lt_succ_iff.mp (h.mul_lt (t := 1) hN (by omega)),
    fun p hp => Nat.lt_succ_iff.mp (h.mul_lt (t := 2) hN hp)⟩

theorem half_le (k : ℕ) : ((3*k/2 : ℕ) : ℝ) ≤ 3/2*k := by
  have h : ((2*(3*k/2) : ℕ) : ℝ) ≤ ((3*k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_div_le _ _
  push_cast at h
  linarith

theorem slopeSeq_ceil {a : ℝ} (h1 : 3/2 < a) (h2 : a ≤ 2) : SlopeSeq (fun p => ⌈a*p⌉₊) := by
  refine ⟨fun p hp => ?_, fun p _ => ?_, fun p k _ => ?_,
    (exponentSeq_ceil (by linarith)).aligned⟩
  · have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
    rw [Nat.succ_le_iff, Nat.lt_ceil]
    nlinarith [half_le p]
  · rw [Nat.ceil_le]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) p]
  · rw [← Nat.ceil_add_natCast (mul_nonneg (by linarith) (Nat.cast_nonneg p))]
    apply Nat.ceil_mono
    push_cast
    nlinarith [half_le k, Nat.cast_nonneg (α := ℝ) k]

theorem slopeSeq_floor {a : ℝ} (h1 : 3/2 ≤ a) (h2 : a < 2) :
    SlopeSeq (fun p => ⌊a*p⌋₊ + 1) := by
  have ha : ∀ p : ℕ, 0 ≤ a*p := fun p => mul_nonneg (by linarith) (Nat.cast_nonneg p)
  refine ⟨fun p _ => ?_, fun p hp => ?_, fun p k _ => ?_,
    (exponentSeq_floor (by linarith)).aligned⟩
  · apply Nat.succ_le_succ
    apply Nat.le_floor
    nlinarith [half_le p, Nat.cast_nonneg (α := ℝ) p]
  · have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
    rw [Nat.succ_le_iff, Nat.floor_lt (ha p)]
    push_cast
    nlinarith
  · have : ⌊a*p⌋₊ + 3*k/2 ≤ ⌊a*(p+k : ℕ)⌋₊ := by
      rw [← Nat.floor_add_natCast (ha p)]
      apply Nat.floor_mono
      push_cast
      nlinarith [half_le k, Nat.cast_nonneg (α := ℝ) k]
    omega

/-! ## Rates and gaps -/

variable [Fintype β] [Inhabited β]

theorem sum_weights_le (K : ℕ) :
    ∑ m ∈ range K, (100/263 : ℝ)^(3*m/2) * ∑ i ∈ range m, (300/263 : ℝ)^i ≤ 5947/10000 :=
  sum_slope_le (a := 0) (b := 1) (by norm_num) (by norm_num) (by norm_num) (fun j => by omega)
    (fun j => by omega) (by norm_num) K

theorem SlopeSeq.W_step (hs : SlopeSeq c) (hq : Fintype.card β = 3) (k : ℕ) :
    (W c β k : ℝ) ≤ 100/263 * W c β (k+1) := by
  revert k
  refine W_step_run hs.matchSeq (by norm_num) (by rw [hq, hs.one]; norm_num) (T := 803/10000)
    (fun s h => ?_) (by rw [hq, hs.one]; norm_num)
  refine (sum_le_sum fun p hp => ?_).trans
    ((sum_pow_slope_le (lam := 100/263) (by norm_num) (by norm_num) s h).trans (by norm_num))
  have h1 := hs.lower p (by have := h p hp; omega)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem SlopeSeq.rates (hs : SlopeSeq c) (hq : Fintype.card β = 3) {ω : ℝ}
    (h1 : 5947/10000 ≤ ω) (h2 : ω ≤ 7/10) :
    Rates c β 1 (100/263) (5947/10000) (448/10000) ω := by
  have hc := hs.matchSeq
  have hx : (300/263 : ℝ) = Fintype.card β * (100/263) := by rw [hq]; norm_num
  have hstep := hs.W_step hq
  refine ⟨⟨by norm_num, by norm_num, hstep, crossing_card_of hc fun k => ?_⟩, fun e k he _ => ?_,
    by norm_num, h1, by norm_num; linarith⟩
  · exact crossing_le_of hc (by norm_num) (by norm_num) hstep hx (r := 0) k
      (w := fun m => 3*(1+m)/2 + 1)
      (fun m _ => (Nat.zero_add _).trans_le (hs.lower (1+m) (by omega)))
      (sum_slope_le (a := 2) (b := 4) (by norm_num) (by norm_num)
        (by norm_num) (fun j => by omega)
        (fun j => by omega) (by norm_num))
  · exact crossing_le_of hc (by norm_num) (by norm_num) hstep hx k (w := fun m => 3*m/2)
      (fun m _ => hs.step e m he) sum_weights_le

/-- The gap for three letters if `|S| + 1` does not divide `c (|S| + 1)`. -/
theorem SlopeSeq.gap_of_not_dvd (hs : SlopeSeq c) (hq : Fintype.card β = 3) {S : List β} {o : β}
    (hS : Good c S) (ho : o ∉ S) (hL : 2 ≤ S.length) (hd : ¬ (S.length+1) ∣ c (S.length+1)) {k : ℕ}
    (hk : c (S.length+1) ≤ k) {f : ℝ} (hf : FeeLe c β (5947/10000) (S.length+1) k f) :
    (F c (o :: S ++ [o]) k : ℝ) + f ≤ F c (S ++ [o]) k := by
  have hc := hs.matchSeq
  have hl := hs.rates hq le_rfl (by norm_num)
  have hpair : PairLe c β (1/3) := by simpa [hq] using pairLe_inv hc hl
  obtain ⟨p, hpl, hp, hw, hn⟩ := exists_return hc hS ho
  obtain ⟨g, hg1, hg2, -, hg⟩ := visible_of_not_dvd ho hp
    (by have := hc.lt (show 1 ≤ S.length + 1 by omega); omega) (by rwa [hpl])
  let M := (range (S.length + 2 + p.length)).filter fun P => g + S.length + 1 ≤ P
  have hgM : g ∉ M := fun h => by have := (mem_filter.mp h).2; omega
  refine gap_of_visible hc hl hpl hw (hn o) (insert g M)
    (fun P => if P = g then (if g = 1 then 1 else 2) else 3*P/2 + 1 - g) (fun P d hv => ?_)
    (fun P => if P = g then 1/3 else (100/263)^(3*P/2 + 1 - g)) (fun P _ => ?_)
    (K := 1/3 + (100/263)^6/(1 - 100/263)) ?_ (by norm_num) hk hf
  · obtain ⟨a1, a2⟩ := hg P d hv
    obtain ⟨h1, h2, h3, -⟩ := hv
    simp only [List.length_append, List.length_cons] at h3
    have h4 := hs.lower P h1
    by_cases hPg : P = g
    · rw [ite_eq_left hPg]
      refine ⟨by rw [hPg]; exact mem_insert_self _ _, ?_⟩
      split <;> omega
    · rw [ite_eq_right hPg]
      exact ⟨mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩), by omega,
        by omega⟩
  · by_cases hPg : P = g
    · simp only [ite_eq_left hPg]
      by_cases hg : g = 1
      · exact Or.inr ⟨ite_eq_left hg, by rw [hPg, hg]; exact hpair.letterLe (by norm_num)⟩
      · rw [ite_eq_right hg]
        exact Or.inl (by norm_num)
    · simp only [ite_eq_right hPg]
      exact Or.inl le_rfl
  · have h4 : ∀ P ∈ M, P ≠ g := fun P hP h => hgM (h ▸ hP)
    rw [sum_insert hgM, ite_eq_left rfl,
      sum_congr rfl fun P hP => by rw [ite_eq_right (h4 P hP)]]
    refine add_le_add le_rfl (sum_pow_le (by norm_num) (by norm_num) M
      (fun P => 3*P/2 + 1 - g) 6 (fun a ha b hb h => ?_) fun a ha => ?_)
    · have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      omega
    · have := (mem_filter.mp ha).2
      omega

/-- The gap for three letters if `c N = 2 N` for `N = |S| + 1 ≤ 4`. -/
theorem SlopeSeq.gap_of_dvd (hs : SlopeSeq c) (hq : Fintype.card β = 3) {S D S' : List β} {o b : β}
    (hS : Good c S) (ho : o ∉ S) (hd : c (S.length+1) = 2*(S.length+1)) (hL3 : S.length ≤ 3)
    (hSb : S = D ++ b :: S') (hb : b ∉ S') (hS' : 1 ≤ S'.length) {k : ℕ}
    (hk : c (S.length+1) ≤ k) {f : ℝ} (hf : FeeLe c β (695/1000) (S.length+1) k f) :
    (F c (o :: S ++ [o]) k : ℝ) + f ≤ F c (S ++ [o]) k := by
  have hc := hs.matchSeq
  have hL : S.length = D.length + (S'.length + 1) := by simp [hSb]
  have hc2 := (hs.aligned _ hd).1
  obtain ⟨p, hpl, hp, hw, hn⟩ := exists_return hc hS ho
  let M := (range (S.length + 2 + p.length)).filter fun P => S.length + 3 ≤ P
  have hdis : Disjoint (Icc 2 S.length) M := by
    rw [disjoint_left]
    intro P h1 h2
    have := (mem_Icc.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  refine gap_of_visible hc (hs.rates hq (by norm_num) (by norm_num)) hpl hw (hn b)
    (Icc 2 S.length ∪ M)
    (fun P => if P ≤ S.length then 2*(P-1) else P - S.length) (fun P d hv => ?_) _
    (fun _ _ => Or.inl le_rfl)
    (K := ((100/263)^2)^1/(1 - (100/263)^2) + (100/263)^3/(1 - 100/263)) ?_ (by norm_num) hk hf
  · have a1 := visible_of_dvd ho hp (by rw [hpl, hd]; exact Dvd.intro_left 2 rfl) hSb hb hv
    obtain ⟨h1, h2, h3, -⟩ := hv
    simp only [List.length_append, List.length_cons] at h3
    rcases a1 with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
    · have := hc2 P (by omega)
      rw [ite_eq_left a2]
      exact ⟨mem_union_left _ (mem_Icc.mpr ⟨by omega, a2⟩), by omega, by omega⟩
    · have := hs.lower P h1
      rw [ite_eq_right (by omega)]
      exact ⟨mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩), by omega,
        by omega⟩
  · rw [sum_union hdis]
    refine add_le_add ?_ ?_
    · calc _ = ∑ P ∈ Icc 2 S.length, ((100/263 : ℝ)^2)^(P-1) := by
            refine sum_congr rfl fun P hP => ?_
            rw [ite_eq_left (mem_Icc.mp hP).2, pow_mul]
        _ ≤ _ := by
            refine sum_pow_le (by norm_num) (by norm_num) _ (fun P => P-1) 1
              (fun a ha b hb h => ?_) fun a ha => ?_
            · have := (mem_Icc.mp ha).1
              have := (mem_Icc.mp hb).1
              omega
            · have := (mem_Icc.mp ha).1
              omega
    · calc _ = ∑ P ∈ M, (100/263 : ℝ)^(P - S.length) := by
            refine sum_congr rfl fun P hP => ?_
            have := (mem_filter.mp hP).2
            rw [ite_eq_right (by omega)]
        _ ≤ _ := by
            refine sum_pow_le (by norm_num) (by norm_num) M (fun P => P - S.length) 3
              (fun a ha b hb h => ?_) fun a ha => ?_
            · have := (mem_filter.mp ha).2
              have := (mem_filter.mp hb).2
              omega
            · have := (mem_filter.mp ha).2
              omega

end PowerFree
