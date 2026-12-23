module

public import PowerFree.SecondPayer

@[expose] public section

/-!
# Two letters

Here the match sequences have steps of at least 3. The word `S` between two letters `o` is a run
`a … a` with `|S| ≤ c 1`, and period 1 costs at most `1/2` by `pairLe_inv`. If `|S| < c 1`, the gap
comes from period `|S| + 1` (`gap_two_of_not_dvd`, `gap_two_of_dvd`). If `|S| = c 1` and `|S| + 1`
divides `c (|S| + 1)`, it comes from period `|S| + 2`, and the two shortest kinds of powers are left
to the second payer. If instead `|S| + 3` divides `c (|S| + 3) + 1`, the gap comes from period
`|S| + 3`. The word after the second payer is a run of at most three letters (`Late.run`).
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (suf suf_suffix suf_card suf_max card_mono)

variable {α β : Type} {c : ℕ → ℕ} {lam φ κ ω : ℝ}

/-! ## The second payer -/

theorem Late.run {long : List α → Prop} {m P : ℕ} {w v u : List α} {t z : α} {Y Z : List α}
    (h : Late c 2 long m w v t u z Y Z P) : (suf 1 v).length ≤ 1 + (Y ++ Z).length := by
  obtain ⟨G, o, -, -, h1, h2, -⟩ := h.dec.fresh.split (by omega)
  obtain ⟨X, hX⟩ := suf_suffix 1 u
  obtain ⟨D, b, hD⟩ := List.eq_nil_or_concat (suf 1 u) |>.resolve_left (by
    intro h0
    rw [show 2 - 1 = 1 from rfl, h0] at h1
    simp at h1)
  have hbz : b ≠ z := by
    rintro rfl
    exact h2 (by rw [show 2 - 1 = 1 from rfl, hD]; simp)
  by_contra hn
  have h3 : b :: z :: (Y ++ Z) <:+ suf 1 v := by
    refine List.suffix_of_suffix_length_le (l₃ := v) ?_ (suf_suffix 1 v) (by
      simp only [List.length_cons]; omega)
    refine ⟨X ++ D, ?_⟩
    rw [h.second.pre, ← hX, hD]
    simp
  have h4 : ([b, z] : List α).toFinset ⊆ (b :: z :: (Y ++ Z)).toFinset := by
    intro a ha
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    tauto
  have h5 := card_le_card h4
  rw [List.toFinset_card_of_nodup (by simp [hbz])] at h5
  have h6 := card_mono h3
  have h7 := suf_card 1 v
  simp only [List.length_cons, List.length_nil] at h5
  omega

/-- The letters left after a short power, if `S` has the length `c 1`. -/
theorem Late.left_two (hc : MatchSeq c 3) {long : List α → Prop} {m P : ℕ} {w v u : List α}
    {t z : α} {Y Z : List α} (h : Late c 2 long m w v t u z Y Z P)
    (hu : (suf 1 u).length = c 1) (hm : m ≤ 3 * c 1) :
    v.length + 1 + (c ((suf 1 v).length + 1) + (3 * c 1 - m)) ≤ w.length := by
  have h1 := h.run
  have h2 := h.second.len
  have h3 := h.le
  have h4 := h.dec.length
  have h5 := congrArg List.length h.second.pre
  have h6 := hc.two_le
  simp only [show 2 - 1 = 1 from rfl, List.length_append, List.length_cons] at h1 h2 h3 h5
  have h7 := hc.add_mul_le (show 1 ≤ (suf 1 v).length + 1 by omega) (P - ((suf 1 v).length + 1))
  rw [show (suf 1 v).length + 1 + (P - ((suf 1 v).length + 1)) = P by omega] at h7
  omega

variable [Fintype β] [Inhabited β]

/-! ## Constants -/

/-- Numerical conditions for two letters with `c 1 ≥ k`. The second payer pays for periods up to
`|S| + 1 + m`. Such a power leaves `s` letters more than the unit of the fee. -/
structure TwoConstants (k m s : ℕ) (lam φ κ ω : ℝ) : Prop where
  pos : 0 < lam
  lt_one : lam < 1
  start : 1/lam + 1/2^(k-1) ≤ 2
  growth : 1/lam + lam^k + lam^(k+2)/(1 - lam^3) ≤ 2
  mul_lt : 2*lam^4 < 1
  first : feeRate 2 3 lam ≤ φ
  crossing : lam^k * φ ≤ κ
  second : φ + ((m+1)^2/4 : ℕ)*lam^s ≤ ω
  old_letter : lam^3 * ω + φ + κ + lam^3/(1-lam) ≤ 1
  return_letter : ω + κ + lam^3/(1-lam) ≤ 1
  long_word : farRate 2 3 m lam ≤ 1 - κ - (lam + (lam^2)^4/(1 - lam^2))

theorem TwoConstants.rates {k m s : ℕ} (hl : TwoConstants k m s lam φ κ ω) (hc : MatchSeq c 3)
    (hk : 1 ≤ k) (hk1 : k ≤ c 1) (hq : Fintype.card β = 2) : Rates c β 3 lam φ κ ω := by
  have h0 := hl.pos
  have h1 := hl.lt_one
  have h2 : (Fintype.card β : ℝ) * lam^(3+1) < 1 := by rw [hq]; exact_mod_cast hl.mul_lt
  have h3 : lam^3 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hφ : feeRate (Fintype.card β) 3 lam ≤ φ := by rw [hq]; exact hl.first
  have hstep : ∀ j, (W c β j : ℝ) ≤ lam * W c β (j+1) := by
    have h5 : lam^(c 1) ≤ lam^k := pow_le_pow_of_le_one h0.le h1.le hk1
    have h6 : 1/(2:ℝ)^(c 1 - 1) ≤ 1/2^(k-1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have h7 := hl.start
    have h8 := hl.growth
    refine W_step_run hc h0 ?_ (T := lam^(k+2)/(1 - lam^3)) (fun s h => ?_) ?_
    · rw [hq]
      push_cast
      linarith
    · calc _ ≤ ∑ p ∈ s, lam^(k+2) * (lam^3)^(p-2) := by
            refine sum_le_sum fun p hp => ?_
            have h9 := h p hp
            have h10 := hc.add_mul_le le_rfl (p-1)
            rw [show 1 + (p-1) = p by omega] at h10
            rw [← pow_mul, ← pow_add]
            exact pow_le_pow_of_le_one h0.le h1.le (by omega)
        _ = lam^(k+2) * ∑ p ∈ s, (lam^3)^(p-2) := by rw [mul_sum]
        _ ≤ lam^(k+2) * ((lam^3)^0/(1 - lam^3)) := by
            refine mul_le_mul_of_nonneg_left (sum_pow_le (by positivity) h3 s
              (fun p => p-2) 0 (fun a ha b hb h9 => ?_) (by simp)) (by positivity)
            have := h a ha
            have := h b hb
            omega
        _ = _ := by rw [pow_zero]; ring
    · rw [hq]
      push_cast
      linarith
  have hφ0 : 0 ≤ φ := (feeRate_nonneg h0 h1 h2 (by norm_num)).trans hφ
  refine ⟨⟨h0, h1, hstep, crossing_card_of hc fun j => ?_⟩, fun e j he h => ?_, hφ0, ?_,
    hl.old_letter⟩
  · exact (crossing_one_le hc h0 h1 hstep h2 hk1 j).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hφ (by positivity)).trans hl.crossing) (by positivity))
  · exact (crossing_le_feeRate hc h0 h1 hstep h2 he h).trans
      (mul_le_mul_of_nonneg_right hφ (by positivity))
  · have := hl.second
    have : 0 ≤ ((m+1)^2/4 : ℕ)*lam^s := by positivity
    linarith

/-! ## Gaps -/

/-- The gap for two letters if `|S| + 1` does not divide `c (|S| + 1)`. -/
theorem gap_two_of_not_dvd (hc : MatchSeq c 3) (hl : Rates c β 3 lam φ κ ω) (h4 : 4 ≤ c 1)
    (hr : ω + κ + lam^3/(1-lam) ≤ 1) {S : List β} {o : β} (hS : Good c S) (ho : o ∉ S)
    (hd : ¬ (S.length+1) ∣ c (S.length+1)) {k : ℕ} (hk : c (S.length+1) ≤ k) {f : ℝ}
    (hf : FeeLe c β ω (S.length+1) k f) :
    (F c (o :: S ++ [o]) k : ℝ) + f ≤ F c (S ++ [o]) k := by
  obtain ⟨p, hpl, hp, hw, hn⟩ := exists_return hc hS ho
  obtain ⟨g, hg1, hg2, -, hg⟩ := visible_of_not_dvd ho hp
    (by have := hc.lt (show 1 ≤ S.length + 1 by omega); omega) (by rwa [hpl])
  refine gap_of_visible hc hl hpl hw (hn o)
    ((range (S.length + 2 + p.length)).filter fun P => g ≤ P) (fun P => 3*P + 1 - g)
    (fun P d hv => ?_) _ (fun _ _ => Or.inl le_rfl)
    (sum_pow_le hl.pos.le hl.lt_one _ _ 3 (fun a ha b hb h => ?_) fun a ha => ?_) hr hk hf
  · have h5 := hg P d hv
    obtain ⟨h1, h2, h3, -⟩ := hv
    simp only [List.length_append, List.length_cons] at h3
    have h6 := hc.add_mul_le le_rfl (P-1)
    rw [show 1 + (P-1) = P by omega] at h6
    exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega, by omega⟩
  · have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega
  · have := (mem_filter.mp ha).2
    omega

/-- The gap for two letters if `|S| + 1` divides `c (|S| + 1)` and `|S| < c 1`. Here `S o` is
followed by further copies of `S o` and at last by one letter of `S` too many. -/
theorem gap_two_of_dvd (hc : MatchSeq c 3) (hl : Rates c β 3 lam φ κ ω) (hq : Fintype.card β = 2)
    {S : List β} {o : β} (hS : Good c S) (ho : o ∉ S) (hL : 1 ≤ S.length) (hL' : S.length < c 1)
    (hd : (S.length+1) ∣ c (S.length+1))
    (hr : ω + κ + (1/2 + (∑ P ∈ Icc 2 S.length, lam^(4*P-3) + lam^(3*S.length+4)/(1-lam^3))) ≤ 1)
    {k : ℕ} (hk : c (S.length+1) ≤ k) {f : ℝ} (hf : FeeLe c β ω (S.length+1) k f) :
    (F c (o :: S ++ [o]) k : ℝ) + f ≤ F c (S ++ [o]) k := by
  have h0 := hl.pos
  have hpair : PairLe c β (1/2) := by simpa [hq] using pairLe_inv hc hl
  obtain ⟨D, a, hSa⟩ := List.eq_nil_or_concat S |>.resolve_left (by rintro rfl; simp at hL)
  obtain ⟨p, hpl, hp, hw, hn⟩ := exists_return hc hS ho
  let M := (range (S.length + 2 + p.length)).filter fun P => S.length + 2 ≤ P
  have hdis : Disjoint (Icc 2 S.length) M := by
    rw [disjoint_left]
    intro P h1 h2
    have := (mem_Icc.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  have h1M : 1 ∉ Icc 2 S.length ∪ M := by
    intro h
    rcases mem_union.mp h with h | h
    · have := (mem_Icc.mp h).1
      omega
    · have := (mem_filter.mp h).2
      omega
  refine gap_of_visible hc hl hpl hw (hn a) (insert 1 (Icc 2 S.length ∪ M))
    (fun P => if P ≤ S.length then 4*P-3 else 3*P-2) (fun P d hv => ?_)
    (fun P => if P = 1 then 1/2 else if P ≤ S.length then lam^(4*P-3) else lam^(3*P-2))
    (fun P _ => ?_) ?_ hr hk hf
  · have h5 := visible_of_dvd ho hp (by rwa [hpl]) (S' := []) (by simpa using hSa) (by simp) hv
    obtain ⟨h1, h2, h3, -⟩ := hv
    simp only [List.length_append, List.length_cons, List.length_nil] at h3 h5
    have h6 := hc.add_mul_le le_rfl (P-1)
    rw [show 1 + (P-1) = P by omega] at h6
    simp only [mem_insert, mem_union, mem_Icc]
    rcases h5 with ⟨-, h7, h8⟩ | ⟨h7, h8⟩
    · rw [ite_eq_left h7]
      exact ⟨by omega, by omega, by omega⟩
    · rw [ite_eq_right (by omega)]
      exact ⟨Or.inr (Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩)), by omega,
        by omega⟩
  · by_cases hP : P = 1
    · subst hP
      exact Or.inr ⟨ite_eq_left hL, by
        simp only [ite_true]
        exact hpair.letterLe (by norm_num)⟩
    · refine Or.inl (le_of_eq ?_)
      simp only [ite_eq_right hP]
      split <;> rfl
  · rw [sum_insert h1M, sum_union hdis, ite_eq_left rfl]
    refine add_le_add le_rfl (add_le_add (sum_le_sum fun P hP => ?_) ?_)
    · obtain ⟨h1, h2⟩ := mem_Icc.mp hP
      rw [ite_eq_right (by omega), ite_eq_left h2]
    · have h3 : lam^3 < 1 := pow_lt_one₀ h0.le hl.lt_one (by norm_num)
      calc _ = ∑ P ∈ M, lam^(3*S.length+4) * (lam^3)^(P - (S.length+2)) := by
            refine sum_congr rfl fun P hP => ?_
            have := (mem_filter.mp hP).2
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ← pow_mul, ← pow_add]
            congr 1; omega
        _ = lam^(3*S.length+4) * ∑ P ∈ M, (lam^3)^(P - (S.length+2)) := by rw [mul_sum]
        _ ≤ lam^(3*S.length+4) * ((lam^3)^0/(1-lam^3)) := by
            refine mul_le_mul_of_nonneg_left (sum_pow_le (by positivity) h3 M
              (fun P => P - (S.length+2)) 0 (fun a ha b hb h => ?_) (by simp)) (by positivity)
            have := (mem_filter.mp ha).2
            have := (mem_filter.mp hb).2
            omega
        _ = _ := by rw [pow_zero]; ring

/-! ## The comparison -/

/-- **Two letters.** The condition `hd` says that a long `S` can use period `|S| + 2` or `|S| + 3`,
and `hr` that the fee is covered if `|S| < c 1`. -/
theorem treeBound_two {k m s : ℕ} (hl : TwoConstants k m s lam φ κ ω) (hc : MatchSeq c 3)
    (hk : 1 ≤ k) (hk1 : k ≤ c 1) (hm : 2 ≤ m) (hm1 : m < c 1) (hs : s + m ≤ 3 * c 1)
    (h4 : (4 ≤ c 1 ∧ farRate 2 3 m lam ≤ lam^3 * (1 - κ - (lam + (lam^2)^4/(1 - lam^2)))) ∨
      ∀ N, N ∣ c N) (hd : (c 1 + 1) ∣ c (c 1 + 1) → LongStep c 3 (c 1 + 1))
    (hr : ∀ L, 1 ≤ L → L < c 1 →
      ω + κ + (1/2 + (∑ P ∈ Icc 2 L, lam^(4*P-3) + lam^(3*L+4)/(1-lam^3))) ≤ 1)
    (hq : Fintype.card β = 2) : TreeBound c β α := by
  have hl' := hl.rates (β := β) hc hk hk1 hq
  have h0 := hl.pos
  have h2 : lam^2 < 1 := pow_lt_one₀ h0.le hl.lt_one two_ne_zero
  have hrun : ∀ S : List β, S.toFinset.card = 1 → Good c S → 1 ≤ S.length ∧ S.length ≤ c 1 := by
    intro S hcard hS
    obtain ⟨a, ha⟩ := card_eq_one.mp hcard
    refine ⟨hcard ▸ List.toFinset_card_le S, hS.length_le (a := a) fun x hx => ?_⟩
    rw [← List.mem_toFinset, ha] at hx
    exact mem_singleton.mp hx
  refine treeBound_of_payers hc hl' hq.ge m
    (fun u => (suf 1 u).length = c 1 ∧ (c 1 + 1) ∣ c (c 1 + 1)) (ψ := ((m+1)^2/4 : ℕ)*lam^s)
    hl.second
    (fun h => ?_) (fun Ω u z Y Z P h => ?_) (fun u e o hS ho hcard hinj hcase k f hk hf => ?_)
    fun u e o hS ho hcard hlong k => ?_
  · rw [hq] at h ⊢
    have := h.left_two hc h.isLong.1 (by omega)
    simp only [show 2 - 1 = 1 from rfl]
    omega
  · refine Late.sum_le hl' (by omega) Ω u z Y Z P h fun w hw => ?_
    have h1 := (h w hw).2
    rw [hq] at h1 ⊢
    have := h1.left_two hc h1.isLong.1 (by omega)
    simp only [show 2 - 1 = 1 from rfl]
    omega
  · simp only [hq, show 2 - 1 = 1 from rfl] at hS ho hcard hcase hk hf ⊢
    obtain ⟨hS1, hS2⟩ := hrun _ hcard hS
    by_cases hdv : (((suf 1 u).map e).length + 1) ∣ c (((suf 1 u).map e).length + 1)
    · have hlt : ((suf 1 u).map e).length < c 1 := by
        refine lt_of_le_of_ne hS2 fun h => ?_
        rw [h] at hdv
        rw [List.length_map] at h
        rcases hcase with hn | ⟨w, t, u', z, Y, Z, P, g⟩
        · exact hn ⟨h, hdv⟩
        · have h5 := g.run
          have h6 := g.second.len
          have h7 := g.le
          rw [List.length_append] at h5
          omega
      exact gap_two_of_dvd hc hl' hq hS ho hS1 hlt hdv (hr _ hS1 hlt) hk hf
    · exact gap_two_of_not_dvd hc hl' (h4.resolve_right fun h => hdv (h _)).1 hl.return_letter hS ho
        hdv hk hf
  · have hmul : (Fintype.card β : ℝ) * lam^(3+1) < 1 := by rw [hq]; exact_mod_cast hl.mul_lt
    have hlen : ((suf (Fintype.card β - 1) u).map e).length = c 1 := by
      rw [List.length_map, hq]; exact hlong.1
    have h5 := hc.step 1 le_rfl
    norm_num at h5
    refine gap_long hc hl' hmul hS ho (by omega) (by omega) (by rw [hlen]; exact hd hlong.2) hm
      (fun P => 2*P) (fun P hP => ?_) (fun P Q hQ hP => ?_) (K := (lam^2)^4/(1-lam^2))
      (fun M hM => ?_) (by rw [hq]; exact hl.long_word) ?_ k
    · have h6 := hc.add_mul_le le_rfl (P-1)
      rw [show 1 + (P-1) = P by omega] at h6
      omega
    · have h6 := hc.add_mul_le hQ (P-Q)
      rw [show Q + (P-Q) = P by omega] at h6
      omega
    · simp only [pow_mul]
      exact sum_pow_le (by positivity) h2 M (fun P => P) 4 (fun _ _ _ _ h => h) fun P hP => by
        have := hM P hP
        omega
    · rcases h4 with ⟨-, h4⟩ | h4
      · right
        rw [hcard, hq]
        simpa using h4
      · exact Or.inl (h4 _)

theorem farRate_three (q μ : ℕ) (lam : ℝ) : farRate q μ 3 lam =
    1/((1 - lam^μ) * (1 - q*lam^(μ+1))) - (1 + lam^μ + q*lam^(μ+1) + (lam^μ)^2 +
      lam^μ * (q*lam^(μ+1)) + (q*lam^(μ+1))^2) := by
  have h : (range 3 ×ˢ range 3).filter (fun x => x.1 + x.2 < 3) =
      {(0,0), (1,0), (0,1), (2,0), (1,1), (0,2)} := by decide
  unfold farRate
  rw [h, sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_insert (by simp),
    sum_insert (by simp), sum_singleton]
  ring

/-- Two letters and `c 1 ≥ 4`. -/
theorem treeBound_two_of_four_le (hc : MatchSeq c 3) (h4 : 4 ≤ c 1)
    (hd : (c 1 + 1) ∣ c (c 1 + 1) → LongStep c 3 (c 1 + 1)) (hq : Fintype.card β = 2) :
    TreeBound c β α := by
  have hl : TwoConstants 4 3 9 (8/15) (2134/10000) (173/10000) (2274/10000) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [feeRate, farRate_three]
  refine treeBound_two hl hc (by norm_num) h4 (by omega) (by omega) (by omega)
    (Or.inl ⟨h4, by norm_num [farRate_three]⟩) hd (fun L hL _ => ?_) hq
  have h1 : ∑ P ∈ Icc 2 L, (8/15 : ℝ)^(4*P-3) ≤ (8/15)^5/(1 - 8/15) := by
    refine sum_pow_le (by norm_num) (by norm_num) _ (fun P => 4*P-3) 5 (fun a ha b hb h => ?_)
      fun a ha => ?_
    · have := (mem_Icc.mp ha).1
      have := (mem_Icc.mp hb).1
      omega
    · have := (mem_Icc.mp ha).1
      omega
  have h2 : (8/15 : ℝ)^(3*L+4)/(1 - (8/15)^3) ≤ (8/15)^7/(1 - (8/15)^3) :=
    div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      (by norm_num)
  have h3 : (2274/10000 : ℝ) + 173/10000 +
      (1/2 + ((8/15)^5/(1 - 8/15) + (8/15)^7/(1 - (8/15)^3))) ≤ 1 := by norm_num
  linarith

theorem twoConstants_three :
    TwoConstants 3 2 7 (25/43) (3171/10000) (624/10000) (3621/10000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [feeRate, farRate_two]

/-- Two letters and fourth powers. -/
theorem treeBound_two_four (hq : Fintype.card β = 2) : TreeBound (fun p => 3 * p) β α := by
  have hl := twoConstants_three
  have hc : MatchSeq (fun p => 3 * p) 3 := ⟨by norm_num, by norm_num, fun p _ => by omega⟩
  refine treeBound_two hl hc (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (Or.inr fun N => Nat.dvd_mul_left _ _) (fun _ => Or.inl (Nat.dvd_mul_left _ _))
    (fun L hL hL' => ?_) hq
  obtain rfl | rfl : L = 1 ∨ L = 2 := by omega
  · norm_num
  · norm_num

/-- **Two letters and all exponents** from 4 on. -/
theorem ExponentSeq.treeBound_two {a : ℝ} (h : ExponentSeq a c) (ha : 3 ≤ a) :
    TreeBound c (Fin 2) α := by
  have ha' : ((3:ℕ):ℝ) ≤ a := by exact_mod_cast ha
  have hc := h.matchSeq (by norm_num) ha'
  have h1 : a ≤ c 1 := by simpa using h.le 1
  have h3 : 3 ≤ c 1 := by exact_mod_cast ha.trans h1
  rcases Nat.eq_or_lt_of_le h3 with h4 | h4
  · -- the exponent is 4, and only powers of exponent 4 and more are forbidden
    rw [← h4] at h1
    have h5 : ∀ p, c p = 3 * p := by
      intro p
      induction p with
      | zero =>
        have := h.step 3 0 ha'
        rw [Nat.zero_add] at this
        omega
      | succ p ih =>
        have := h.step 3 p ha'
        have := h.step_le 3 p h1
        omega
    rw [funext h5]
    exact treeBound_two_four (Fintype.card_fin 2)
  · exact treeBound_two_of_four_le hc h4 (fun hd => (h.longStep (by norm_num) ha' (by omega) hd).2)
      (Fintype.card_fin 2)

end PowerFree
