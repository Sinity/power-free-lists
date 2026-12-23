module

public import PowerFree.Main

@[expose] public section

/-!
# Constants, exponents and overlaps

The numerical conditions hold for `q ≥ 4` with steps at least 1, and for `q = 3` with steps at
least 2. An exponent `β` gives the match sequence `⌈(β-1) p⌉` if powers of exponent `β` are
forbidden, and `⌊(β-1) p⌋ + 1` if only larger ones are. The number `N` can divide `c N` for
large `N` only if `β` is an integer or just below one.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (mem_wordsOf mem_continuations)

variable {α : Type} {c : ℕ → ℕ} {μ : ℕ} {lam : ℝ}

/-! ## Constants -/

theorem constants_large {q : ℕ} (hq : 4 ≤ q) : Constants q 1 (1/((q:ℝ) - 2/5)) := by
  have hq' : (4:ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1/((q:ℝ) - 2/5) := ⟨_, rfl⟩
  rw [← hx]
  have hb : (0:ℝ) < q - 2/5 := by linarith
  have h0 : 0 < x := by rw [hx]; positivity
  have hqx : (q:ℝ) * x = 1 + 2/5 * x := by
    have : x * (q - 2/5) = 1 := by rw [hx]; exact one_div_mul_cancel hb.ne'
    linear_combination this
  have h1 : x ≤ 5/18 := by nlinarith
  have hinv : 1/x = q - 2/5 := by rw [hx, one_div_one_div]
  have hx2 : x^2 ≤ 25/324 := by nlinarith
  have hx3 : x^3 ≤ 125/5832 := by
    calc x^3 = x^2 * x := by ring
      _ ≤ 25/324 * (5/18) := mul_le_mul hx2 h1 h0.le (by norm_num)
      _ = _ := by norm_num
  have hρ : (q:ℝ) * x^2 ≤ 25/81 := by
    have : (q:ℝ) * x^2 = x + 2/5 * x^2 := by
      calc _ = q * x * x := by ring
        _ = _ := by rw [hqx]; ring
    linarith
  have hφ : feeRate q 1 x ≤ 405/728 := by
    unfold feeRate
    rw [pow_one]
    change x / ((1 - x) * (1 - q*x^2)) ≤ _
    rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have : (13/18:ℝ) * (56/81) ≤ (1-x) * (1 - q*x^2) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  have hφ0 : 0 ≤ feeRate q 1 x := by
    unfold feeRate
    rw [pow_one]
    change 0 ≤ x / ((1 - x) * (1 - q*x^2))
    exact div_nonneg h0.le (mul_nonneg (by linarith) (by linarith))
  have hx6 : x^6 ≤ (125/5832)^2 := by
    calc x^6 = (x^3)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hx3 2
  have hB : feeBound q 1 x ≤ 405/728 + 2 * (125/5832)^2 := by
    unfold feeBound
    linarith
  have hB0 : 0 ≤ feeBound q 1 x := by
    unfold feeBound
    positivity
  have h2 : x/(1-x^2) ≤ 90/299 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h3 : x^3/(1-x) ≤ 125/4212 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨h0, by linarith, ?_, show (q:ℝ) * x^2 < 1 by linarith, ?_, ?_⟩
  · rw [hinv, pow_one]
    have : x/(1-x) ≤ 2/5 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  · have h4 : (1 + x^2) * feeRate q 1 x ≤ (1 + 25/324) * (405/728) :=
      mul_le_mul (by linarith) hφ hφ0 (by norm_num)
    have h5 : x^1 * feeBound q 1 x ≤ 5/18 * (405/728 + 2 * (125/5832)^2) :=
      mul_le_mul (by linarith) hB hB0 (by norm_num)
    norm_num at h4 h5 ⊢
    linarith
  · have h4 : x^2 * feeRate q 1 x ≤ 25/324 * (405/728) :=
      mul_le_mul hx2 hφ hφ0 (by norm_num)
    norm_num at h4 hB ⊢
    linarith

theorem constants_three : Constants 3 2 (2/5) := by
  constructor <;> norm_num [feeBound, feeRate]

theorem treeBound_large (hc : MatchSeq c 1) {q : ℕ} [NeZero q] (hq : 4 ≤ q)
    (hd : ∀ N, c (q - 1) + (q - 1) ≤ N → ¬ N ∣ c N) : TreeBound c (Fin q) α :=
  treeBound_of_not_dvd hc (by simpa using constants_large hq) (by simp; omega) (by simpa using hd)

theorem treeBound_three (hc : MatchSeq c 2) (hd : ∀ N, c 2 + 2 ≤ N → ¬ N ∣ c N) :
    TreeBound c (Fin 3) α :=
  treeBound_of_not_dvd hc (by simpa using constants_three) (by simp) (by simpa using hd)

/-! ## Counting paths -/

/-- The theorem in terms of sets of words. -/
theorem trees {q : ℕ} [NeZero q] (hc : MatchSeq c μ) (hT : TreeBound c (Fin q) α) (n : ℕ)
    (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} ≤
      Set.ncard {w | (w.length = n ∧ ∀ u a v, w = u ++ a :: v → a ∈ choices u) ∧ Good c w} := by
  refine (le_of_eq ?_).trans ((adaptive hc hT n h).trans (le_of_eq ?_))
  · unfold wordCount F
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  · unfold countFrom
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp only [Finset.coe_filter, mem_continuations, LargeLists.Path, List.nil_append]

/-! ## Factors with a period -/

/-- A word is good if every factor with period `p` is shorter than `p + c p`. -/
theorem good_iff_factor {w : List α} : Good c w ↔ ∀ v, v <:+: w → ∀ p, 0 < p →
    (∀ i, i + p < v.length → v[i]? = v[i+p]?) → v.length < p + c p := by
  constructor
  · rintro h v ⟨x, y, rfl⟩ p hp hv
    by_contra hn
    refine h.infix 0 p ⟨hp, by omega, fun i hi => ?_⟩
    rw [Nat.zero_add, Nat.zero_add, Nat.add_comm p i]
    exact hv i (by omega)
  · intro h s p hP
    have hl := hP.2.1
    have hlen : ((w.drop s).take (p + c p)).length = p + c p := by
      rw [List.length_take, List.length_drop]
      omega
    refine absurd (h ((w.drop s).take (p + c p)) ((List.take_prefix _ _).isInfix.trans
      (List.drop_suffix _ _).isInfix) p hP.1 fun i hi => ?_) (by omega)
    rw [hlen] at hi
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt hi, List.getElem?_drop,
      List.getElem?_drop, hP.2.2 i (by omega)]
    congr 1; omega

theorem good_ceil_iff {β : ℝ} (hβ : 1 ≤ β) {w : List α} :
    Good (fun p => ⌈(β-1)*p⌉₊) w ↔ ∀ v, v <:+: w → ∀ p, 0 < p →
      (∀ i, i + p < v.length → v[i]? = v[i+p]?) → (v.length : ℝ) < β * p := by
  rw [good_iff_factor]
  refine forall₂_congr fun v _ => forall₂_congr fun p _ => imp_congr_right fun _ => ?_
  rw [← not_le, ← not_le, not_iff_not]
  constructor
  · intro h
    have h1 : ((p + ⌈(β-1)*p⌉₊ : ℕ) : ℝ) ≤ v.length := by exact_mod_cast h
    have h2 := Nat.le_ceil ((β-1)*p)
    push_cast at h1
    linarith
  · intro h
    have h1 : (p:ℝ) ≤ v.length := by nlinarith [Nat.cast_nonneg (α := ℝ) p]
    have h2 : p ≤ v.length := by exact_mod_cast h1
    have h3 : ⌈(β-1)*p⌉₊ ≤ v.length - p := by
      rw [Nat.ceil_le, Nat.cast_sub h2]
      linarith
    omega

theorem good_floor_iff {β : ℝ} (hβ : 1 ≤ β) {w : List α} :
    Good (fun p => ⌊(β-1)*p⌋₊ + 1) w ↔ ∀ v, v <:+: w → ∀ p, 0 < p →
      (∀ i, i + p < v.length → v[i]? = v[i+p]?) → (v.length : ℝ) ≤ β * p := by
  rw [good_iff_factor]
  refine forall₂_congr fun v _ => forall₂_congr fun p _ => imp_congr_right fun _ => ?_
  have h0 : 0 ≤ (β-1)*p := mul_nonneg (by linarith) (Nat.cast_nonneg p)
  constructor
  · intro h
    have h1 : (v.length : ℝ) ≤ ((p + ⌊(β-1)*p⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast (show v.length ≤ p + ⌊(β-1)*p⌋₊ by omega)
    have h2 := Nat.floor_le h0
    push_cast at h1
    linarith
  · intro h
    rcases Nat.lt_or_ge v.length p with h2 | h2
    · omega
    · have h3 : v.length - p ≤ ⌊(β-1)*p⌋₊ := by
        apply Nat.le_floor
        rw [Nat.cast_sub h2]
        linarith
      omega

theorem good_overlap_iff {w : List α} :
    Good (fun p => p + 1) w ↔ ∀ x a u y, w ≠ x ++ a :: u ++ a :: u ++ a :: y := by
  constructor
  · rintro h x a u y rfl
    have h1 : Good (fun p => p + 1) ((a :: u) ++ ((a :: u) ++ [a])) := by
      refine Good.infix (x := x) (y := y) ?_
      simpa using h
    refine h1 0 (a :: u).length ⟨by simp, by simp; omega, fun i hi => ?_⟩
    replace hi : i < (a :: u).length + 1 := hi
    rw [Nat.zero_add, Nat.zero_add, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    rcases Nat.lt_or_ge i (a :: u).length with h2 | h2
    · rw [List.getElem?_append_left h2, List.getElem?_append_left h2]
    · obtain rfl : i = (a :: u).length := by omega
      rw [List.getElem?_append_right le_rfl, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
  · intro h s p hP
    have hl := hP.2.1
    have hp := hP.1
    simp only at hl
    obtain ⟨v, hv⟩ : ∃ v, v = w.drop s := ⟨_, rfl⟩
    have hvl : v.length = w.length - s := by rw [hv, List.length_drop]
    have hm : ∀ i < p + 1, v[i]? = v[p+i]? := by
      intro i hi
      rw [hv, List.getElem?_drop, List.getElem?_drop, ← Nat.add_assoc]
      exact hP.2.2 i hi
    obtain ⟨a, v', rfl⟩ : ∃ a v', v = a :: v' :=
      List.exists_cons_of_length_pos (by omega)
    have h1 : ((a :: v').drop p).take p = (a :: v').take p := by
      apply List.ext_getElem?
      intro i
      rcases Nat.lt_or_ge i p with hi | hi
      · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, List.getElem?_drop,
          hm i (by omega)]
      · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
          List.getElem?_eq_none (by rw [List.length_take]; omega)]
    have h2 : ((a :: v').drop p).drop p = a :: (a :: v').drop (p+p+1) := by
      rw [List.drop_drop, List.drop_eq_getElem_cons (by omega)]
      congr 1
      have h3 := (hm 0 (by omega)).trans (hm p (by omega))
      rw [List.getElem?_eq_getElem (i := p+p) (by omega)] at h3
      exact (Option.some.inj h3).symm
    have h4 : (a :: v').take p = a :: v'.take (p-1) := by
      obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p-1, by omega⟩
      simp
    refine h (w.take s) a (v'.take (p-1)) ((a :: v').drop (p+p+1)) ?_
    rw [← h2, ← h4]
    conv_rhs => rw [List.append_assoc, List.append_assoc]
    conv_rhs => enter [2, 2, 1]; rw [← h1]
    rw [List.take_append_drop, List.take_append_drop, hv, List.take_append_drop]

/-! ## Match sequences of exponents -/

theorem matchSeq_ceil {a : ℝ} (hμ : 1 ≤ μ) (h1 : 1 < a) (h2 : (μ:ℝ) ≤ a) :
    MatchSeq (fun p => ⌈a*p⌉₊) μ := by
  refine ⟨hμ, ?_, fun p _ => ?_⟩
  · have : 1 < ⌈a*(1:ℕ)⌉₊ := by
      rw [Nat.lt_ceil]
      simpa using h1
    exact this
  · rw [← Nat.ceil_add_natCast (mul_nonneg (by linarith) (Nat.cast_nonneg p))]
    apply Nat.ceil_mono
    push_cast
    linarith

theorem matchSeq_floor {a : ℝ} (hμ : 1 ≤ μ) (h1 : 1 ≤ a) (h2 : (μ:ℝ) ≤ a) :
    MatchSeq (fun p => ⌊a*p⌋₊ + 1) μ := by
  refine ⟨hμ, ?_, fun p _ => ?_⟩
  · have : 1 ≤ ⌊a*(1:ℕ)⌋₊ := by
      apply Nat.le_floor
      simpa using h1
    omega
  · have : ⌊a*p⌋₊ + μ ≤ ⌊a*(p+1:ℕ)⌋₊ := by
      rw [← Nat.floor_add_natCast (mul_nonneg (by linarith) (Nat.cast_nonneg p))]
      apply Nat.floor_mono
      push_cast
      linarith
    omega

/-- For `q ≥ 4` and slope below `17/9` no large `N` divides `c N`. -/
theorem not_dvd_large {a : ℝ} {q N : ℕ} (hc : MatchSeq c μ) (hq : 4 ≤ q) (ha : a < 17/9)
    (h1 : ∀ p : ℕ, a*p ≤ c p) (h2 : ∀ p : ℕ, (c p : ℝ) ≤ a*p + 1)
    (hN : c (q-1) + (q-1) ≤ N) : ¬ N ∣ c N := by
  rintro ⟨t, ht⟩
  have h3 := hc.lt (show 1 ≤ N by omega)
  have h4 := hc.add_sub_le (show 1 ≤ 3 by omega) (show 3 ≤ q-1 by omega)
  have h5 := hc.lt (show 1 ≤ 3 by omega)
  have h6 : 2 ≤ t := by
    by_contra hn
    have := Nat.mul_le_mul_left N (show t ≤ 1 by omega)
    omega
  have h7 : N * 2 ≤ c N := ht ▸ Nat.mul_le_mul_left N h6
  have h8 : (N:ℝ) * 2 ≤ a*N + 1 := le_trans (by exact_mod_cast h7) (h2 N)
  have h9 : N < 9 := by
    by_contra hn
    have : (9:ℝ) ≤ N := by exact_mod_cast Nat.le_of_not_lt hn
    nlinarith
  have h10 : (7:ℝ) ≤ N := by exact_mod_cast (show 7 ≤ N by omega)
  have h11 : 13/7 ≤ a := by nlinarith
  have h12 : (5:ℝ) < c 3 := lt_of_lt_of_le (by push_cast; linarith) (h1 3)
  have h13 : 5 < c 3 := by exact_mod_cast h12
  omega

/-- For `q = 3` and slope below `23/8` no large `N` divides `c N`. -/
theorem not_dvd_three {a : ℝ} {N : ℕ} (ha : a < 23/8)
    (h0 : ∀ p, 1 ≤ p → 2*p < c p) (h1 : ∀ p : ℕ, a*p ≤ c p) (h2 : ∀ p : ℕ, (c p : ℝ) ≤ a*p + 1)
    (hN : c 2 + 2 ≤ N) : ¬ N ∣ c N := by
  rintro ⟨t, ht⟩
  have h3 := h0 N (by omega)
  have h5 := h0 2 (by omega)
  have h6 : 3 ≤ t := by
    by_contra hn
    have := Nat.mul_le_mul_left N (show t ≤ 2 by omega)
    omega
  have h7 : N * 3 ≤ c N := ht ▸ Nat.mul_le_mul_left N h6
  have h8 : (N:ℝ) * 3 ≤ a*N + 1 := le_trans (by exact_mod_cast h7) (h2 N)
  have h9 : N < 8 := by
    by_contra hn
    have : (8:ℝ) ≤ N := by exact_mod_cast Nat.le_of_not_lt hn
    nlinarith
  have h10 : (7:ℝ) ≤ N := by exact_mod_cast (show 7 ≤ N by omega)
  have h11 : 20/7 ≤ a := by nlinarith
  have h12 : (5:ℝ) < c 2 := lt_of_lt_of_le (by push_cast; linarith) (h1 2)
  have h13 : 5 < c 2 := by exact_mod_cast h12
  omega

theorem ceil_le_add_one {a : ℝ} (ha : 0 ≤ a) (p : ℕ) : (⌈a*p⌉₊ : ℝ) ≤ a*p + 1 :=
  (Nat.ceil_lt_add_one (mul_nonneg ha (Nat.cast_nonneg p))).le

theorem le_floor_add_one (a : ℝ) (p : ℕ) : a*p ≤ ((⌊a*p⌋₊ + 1 : ℕ) : ℝ) := by
  push_cast
  exact (Nat.lt_floor_add_one _).le

theorem floor_add_one_le {a : ℝ} (ha : 0 ≤ a) (p : ℕ) :
    ((⌊a*p⌋₊ + 1 : ℕ) : ℝ) ≤ a*p + 1 := by
  have := Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg (α := ℝ) p))
  push_cast
  linarith

end PowerFree
