module

public import PowerFree.Constants
public import PowerFree.Main

@[expose] public section

/-!
# Constants, exponents and overlaps

The numerical conditions hold for `q ≥ 4` with steps at least 1, and for `q = 3` with steps at
least 2. An exponent `β` gives the match sequence `⌈(β-1) p⌉` if powers of exponent `β` are
forbidden, and `⌊(β-1) p⌋ + 1` if only larger ones are (`ExponentSeq`). The number `N` can divide
`c N` for large `N` only if `β` is an integer or just below one; `ExponentSeq.longStep` gives the
next values of `c` then.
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
  have hx4 : x^4 ≤ (25/324)^2 := by
    calc x^4 = (x^2)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hx2 2
  have hB : feeBound q 1 x ≤ 405/728 + 2 * (25/324)^2 := by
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
  -- `g` is the double geometric sum
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1/((1 - x) * (1 - q*x^2)) := ⟨_, rfl⟩
  have hpos : 0 < (1 - x) * (1 - q*x^2) := mul_pos (by linarith) (by linarith)
  have hg1 : g ≤ 729/364 := by
    rw [hg, div_le_iff₀ hpos]
    have : (13/18:ℝ) * (56/81) ≤ (1-x) * (1 - q*x^2) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  have hfar : farRate q 1 2 x ≤ x * (365/182 - 583/364*x) := by
    have h3 : farRate q 1 2 x = g - 1 - x - q*x^2 := by rw [farRate_two, hg, pow_one]
    have h4 : g * ((1 - x) * (1 - q*x^2)) = 1 := by rw [hg, one_div_mul_cancel hpos.ne']
    have h5 : (q:ℝ) * x^2 = x + 2/5 * x^2 := by
      calc _ = q * x * x := by ring
        _ = _ := by rw [hqx]; ring
    rw [h5] at h3 h4
    have h6 : 0 ≤ x + (x + 2/5*x^2) - x * (x + 2/5*x^2) := by nlinarith [pow_pos h0 2]
    have h7 := mul_nonneg (sub_nonneg.mpr hg1) h6
    have h8 : 0 < x^3 := by positivity
    rw [h3]
    linarith
  have hκ : x^2 * feeRate q 1 x ≤ x * (225/1456) := by
    calc _ = x * (x * feeRate q 1 x) := by ring
      _ ≤ x * (5/18 * (405/728)) := mul_le_mul_of_nonneg_left
          (mul_le_mul h1 hφ hφ0 (by norm_num)) h0.le
      _ = _ := by norm_num
  have hx3' : x^3/(1-x) ≤ x * (25/234) := by
    rw [div_le_iff₀ (by linarith)]
    calc x^3 = x * x^2 := by ring
      _ ≤ x * (25/234 * (1-x)) := mul_le_mul_of_nonneg_left (by linarith) h0.le
      _ = _ := by ring
  refine ⟨h0, by linarith, ?_, show (q:ℝ) * x^2 < 1 by linarith, ?_, ?_, ?_, ?_⟩
  · rw [hinv, pow_one]
    have : x/(1-x) ≤ 2/5 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  · have h4 : (1 + x^2) * feeRate q 1 x ≤ (1 + 25/324) * (405/728) :=
      mul_le_mul (by linarith) hφ hφ0 (by norm_num)
    have h5 : x^1 * feeBound q 1 x ≤ 5/18 * (405/728 + 2 * (25/324)^2) :=
      mul_le_mul (by linarith) hB hB0 (by norm_num)
    norm_num at h4 h5 ⊢
    linarith
  · have h4 : x^2 * feeRate q 1 x ≤ 25/324 * (405/728) :=
      mul_le_mul hx2 hφ hφ0 (by norm_num)
    norm_num at h4 hB ⊢
    linarith
  · refine hfar.trans ?_
    have h4 : x * (365/182 - 583/364*x) ≤ x * (365/182) :=
      mul_le_mul_of_nonneg_left (by linarith) h0.le
    linarith
  · rw [pow_one]
    refine hfar.trans (mul_le_mul_of_nonneg_left ?_ h0.le)
    have h4 : (3:ℝ) ≤ ((q-1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ q - 1 by omega)
    have h5 : 0 ≤ 1 - x^2 * feeRate q 1 x - (x + x^3/(1-x)) := by linarith
    have h6 := mul_le_mul_of_nonneg_right h4 h5
    linarith

theorem constants_three : Constants 3 2 (2/5) := by
  constructor <;> norm_num [feeBound, feeRate, farRate_two]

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

/-- What happens after a number `N` that divides `c N`: the next number divides `c (N+1)` too, or
`c (N+2) + 1` is a multiple of `N + 2`, and the step after it is not one of the smallest. -/
def LongStep (c : ℕ → ℕ) (μ N : ℕ) : Prop :=
  (N+1) ∣ c (N+1) ∨ (N+2) ∣ c (N+2) + 1 ∧ c (N+2) + (μ+1) ≤ c (N+3)

/-- The match sequences of the exponent `a + 1`: the values are `a p` rounded up, or the next
integer above `a p`. -/
structure ExponentSeq (a : ℝ) (c : ℕ → ℕ) : Prop where
  two_le : 2 ≤ c 1
  le : ∀ p : ℕ, a*p ≤ c p
  le_add_one : ∀ p : ℕ, (c p : ℝ) ≤ a*p + 1
  step : ∀ m p : ℕ, (m:ℝ) ≤ a → c p + m ≤ c (p+1)
  step_le : ∀ m p : ℕ, a ≤ m → c (p+1) ≤ c p + m

theorem exponentSeq_ceil {a : ℝ} (ha : 1 < a) : ExponentSeq a (fun p => ⌈a*p⌉₊) := by
  have h0 : ∀ p : ℕ, 0 ≤ a*p := fun p => mul_nonneg (by linarith) (Nat.cast_nonneg p)
  refine ⟨?_, fun p => Nat.le_ceil _, fun p => (Nat.ceil_lt_add_one (h0 p)).le, fun m p h => ?_,
    fun m p h => ?_⟩
  · have : 1 < ⌈a*(1:ℕ)⌉₊ := by
      rw [Nat.lt_ceil]
      simpa using ha
    exact this
  · rw [← Nat.ceil_add_natCast (h0 p)]
    apply Nat.ceil_mono
    push_cast
    linarith
  · rw [← Nat.ceil_add_natCast (h0 p)]
    apply Nat.ceil_mono
    push_cast
    linarith

theorem exponentSeq_floor {a : ℝ} (ha : 1 ≤ a) : ExponentSeq a (fun p => ⌊a*p⌋₊ + 1) := by
  have h0 : ∀ p : ℕ, 0 ≤ a*p := fun p => mul_nonneg (by linarith) (Nat.cast_nonneg p)
  refine ⟨?_, fun p => ?_, fun p => ?_, fun m p h => ?_, fun m p h => ?_⟩
  · have : 1 ≤ ⌊a*(1:ℕ)⌋₊ := by
      apply Nat.le_floor
      simpa using ha
    omega
  · push_cast
    exact (Nat.lt_floor_add_one _).le
  · have := Nat.floor_le (h0 p)
    push_cast
    linarith
  · have : ⌊a*p⌋₊ + m ≤ ⌊a*(p+1:ℕ)⌋₊ := by
      rw [← Nat.floor_add_natCast (h0 p)]
      apply Nat.floor_mono
      push_cast
      linarith
    omega
  · have : ⌊a*(p+1:ℕ)⌋₊ ≤ ⌊a*p⌋₊ + m := by
      rw [← Nat.floor_add_natCast (h0 p)]
      apply Nat.floor_mono
      push_cast
      linarith
    omega

theorem exponentSeq_mul {m : ℕ} (hm : 2 ≤ m) : ExponentSeq m (fun p => m * p) := by
  refine ⟨by simpa using hm, fun p => by push_cast; exact le_rfl, fun p => by push_cast; linarith,
    fun n p h => ?_, fun n p h => ?_⟩
  · have : n ≤ m := by exact_mod_cast h
    rw [Nat.mul_succ]
    omega
  · have : m ≤ n := by exact_mod_cast h
    rw [Nat.mul_succ]
    omega

theorem ExponentSeq.matchSeq {a : ℝ} (h : ExponentSeq a c) (hμ : 1 ≤ μ) (ha : (μ:ℝ) ≤ a) :
    MatchSeq c μ :=
  ⟨hμ, h.two_le, fun p _ => h.step μ p ha⟩

/-- If `c N = m N`, then `c p` is at least `m p` for `p < N`, and at least `m p - 1` for
`p < 2 N`. -/
theorem ExponentSeq.mul_lt {a : ℝ} (h : ExponentSeq a c) {N m p t : ℕ} (hN : c N = m * N)
    (hp : p < t * N) : m * p < c p + t := by
  by_contra hn
  have h1 : (c p : ℝ) + t ≤ m * p := by exact_mod_cast Nat.le_of_not_lt hn
  have h2 : (m:ℝ) * N ≤ a*N + 1 := by
    have := h.le_add_one N
    rw [hN] at this
    exact_mod_cast this
  have h3 : (p:ℝ) < t * N := by exact_mod_cast hp
  have h4 := mul_le_mul_of_nonneg_right ((h.le p).trans (le_sub_iff_add_le.mpr h1))
    (Nat.cast_nonneg (α := ℝ) N)
  have h5 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) p)
  linarith

theorem ExponentSeq.longStep {a : ℝ} (h : ExponentSeq a c) (hμ : 1 ≤ μ) (ha : (μ:ℝ) ≤ a) {N : ℕ}
    (hN : 4 ≤ N) (hd : N ∣ c N) : (∀ p < N, 2 * p ≤ c p) ∧ LongStep c μ N := by
  obtain ⟨m, hm⟩ := hd
  have hm' : c N = m * N := by rw [hm, Nat.mul_comm]
  have hlt := (h.matchSeq hμ ha).lt (show 1 ≤ N by omega)
  have h2 : 2 ≤ m := by
    by_contra hn
    have := Nat.mul_le_mul_right N (show m ≤ 1 by omega)
    omega
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ham : a ≤ m := by
    have := h.le N
    rw [hm'] at this
    push_cast at this
    exact le_of_mul_le_mul_right this hN0
  constructor
  · intro p hp
    have h3 := h.mul_lt (t := 1) (p := p) hm' (by omega)
    have h4 := Nat.mul_le_mul_right p h2
    omega
  have s1 := h.step_le m N ham
  have k1 := h.mul_lt (t := 2) (p := N+1) hm' (by omega)
  by_cases e : c (N+1) = m * (N+1)
  · exact Or.inl ⟨m, by rw [e, Nat.mul_comm]⟩
  right
  have h3 : μ + 1 ≤ m := by
    have h4 : c (N+1) < m * (N+1) := by
      rw [Nat.mul_succ] at e ⊢
      omega
    have h5 := h.le (N+1)
    have h6 : (c (N+1) : ℝ) < m * (N+1 : ℕ) := by exact_mod_cast h4
    have h7 : a < m := lt_of_mul_lt_mul_right (h5.trans_lt h6) (Nat.cast_nonneg _)
    exact_mod_cast ha.trans_lt h7
  have s2 := h.step_le m (N+1) ham
  have k2 := h.mul_lt (t := 2) (p := N+2) hm' (by omega)
  have k3 := h.mul_lt (t := 2) (p := N+3) hm' (by omega)
  rw [show N + 1 + 1 = N + 2 from rfl] at s2
  have h4 : c (N+2) + 1 = m * (N+2) := by
    simp only [Nat.mul_add, Nat.mul_one] at e k1 k2 ⊢
    omega
  refine ⟨⟨m, by rw [h4, Nat.mul_comm]⟩, ?_⟩
  have h5 : m * (N+3) = m * (N+2) + m := Nat.mul_succ m (N+2)
  omega

end PowerFree
