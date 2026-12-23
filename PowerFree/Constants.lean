module

public import PowerFree.Growth

@[expose] public section

/-!
# The rates for steps of at least `μ`

`Constants` has the numerical conditions, and `Constants.rates` derives the bounds `Rates` for the
counts from them.
-/

namespace PowerFree

open Finset
open scoped Classical

/-- The largest fee of the first payer, as a multiple of the number of words left after `c (L+1)`
more letters. -/
noncomputable def feeRate (q μ : ℕ) (lam : ℝ) : ℝ :=
  lam^μ / ((1 - lam^μ) * (1 - q*lam^(μ+1)))

/-- A bound for every fee, with a reserve for two short powers that are paid for elsewhere. -/
noncomputable def feeBound (q μ : ℕ) (lam : ℝ) : ℝ := feeRate q μ lam + 2*lam^4

/-- The double geometric sum in `feeRate`, without the terms `(a, i)` with `a + i < m`. -/
noncomputable def farRate (q μ m : ℕ) (lam : ℝ) : ℝ :=
  1/((1 - lam^μ) * (1 - q*lam^(μ+1))) -
    ∑ x ∈ (range m ×ˢ range m).filter (fun x => x.1 + x.2 < m), (lam^μ)^x.1 * (q*lam^(μ+1))^x.2

theorem farRate_two (q μ : ℕ) (lam : ℝ) : farRate q μ 2 lam =
    1/((1 - lam^μ) * (1 - q*lam^(μ+1))) - 1 - lam^μ - q*lam^(μ+1) := by
  have h : (range 2 ×ˢ range 2).filter (fun x => x.1 + x.2 < 2) = {(0,0), (1,0), (0,1)} := by
    decide
  unfold farRate
  rw [h, sum_insert (by simp), sum_insert (by simp), sum_singleton]
  ring

/-- The numerical conditions used in the proof, for `q` letters, steps at least `μ` and growth at
least `1/lam`. The last four compare fees with gaps; `long_word` and `long_step` are for the gaps
from the periods `|S| + 2` and `|S| + 3`. -/
structure Constants (q μ : ℕ) (lam : ℝ) : Prop where
  pos : 0 < lam
  lt_one : lam < 1
  growth : 1/lam + lam/(1 - lam^μ) ≤ q
  mul_lt : q*lam^(μ+1) < 1
  old_letter : lam^μ * feeBound q μ lam + (1 + lam^2) * feeRate q μ lam + lam^3/(1-lam) ≤ 1
  return_letter :
    feeBound q μ lam + lam^2 * feeRate q μ lam + (lam/(1-lam^2) + lam^3/(1-lam)) ≤ 1
  long_word : farRate q μ 2 lam ≤ 1 - lam^2 * feeRate q μ lam - (lam + lam^3/(1-lam))
  long_step : farRate q μ 2 lam ≤
    lam^μ * ((q-1 : ℕ) * (1 - lam^2 * feeRate q μ lam - (lam + lam^3/(1-lam))))

theorem feeRate_nonneg {q μ : ℕ} {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (h2 : q*lam^(μ+1) < 1)
    (hμ : 1 ≤ μ) : 0 ≤ feeRate q μ lam := by
  have h3 : lam^μ < 1 := pow_lt_one₀ h0.le h1 (by omega)
  exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))

variable {β : Type} [Fintype β] [Inhabited β] {c : ℕ → ℕ} {μ : ℕ} {lam : ℝ}

theorem W_step (hc : MatchSeq c μ) (hl : Constants (Fintype.card β) μ lam) (k : ℕ) :
    (W c β k : ℝ) ≤ lam * W c β (k+1) := by
  have h0 := hl.pos
  have hx : lam^μ < 1 := pow_lt_one₀ h0.le hl.lt_one (by have := hc.one_le; omega)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hp : ∀ i ≤ k, (W c β (k-i) : ℝ) ≤ lam^i * W c β k := fun i hi =>
      ratio_of_step h0.le ih hi
    have hs : (∑ p ∈ (Icc 1 (k+1)).filter (fun p => c p ≤ k+1), (W c β (k+1-c p) : ℝ)) ≤
        lam/(1-lam^μ) * W c β k := by
      calc _ ≤ ∑ p ∈ (Icc 1 (k+1)).filter (fun p => c p ≤ k+1),
              lam * (W c β k : ℝ) * (lam^μ)^(p-1) := by
            apply sum_le_sum
            intro p hp'
            obtain ⟨h1, h2⟩ := mem_filter.mp hp'
            have h3 := (mem_Icc.mp h1).1
            have h4 := hc.add_mul_le le_rfl (p-1)
            rw [show 1 + (p-1) = p by omega] at h4
            have h5 := hc.two_le
            have h6 := hp (c p - 1) (by omega)
            rw [show k - (c p - 1) = k + 1 - c p by omega] at h6
            have h7 : lam^(c p - 1) ≤ lam^(1 + μ*(p-1)) :=
              pow_le_pow_of_le_one h0.le hl.lt_one.le (by omega)
            calc _ ≤ _ := h6
              _ ≤ lam^(1 + μ*(p-1)) * W c β k := mul_le_mul_of_nonneg_right h7 (by positivity)
              _ = _ := by rw [pow_add, pow_mul]; ring
        _ = lam * (W c β k : ℝ) *
              ∑ p ∈ (Icc 1 (k+1)).filter (fun p => c p ≤ k+1), (lam^μ)^(p-1) := by rw [mul_sum]
        _ ≤ lam * (W c β k : ℝ) * ((lam^μ)^0/(1-lam^μ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine sum_pow_le (by positivity) hx _ (fun p => p-1) 0 ?_ (by simp)
            intro a ha b hb h
            have h1 := (mem_Icc.mp (mem_filter.mp ha).1).1
            have h2 := (mem_Icc.mp (mem_filter.mp hb).1).1
            omega
        _ = _ := by rw [pow_zero]; ring
    have h1 : (Fintype.card β : ℝ) * W c β k ≤ W c β (k+1) +
        ∑ p ∈ (Icc 1 (k+1)).filter (fun p => c p ≤ k+1), (W c β (k+1-c p) : ℝ) := by
      exact_mod_cast W_lower (β := β) hc k
    have h2 := mul_le_mul_of_nonneg_right hl.growth (Nat.cast_nonneg (α := ℝ) (W c β k))
    rw [add_mul] at h2
    have h3 : 1/lam * (W c β k : ℝ) ≤ W c β (k+1) := by linarith
    calc (W c β k : ℝ) = lam * (1/lam * W c β k) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 h0.le

/-- With steps of at least `μ`, the size of `crossing` follows from the growth. -/
theorem crossing_le_feeRate (hc : MatchSeq c μ) (h0 : 0 < lam) (hlt : lam < 1)
    (hs : ∀ k, (W c β k : ℝ) ≤ lam * W c β (k+1)) (h2 : Fintype.card β * lam^(μ+1) < 1) {e k : ℕ}
    (he : 1 ≤ e) (h : c e ≤ k) :
    crossing c β e k ≤ feeRate (Fintype.card β) μ lam * W c β (k - c e) := by
  have h1 : lam^μ < 1 := pow_lt_one₀ h0.le hlt (by have := hc.one_le; omega)
  set q := Fintype.card β with hq
  unfold crossing
  calc _ ≤ ∑ x ∈ crossingPairs c e k,
        lam^μ * W c β (k - c e) * ((lam^μ)^x.1 * (q*lam^(μ+1))^x.2) := by
        apply sum_le_sum
        rintro ⟨a, i⟩ hx
        have h3 := (mem_filter.mp hx).2
        simp only at h3 ⊢
        have h4 := hc.add_mul_le he (1+a+i)
        rw [show e + (1+a+i) = e+1+a+i by omega] at h4
        have h5 := ratio_of_step h0.le (fun j _ => hs j) (k := k - c e)
          (i := i + c (e+1+a+i) - c e) (by omega)
        rw [show k - c e - (i + c (e+1+a+i) - c e) = k - (i + c (e+1+a+i)) by omega] at h5
        have h6 : lam^(i + c (e+1+a+i) - c e) ≤ lam^(i + μ*(1+a+i)) :=
          pow_le_pow_of_le_one h0.le hlt.le (by omega)
        have h7 : (W c β i : ℝ) ≤ (q:ℝ)^i := by exact_mod_cast W_le_pow (β := β) hc i
        calc _ ≤ (q:ℝ)^i * (lam^(i + μ*(1+a+i)) * W c β (k - c e)) :=
              mul_le_mul h7 (h5.trans (mul_le_mul_of_nonneg_right h6 (by positivity)))
                (by positivity) (by positivity)
          _ = _ := by
              rw [mul_pow, ← pow_mul, ← pow_mul,
                show i + μ*(1+a+i) = μ + μ*a + (μ+1)*i by ring, pow_add, pow_add]
              ring
    _ = lam^μ * W c β (k - c e) *
          ∑ x ∈ crossingPairs c e k, (lam^μ)^x.1 * (q*lam^(μ+1))^x.2 := by rw [mul_sum]
    _ ≤ lam^μ * W c β (k - c e) * (1/((1-lam^μ)*(1-q*lam^(μ+1)))) :=
        mul_le_mul_of_nonneg_left
          (sum_pow_mul_pow_le (by positivity) h1 (by positivity) h2 _) (by positivity)
    _ = _ := by unfold feeRate; ring

theorem crossing_one_le (hc : MatchSeq c μ) (h0 : 0 < lam) (hlt : lam < 1)
    (hs : ∀ k, (W c β k : ℝ) ≤ lam * W c β (k+1)) (h2 : Fintype.card β * lam^(μ+1) < 1) {m : ℕ}
    (hm : m ≤ c 1) (k : ℕ) :
    crossing c β 1 k ≤ lam^m * feeRate (Fintype.card β) μ lam * W c β k := by
  have h1 := feeRate_nonneg h0 hlt h2 hc.one_le
  rcases Nat.lt_or_ge k (c 1) with h3 | h3
  · rw [crossing_eq_zero hc le_rfl h3.le]
    positivity
  · have h4 : lam^(c 1) ≤ lam^m := pow_le_pow_of_le_one h0.le hlt.le hm
    calc _ ≤ _ := crossing_le_feeRate hc h0 hlt hs h2 le_rfl h3
      _ ≤ feeRate (Fintype.card β) μ lam * (lam^m * W c β k) :=
          mul_le_mul_of_nonneg_left ((ratio_of_step h0.le (fun j _ => hs j) h3).trans
            (mul_le_mul_of_nonneg_right h4 (by positivity))) h1
      _ = _ := by ring

theorem Constants.feeBound_pos {q : ℕ} (hl : Constants q μ lam) (hμ : 1 ≤ μ) :
    0 < feeBound q μ lam :=
  add_pos_of_nonneg_of_pos (feeRate_nonneg hl.pos hl.lt_one hl.mul_lt hμ)
    (mul_pos two_pos (pow_pos hl.pos 4))

theorem Constants.rates (hl : Constants (Fintype.card β) μ lam) (hc : MatchSeq c μ) :
    Rates c β μ lam (feeRate (Fintype.card β) μ lam) (lam^2 * feeRate (Fintype.card β) μ lam)
      (feeBound (Fintype.card β) μ lam) := by
  have hs := W_step hc hl
  refine ⟨⟨hl.pos, hl.lt_one, hs,
      crossing_card_of hc (crossing_one_le hc hl.pos hl.lt_one hs hl.mul_lt hc.two_le)⟩,
    fun e k => crossing_le_feeRate hc hl.pos hl.lt_one hs hl.mul_lt,
    feeRate_nonneg hl.pos hl.lt_one hl.mul_lt hc.one_le, ?_, by linarith [hl.old_letter]⟩
  have := hl.pos
  unfold feeBound
  exact le_add_of_nonneg_right (by positivity)

end PowerFree
