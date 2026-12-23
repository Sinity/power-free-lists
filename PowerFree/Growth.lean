module

public import PowerFree.Basic

@[expose] public section

/-!
# Growth of the reference counts, and a lower bound after a given history

`W c β k` grows at least by the factor `1/lam` with each letter. From this follow an upper bound
for the words in which a power reaches far beyond the history (`crossing_le`), and a lower bound
for `F c h k` in terms of the matches at the end of `h` (`F_lower`, `lower_snoc`).
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (wordsOf mem_wordsOf Forced forced_agree geom_le)

/-! ## Constants -/

/-- The largest fee of the first payer, as a multiple of the number of words left after `c (L+1)`
more letters. -/
noncomputable def feeRate (q μ : ℕ) (lam : ℝ) : ℝ :=
  lam^μ / ((1 - lam^μ) * (1 - q*lam^(μ+1)))

/-- A bound for every fee, with a reserve for two short powers that are paid for elsewhere. -/
noncomputable def feeBound (q μ : ℕ) (lam : ℝ) : ℝ := feeRate q μ lam + 2*lam^6

/-- The numerical conditions used in the proof, for `q` letters, steps at least `μ` and growth at
least `1/lam`. The last two compare fees with gaps. -/
structure Constants (q μ : ℕ) (lam : ℝ) : Prop where
  pos : 0 < lam
  lt_one : lam < 1
  growth : 1/lam + lam/(1 - lam^μ) ≤ q
  mul_lt : q*lam^(μ+1) < 1
  old_letter : lam^μ * feeBound q μ lam + (1 + lam^2) * feeRate q μ lam + lam^3/(1-lam) ≤ 1
  return_letter :
    feeBound q μ lam + lam^2 * feeRate q μ lam + (lam/(1-lam^2) + lam^3/(1-lam)) ≤ 1

theorem sum_pow_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (s : Finset ℕ) (f : ℕ → ℕ) (e : ℕ)
    (hf : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b) (he : ∀ a ∈ s, e ≤ f a) :
    ∑ a ∈ s, x^(f a) ≤ x^e/(1-x) := by
  have h2 : ∀ a ∈ s, x^(f a) = x^e * x^(f a - e) := by
    intro a ha
    rw [← pow_add]
    congr 1
    have := he a ha
    omega
  rw [sum_congr rfl h2, ← mul_sum, div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0 _)
  rw [← sum_image (s := s) (g := fun a => f a - e) (f := fun i => x^i)]
  · exact geom_le h0 h1 _
  · intro a ha b hb h
    have h3 := he a ha
    have h4 := he b hb
    simp only at h
    exact hf a ha b hb (by omega)

theorem sum_pow_mul_pow_le {x y : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (hy : 0 ≤ y) (hy1 : y < 1)
    (s : Finset (ℕ × ℕ)) : ∑ a ∈ s, x^a.1 * y^a.2 ≤ 1/((1-x)*(1-y)) := by
  calc _ ≤ ∑ a ∈ s.image Prod.fst ×ˢ s.image Prod.snd, x^a.1 * y^a.2 :=
        sum_le_sum_of_subset_of_nonneg subset_product fun _ _ _ => by positivity
    _ = (∑ a ∈ s.image Prod.fst, x^a) * ∑ b ∈ s.image Prod.snd, y^b := by
        rw [sum_product, sum_mul_sum]
    _ ≤ 1/(1-x) * (1/(1-y)) :=
        mul_le_mul (geom_le hx hx1 _) (geom_le hy hy1 _) (sum_nonneg fun _ _ => by positivity)
          (one_div_nonneg.mpr (by linarith))
    _ = _ := by rw [one_div_mul_one_div]

section Constants
variable {q μ : ℕ} {lam : ℝ} (hl : Constants q μ lam)
include hl

theorem Constants.pow_lt (hμ : 1 ≤ μ) : lam^μ < 1 :=
  pow_lt_one₀ hl.pos.le hl.lt_one (by omega)

theorem Constants.feeRate_nonneg (hμ : 1 ≤ μ) : 0 ≤ feeRate q μ lam := by
  have h1 := hl.pow_lt hμ
  have h2 := hl.mul_lt
  have h3 := hl.pos
  exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))

theorem Constants.feeBound_nonneg (hμ : 1 ≤ μ) : 0 ≤ feeBound q μ lam := by
  have h1 := hl.feeRate_nonneg hμ
  have h2 := hl.pos
  unfold feeBound
  positivity

end Constants

/-! ## Growth -/

variable {β : Type} [Fintype β] [Inhabited β] {c : ℕ → ℕ} {μ : ℕ} {lam : ℝ}

theorem W_lower (hc : MatchSeq c μ) (k : ℕ) :
    Fintype.card β * W c β k ≤
      W c β (k+1) + ∑ p ∈ (Icc 1 (k+1)).filter (fun p => c p ≤ k+1), W c β (k+1-c p) := by
  let y : β := default
  let E := (wordsOf β (k+1)).filter fun u => Good c (y :: u.take k)
  let B := fun p => E.filter fun u => Forced [y] u p (k+1-c p) (k+1)
  have hE : Fintype.card β * W c β k ≤ E.card := by
    unfold W F
    rw [← card_univ, ← card_product]
    apply card_le_card_of_injOn (fun x => x.2 ++ [x.1])
    · rintro ⟨a, v⟩ hv
      simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, mem_coe, mem_filter,
        mem_wordsOf] at hv
      simp only [E, mem_coe, mem_filter, mem_wordsOf, List.length_append, hv.1,
        List.length_singleton, true_and]
      rw [List.take_append_of_le_length hv.1.ge, List.take_of_length_le hv.1.le]
      exact hv.2
    · rintro ⟨a, v⟩ _ ⟨a', v'⟩ _ h
      have := List.append_inj' h rfl
      simp at this
      simp [this]
  have hsub : E ⊆ ((wordsOf β (k+1)).filter fun u => Good c ([y] ++ u)) ∪
      ((Icc 1 (k+1)).filter (fun p => c p ≤ k+1)).biUnion B := by
    intro u hu
    have hu' := mem_filter.mp hu
    have hlen := mem_wordsOf.mp hu'.1
    rw [mem_union]
    by_cases hg : Good c ([y] ++ u)
    · left; exact mem_filter.mpr ⟨hu'.1, hg⟩
    right
    obtain ⟨s, p, hP⟩ := not_good hg
    have hl := hP.2.1
    have hcp := hc.lt hP.1
    simp only [List.length_append, List.length_singleton, hlen] at hl
    have hend : s + p + c p = k + 2 := by
      by_contra hne
      refine hu'.2 s p (hP.congr fun i hi => ?_)
      have e : y :: u.take k = ([y] ++ u).take (k+1) := by simp
      rw [e, List.getElem?_take_of_lt (by omega)]
    have hp := hP.1
    rw [mem_biUnion]
    refine ⟨p, mem_filter.mpr ⟨mem_Icc.mpr (by omega), by omega⟩, mem_filter.mpr ⟨hu, ?_⟩⟩
    intro i h1 h2
    have h3 := hP.2.2 (i - (k+1-c p)) (by omega)
    have e1 : s + p + (i - (k+1-c p)) = i + 1 := by omega
    have e2 : [y].length + i - p = s + (i - (k+1-c p)) := by simp; omega
    rw [e2, h3, e1]
    simp
  have hB : ∀ p ∈ (Icc 1 (k+1)).filter (fun p => c p ≤ k+1), (B p).card ≤ W c β (k+1-c p) := by
    intro p hp
    obtain ⟨hp, hcp⟩ := mem_filter.mp hp
    have hp1 := (mem_Icc.mp hp).1
    have := hc.lt hp1
    rw [← F_single y (k+1-c p)]
    apply card_le_card_of_injOn (List.take (k+1-c p))
    · intro u hu
      have hu1 := mem_filter.mp (mem_filter.mp hu).1
      have hlen := mem_wordsOf.mp hu1.1
      simp only [mem_coe, mem_filter, mem_wordsOf, List.length_take, hlen]
      refine ⟨by omega, ?_⟩
      have h2 : y :: u.take k = ([y] ++ u.take (k+1-c p)) ++ (u.take k).drop (k+1-c p) := by
        have : u.take (k+1-c p) = (u.take k).take (k+1-c p) := by
          rw [List.take_take]; congr 1; omega
        rw [this, List.append_assoc, List.take_append_drop]; rfl
      rw [h2] at hu1
      exact hu1.2.left
    · intro u hu v hv he
      have hu1 := mem_filter.mp hu
      have hv1 := mem_filter.mp hv
      have := forced_agree (by simp) (by omega) hu1.2 hv1.2 he
      have l1 := mem_wordsOf.mp (mem_filter.mp hu1.1).1
      have l2 := mem_wordsOf.mp (mem_filter.mp hv1.1).1
      rwa [List.take_of_length_le l1.le, List.take_of_length_le l2.le] at this
  calc _ ≤ E.card := hE
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by
      rw [← F_single y (k+1)]
      exact Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum hB)) _

theorem W_succ_le (k : ℕ) : W c β (k+1) ≤ Fintype.card β * W c β k := by
  have h : W c β (k+1) = ∑ a : β, F c [default, a] k := by
    unfold W; rw [F_succ]; rfl
  rw [h, ← card_univ, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun a _ => F_le_W (by simp) k

theorem W_le_pow (hc : MatchSeq c μ) (r : ℕ) : W c β r ≤ Fintype.card β ^ r := by
  induction r with
  | zero => simp [W_zero hc]
  | succ r ih =>
    rw [pow_succ, mul_comm]
    exact (W_succ_le r).trans (Nat.mul_le_mul_left _ ih)

section Large
variable (hc : MatchSeq c μ) (hl : Constants (Fintype.card β) μ lam)
include hc hl

theorem W_step (k : ℕ) : (W c β k : ℝ) ≤ lam * W c β (k+1) := by
  have h0 := hl.pos
  have hx := hl.pow_lt hc.one_le
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hp : ∀ i, i ≤ k → (W c β (k-i) : ℝ) ≤ lam^i * W c β k := by
      intro i
      induction i with
      | zero => simp
      | succ i ihi =>
        intro hik
        have h1 := ih (k-(i+1)) (by omega)
        rw [show k-(i+1)+1 = k-i by omega] at h1
        calc _ ≤ _ := h1
          _ ≤ lam * (lam^i * W c β k) := mul_le_mul_of_nonneg_left (ihi (by omega)) h0.le
          _ = _ := by ring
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

theorem W_ratio {k i : ℕ} (hi : i ≤ k) : (W c β (k-i) : ℝ) ≤ lam^i * W c β k := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := W_step (β := β) hc hl (k-(i+1))
    rw [show k-(i+1)+1 = k-i by omega] at h1
    calc _ ≤ _ := h1
      _ ≤ lam * (lam^i * W c β k) := mul_le_mul_of_nonneg_left (ih (by omega)) hl.pos.le
      _ = _ := by ring

end Large

/-! ## Powers that reach far beyond the history -/

/-- Pairs `(a, i)`: the power starts `e + 1 + a` letters before the end of the history, its first
period ends `i` letters after it, and it ends within the next `k` letters. -/
def crossingPairs (c : ℕ → ℕ) (e k : ℕ) : Finset (ℕ × ℕ) :=
  (range (k+1) ×ˢ range (k+1)).filter fun x => x.2 + c (e+1+x.1+x.2) ≤ k

/-- An upper bound for the continuations by `k` letters in which a power starts more than `e`
letters before the end of the history and its first period reaches at least to that end. The same
sum bounds the fee at an edge. -/
noncomputable def crossing (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] (e k : ℕ) : ℝ :=
  ∑ x ∈ crossingPairs c e k, (W c β x.2 : ℝ) * W c β (k - (x.2 + c (e+1+x.1+x.2)))

theorem crossing_eq_zero (hc : MatchSeq c μ) {e k : ℕ} (he : 1 ≤ e) (h : k < c e) :
    crossing c β e k = 0 := by
  unfold crossing crossingPairs
  rw [filter_false_of_mem, sum_empty]
  rintro ⟨a, i⟩ _
  have := hc.add_sub_le he (show e ≤ e+1+a+i by omega)
  simp only
  omega

theorem crossing_le (hc : MatchSeq c μ) (hl : Constants (Fintype.card β) μ lam) {e k : ℕ}
    (he : 1 ≤ e) (h : c e ≤ k) :
    crossing c β e k ≤ feeRate (Fintype.card β) μ lam * W c β (k - c e) := by
  have h0 := hl.pos
  have h1 := hl.pow_lt hc.one_le
  have h2 := hl.mul_lt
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
        have h5 := W_ratio (β := β) hc hl (k := k - c e) (i := i + c (e+1+a+i) - c e) (by omega)
        rw [show k - c e - (i + c (e+1+a+i) - c e) = k - (i + c (e+1+a+i)) by omega] at h5
        have h6 : lam^(i + c (e+1+a+i) - c e) ≤ lam^(i + μ*(1+a+i)) :=
          pow_le_pow_of_le_one h0.le hl.lt_one.le (by omega)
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

/-- The fee `f` is at most `feeBound` times the number of words left after `c e` of `k` letters. -/
def FeeLe (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] (μ : ℕ) (lam : ℝ) (e k : ℕ) (f : ℝ) :
    Prop :=
  (k < c e → f ≤ 0) ∧ (c e ≤ k → f ≤ feeBound (Fintype.card β) μ lam * W c β (k - c e))

theorem feeLe_crossing (hc : MatchSeq c μ) (hl : Constants (Fintype.card β) μ lam) {e k : ℕ}
    (he : 1 ≤ e) : FeeLe c β μ lam e k (crossing c β e k) := by
  refine ⟨fun h => (crossing_eq_zero hc he h).le, fun h => (crossing_le hc hl he h).trans ?_⟩
  have := hl.pos
  unfold feeBound
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem feeLe_zero (hc : MatchSeq c μ) (hl : Constants (Fintype.card β) μ lam) {e k : ℕ} :
    FeeLe c β μ lam e k 0 :=
  ⟨fun _ => le_rfl, fun _ => mul_nonneg (hl.feeBound_nonneg hc.one_le) (by positivity)⟩

/-- The words that `crossing` bounds. -/
theorem count_crossing (hc : MatchSeq c μ) (h : List β) (y : β) (S : Finset (List β)) {e k : ℕ}
    (hh : h ≠ []) (hS : ∀ v ∈ S, v.length = k ∧ Good c (y :: v) ∧
      ∃ s p, Power c (h ++ v) s p ∧ s + e + 1 ≤ h.length ∧ h.length ≤ s + p) :
    (S.card : ℝ) ≤ crossing c β e k := by
  let C := fun x : ℕ × ℕ => S.filter fun v =>
    Forced h v (e+1+x.1+x.2) x.2 (x.2 + c (e+1+x.1+x.2))
  have hsub : S ⊆ (crossingPairs c e k).biUnion C := by
    intro v hv
    obtain ⟨h1, -, s, p, hP, h2, h3⟩ := hS v hv
    have h4 := hP.2.1
    have h5 := hc.lt hP.1
    rw [List.length_append, h1] at h4
    have hp : e + 1 + (h.length - s - (e+1)) + (s + p - h.length) = p := by omega
    rw [mem_biUnion]
    refine ⟨(h.length - s - (e+1), s + p - h.length), mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, ?_⟩, mem_filter.mpr ⟨hv, ?_⟩⟩
    · simp only; omega
    · simp only; omega
    · simp only [hp]; omega
    · simp only [hp]
      intro i hi1 hi2
      have h6 := hP.2.2 (i - (s+p-h.length)) (by omega)
      rw [show s + p + (i - (s+p-h.length)) = h.length + i by omega,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h6
      rw [← h6]
      congr 1; omega
  have hC : ∀ x ∈ crossingPairs c e k,
      (C x).card ≤ W c β x.2 * W c β (k - (x.2 + c (e+1+x.1+x.2))) := by
    intro x hx
    have h1 := (mem_filter.mp hx).2
    refine count_forced h y (C x) (P := e+1+x.1+x.2) (fun v hv => ?_) hh (by omega) (by omega)
    obtain ⟨h2, h3⟩ := mem_filter.mp hv
    exact ⟨(hS v h2).1, (hS v h2).2.1, h3⟩
  have h1 := (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum hC))
  unfold crossing
  exact_mod_cast h1

/-! ## Lower bounds -/

/-- **Lower bound.** Let `M` contain every period `P` at which the last `d ≥ 1` letters of `h`
repeat earlier ones, and let `c P - d ≥ l P`. Each such period spoils at most the share
`lam ^ l P` of the continuations. -/
theorem F_lower (hc : MatchSeq c μ) (hl : Constants (Fintype.card β) μ lam) {h : List β}
    (hh : h ≠ []) (hg : Good c h) (M : Finset ℕ) (l : ℕ → ℕ)
    (hM : ∀ P d, 1 ≤ P → 1 ≤ d → P + d ≤ h.length →
      (∀ i < d, h[h.length-1-i]? = h[h.length-1-i-P]?) → P ∈ M ∧ l P + d ≤ c P)
    {K : ℝ} (hK : ∑ P ∈ M, lam^(l P) ≤ K) (k : ℕ) :
    (1 - lam^2 * feeRate (Fintype.card β) μ lam - K) * W c β k ≤ F c h k := by
  obtain ⟨t, y, rfl⟩ : ∃ t y, h = t ++ [y] := ⟨_, _, (List.dropLast_append_getLast hh).symm⟩
  set h := t ++ [y] with hdef
  have hH : h.length = t.length + 1 := by simp [hdef]
  have h0 := hl.pos
  have gl : ∀ (v : List β) i, i < h.length → (h ++ v)[i]? = h[i]? := fun v i hi =>
    List.getElem?_append_left hi
  have gr : ∀ (v : List β) i, (h ++ v)[h.length + i]? = v[i]? := fun v i => by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have gt : ∀ (v : List β) i, (h ++ v)[t.length + i]? = ([y] ++ v)[i]? := fun v i => by
    have : h ++ v = t ++ ([y] ++ v) := by simp [hdef]
    rw [this, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  clear_value h
  let V := (wordsOf β k).filter fun v => Good c ([y] ++ v)
  let C := V.filter fun v =>
    ∃ s p, Power c (h ++ v) s p ∧ s + 1 + 1 ≤ h.length ∧ h.length ≤ s + p
  let I := fun P => V.filter fun v => 0 < P ∧ l P ≤ k ∧ Forced h v P 0 (l P)
  have hsub : V ⊆ ((wordsOf β k).filter fun v => Good c (h ++ v)) ∪ C ∪ M.biUnion I := by
    intro v hv
    have hv' := mem_filter.mp hv
    have hlen := mem_wordsOf.mp hv'.1
    rw [mem_union, mem_union]
    by_cases hgv : Good c (h ++ v)
    · left; left; exact mem_filter.mpr ⟨hv'.1, hgv⟩
    obtain ⟨s, P, hP⟩ := not_good hgv
    have hlP := hP.2.1
    have hP0 := hP.1
    rw [List.length_append, hlen] at hlP
    have h1 : s + 1 < h.length := by
      by_contra hs
      refine hv'.2 (s - t.length) P (hP.congr fun i hi => ?_)
      rw [← gt]
      congr 1; omega
    have h2 : h.length < s + P + c P := by
      by_contra hs
      exact hg s P (hP.congr fun i hi => (gl v _ (by omega)).symm)
    by_cases hcen : h.length ≤ s + P
    · left; right
      exact mem_filter.mpr ⟨hv, s, P, hP, h1, hcen⟩
    · right
      obtain ⟨hPM, hd⟩ := hM P (h.length - s - P) (by omega) (by omega) (by omega) (by
        intro i hi
        have := hP.2.2 (h.length - s - P - 1 - i) (by omega)
        rw [gl v _ (by omega), gl v _ (by omega)] at this
        rw [show h.length - 1 - i = s + P + (h.length - s - P - 1 - i) by omega, ← this]
        congr 1; omega)
      rw [mem_biUnion]
      refine ⟨P, hPM, mem_filter.mpr ⟨hv, hP0, by omega, ?_⟩⟩
      intro i _ hi2
      have := hP.2.2 (h.length - s - P + i) (by omega)
      rw [show s + P + (h.length - s - P + i) = h.length + i by omega, gr] at this
      rw [← this]
      congr 1; omega
  have hV : V.card = W c β k := F_single y k
  have hC : (C.card : ℝ) ≤ lam^2 * feeRate (Fintype.card β) μ lam * W c β k := by
    have h1 : (C.card : ℝ) ≤ crossing c β 1 k := by
      refine count_crossing hc h y C hh fun v hv => ?_
      obtain ⟨h1, h2⟩ := mem_filter.mp hv
      obtain ⟨h3, h4⟩ := mem_filter.mp h1
      exact ⟨mem_wordsOf.mp h3, h4, h2⟩
    have h2 := hl.feeRate_nonneg hc.one_le
    rcases Nat.lt_or_ge k (c 1) with h3 | h3
    · rw [crossing_eq_zero hc le_rfl h3] at h1
      exact h1.trans (by positivity)
    · have h4 : lam^(c 1) ≤ lam^2 := pow_le_pow_of_le_one h0.le hl.lt_one.le hc.two_le
      calc _ ≤ _ := h1.trans (crossing_le hc hl le_rfl h3)
        _ ≤ feeRate (Fintype.card β) μ lam * (lam^2 * W c β k) :=
            mul_le_mul_of_nonneg_left ((W_ratio hc hl h3).trans
              (mul_le_mul_of_nonneg_right h4 (by positivity))) h2
        _ = _ := by ring
  have hI : ∀ P ∈ M, ((I P).card : ℝ) ≤ lam^(l P) * W c β k := by
    intro P _
    by_cases hP : 0 < P ∧ l P ≤ k
    · have h1 := count_forced h y (I P) (P := P) (m := 0) (L := l P) (k := k) (fun v hv => by
        obtain ⟨h1, -, -, h2⟩ := mem_filter.mp hv
        obtain ⟨h3, h4⟩ := mem_filter.mp h1
        exact ⟨mem_wordsOf.mp h3, h4, h2⟩) hh hP.1 (by omega)
      rw [W_zero hc, one_mul] at h1
      exact le_trans (by exact_mod_cast h1) (W_ratio hc hl hP.2)
    · have : I P = ∅ := by
        simp only [I]
        rw [filter_eq_empty_iff]
        exact fun v _ h => hP ⟨h.1, h.2.1⟩
      rw [this, card_empty, Nat.cast_zero]
      positivity
  have hN : W c β k ≤ F c h k + C.card + ∑ P ∈ M, (I P).card := by
    rw [← hV]
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      (card_union_le _ _) card_biUnion_le))
  have hN' : (W c β k : ℝ) ≤ F c h k + C.card + ∑ P ∈ M, ((I P).card : ℝ) := by
    exact_mod_cast hN
  have h1 := sum_le_sum hI
  rw [← sum_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) (W c β k))
  linarith

/-- The same after one more letter `a`. The hypothesis `1 ≤ l P` also makes `w a` good. -/
theorem lower_snoc (hc : MatchSeq c μ) (hl : Constants (Fintype.card β) μ lam) {w : List β}
    {a : β} (hw : Good c w) (M : Finset ℕ) (l : ℕ → ℕ)
    (hM : ∀ P d, 1 ≤ P → 1 ≤ d → P + d ≤ w.length + 1 →
      (∀ i < d, (w ++ [a])[w.length-i]? = (w ++ [a])[w.length-i-P]?) →
      P ∈ M ∧ 1 ≤ l P ∧ l P + d ≤ c P)
    {K : ℝ} (hK : ∑ P ∈ M, lam^(l P) ≤ K) (k : ℕ) :
    (1 - lam^2 * feeRate (Fintype.card β) μ lam - K) * W c β k ≤ F c (w ++ [a]) k := by
  have hg : Good c (w ++ [a]) := good_snoc hw fun p h1 h2 h3 => by
    have := hc.lt h1
    have := (hM p (c p) h1 (by omega) h2 h3).2
    omega
  refine F_lower hc hl (by simp) hg M l (fun P d h1 h2 h3 h4 => ?_) hK k
  rw [List.length_append, List.length_singleton] at h3
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at h4
  have := hM P d h1 h2 h3 h4
  exact ⟨this.1, this.2.2⟩

end PowerFree
