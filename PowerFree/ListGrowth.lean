module

public import Mathlib.Analysis.Real.Sqrt
public import PowerFree.BelowTwo

@[expose] public section

/-!
# Growth for lists

Let `h` be a word whose last letter occurs only once in `h`. In a power that ends after `h`
this letter has no equal letter `p` places earlier, so all `c p` repeated letters come after `h` and
are determined by the letters before them. If every list has `q` letters, the numbers `N k` of good
continuations of `h` therefore satisfy `q * N k ≤ N (k+1) + ∑ p, N (k + 1 - c p)`
(`mul_countFrom_le`), and they grow at least by the factor `b` if
`b + ∑ p, (1 / b) ^ (c p - 1) ≤ q` (`countFrom_growth`). Here `c 1 = 1` is allowed.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (Path Forced forced_agree continuations mem_continuations geom_le)

variable {α : Type} {c : ℕ → ℕ} {choices : List α → Finset α}

theorem path_append {h v : List α} {a : α} (hv : Path choices h v) (ha : a ∈ choices (h ++ v)) :
    Path choices h (v ++ [a]) := by
  intro v₁ b v₂ he
  rcases List.eq_nil_or_concat v₂ with rfl | ⟨v', d, rfl⟩
  · obtain ⟨rfl, h3⟩ := List.append_inj' he rfl
    obtain rfl := (List.cons.inj h3).1
    exact ha
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at he
    exact hv v₁ b v' (List.append_inj_left' he rfl)

theorem path_take {h v : List α} (hv : Path choices h v) (m : ℕ) : Path choices h (v.take m) :=
  fun v₁ a v₂ he => hv v₁ a (v₂ ++ v.drop m)
    (by rw [← List.cons_append, ← List.append_assoc, ← he, List.take_append_drop])

section Growth
variable {u : List α} {x : α} {q : ℕ} (hx : x ∉ u)
include hx

/-- The words that end with a new power of period `p` are determined by their first
`k + 1 - c p` letters. -/
theorem mul_countFrom_le (hc : ∀ p, 1 ≤ p → 1 ≤ c p) {k : ℕ}
    (hq : ∀ v : List α, v.length = k → (choices (u ++ [x] ++ v)).card = q) :
    q * countFrom c choices (u ++ [x]) k ≤ countFrom c choices (u ++ [x]) (k+1) +
      ∑ p ∈ (Icc 1 (u.length+k+2)).filter (fun p => c p ≤ k+1),
        countFrom c choices (u ++ [x]) (k+1-c p) := by
  obtain ⟨h, hh⟩ : ∃ h, h = u ++ [x] := ⟨_, rfl⟩
  have hl : h.length = u.length + 1 := by simp [hh]
  rw [← hh] at hq ⊢
  let G := (continuations choices h k).filter fun v => Good c (h ++ v)
  let E := (continuations choices h (k+1)).filter fun w => Good c (h ++ w.take k)
  let bad : ℕ → Finset (List α) := fun p => E.filter fun w => Forced h w p (k+1-c p) (k+1)
  have hE : q * countFrom c choices h k ≤ E.card := by
    have h1 : (G.sigma fun v => choices (h ++ v)).card = q * countFrom c choices h k := by
      rw [card_sigma, sum_const_nat (m := q) fun v hv =>
        hq v (mem_continuations.mp (mem_filter.mp hv).1).1, mul_comm]
      rfl
    rw [← h1]
    refine card_le_card_of_injOn (fun y => y.1 ++ [y.2]) ?_ ?_
    · rintro ⟨v, a⟩ hy
      obtain ⟨hv, ha⟩ := mem_sigma.mp hy
      obtain ⟨h2, h3⟩ := mem_filter.mp hv
      obtain ⟨h4, h5⟩ := mem_continuations.mp h2
      refine mem_filter.mpr ⟨mem_continuations.mpr ⟨by simp [h4], path_append h5 ha⟩, ?_⟩
      rw [List.take_append_of_le_length h4.ge, List.take_of_length_le h4.le]
      exact h3
    · rintro ⟨v, a⟩ _ ⟨v', a'⟩ _ he
      obtain ⟨h2, h3⟩ := List.append_inj' he rfl
      simp only [List.cons.injEq, and_true] at h2 h3
      subst h2 h3
      rfl
  have hsub : E ⊆ ((continuations choices h (k+1)).filter fun w => Good c (h ++ w)) ∪
      ((Icc 1 (u.length+k+2)).filter (fun p => c p ≤ k+1)).biUnion bad := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_filter.mp hw
    have hlen := (mem_continuations.mp hw1).1
    rw [mem_union]
    by_cases hgw : Good c (h ++ w)
    · exact .inl (mem_filter.mpr ⟨hw1, hgw⟩)
    right
    obtain ⟨s, p, hP⟩ := not_good hgw
    have hp := hP.1
    have hP2 := hP.2.1
    have hcp := hc p hp
    rw [List.length_append, hlen] at hP2
    have hend : s + p + c p = h.length + k + 1 := by
      by_contra hne
      refine hw2 s p (hP.congr fun i hi => ?_)
      rw [← List.take_length_add_append, List.getElem?_take_of_lt (by omega)]
    have hs : h.length ≤ s + p := by
      by_contra hlt
      have h1 := hP.2.2 (u.length - (s+p)) (by omega)
      rw [show s + p + (u.length - (s+p)) = u.length by omega, hh, List.append_assoc,
        List.getElem?_append_left (by omega), List.getElem?_append_right le_rfl] at h1
      simp only [Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at h1
      exact hx (List.mem_of_getElem? h1)
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr (by omega), by omega⟩,
      mem_filter.mpr ⟨hw, fun i h1 h2 => ?_⟩⟩
    have h3 := hP.2.2 (i - (k+1-c p)) (by omega)
    rw [show s + p + (i - (k+1-c p)) = h.length + i by omega,
      List.getElem?_append_right (i := h.length + i) (by omega), Nat.add_sub_cancel_left] at h3
    rw [← h3]
    congr 1
    omega
  refine (hE.trans ((card_le_card hsub).trans (card_union_le _ _))).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun p hp => ?_)) _)
  obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
  have hp1 := (mem_Icc.mp hp1).1
  have hcp := hc p hp1
  refine card_le_card_of_injOn (List.take (k+1-c p)) (fun w hw => ?_) fun w hw w' hw' he => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp (mem_filter.mp hw).1
    obtain ⟨h3, h4⟩ := mem_continuations.mp h1
    refine mem_filter.mpr ⟨mem_continuations.mpr ⟨by rw [List.length_take]; omega,
      path_take h4 _⟩, ?_⟩
    have h5 : w.take (k+1-c p) = (w.take k).take (k+1-c p) := by
      rw [List.take_take]
      congr 1
      omega
    rw [← List.take_append_drop (k+1-c p) (w.take k), ← h5, ← List.append_assoc] at h2
    exact h2.left
  · obtain ⟨h1, h2⟩ := mem_filter.mp hw
    obtain ⟨h3, h4⟩ := mem_filter.mp hw'
    have h5 := forced_agree (by simp [hh]) hp1 h2 h4 he
    rwa [List.take_of_length_le (mem_continuations.mp (mem_filter.mp h1).1).1.le,
      List.take_of_length_le (mem_continuations.mp (mem_filter.mp h3).1).1.le] at h5

variable {b : ℝ} (hb : 1 ≤ b)
  (hs : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p) → b + ∑ p ∈ s, (1/b)^(c p - 1) ≤ q)
include hb hs

theorem countFrom_growth (hc : ∀ p, 1 ≤ p → 1 ≤ c p) (k : ℕ)
    (hq : ∀ v : List α, v.length ≤ k → (choices (u ++ [x] ++ v)).card = q) :
    b * countFrom c choices (u ++ [x]) k ≤ countFrom c choices (u ++ [x]) (k+1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    let N : ℕ → ℝ := fun k => countFrom c choices (u ++ [x]) k
    have hb0 : 0 < b := by linarith
    have ratio : ∀ i ≤ k, N (k-i) ≤ (1/b)^i * N k := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ihi =>
        have h1 := ih (k-(i+1)) (by omega) fun v hv => hq v (by omega)
        rw [show k-(i+1)+1 = k-i by omega, ← le_div_iff₀' hb0] at h1
        calc N (k-(i+1)) ≤ N (k-i) / b := h1
          _ ≤ (1/b)^i * N k / b := div_le_div_of_nonneg_right (ihi (by omega)) hb0.le
          _ = _ := by ring
    have h1 : (q : ℝ) * N k ≤ N (k+1) +
        ∑ p ∈ (Icc 1 (u.length+k+2)).filter (fun p => c p ≤ k+1), N (k+1-c p) := by
      simp only [N]
      exact_mod_cast mul_countFrom_le hx hc fun v hv => hq v hv.le
    have h2 := mul_le_mul_of_nonneg_right
      (hs ((Icc 1 (u.length+k+2)).filter fun p => c p ≤ k+1)
        fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).1)
      (Nat.cast_nonneg (α := ℝ) (countFrom c choices (u ++ [x]) k))
    have h3 : ∑ p ∈ (Icc 1 (u.length+k+2)).filter (fun p => c p ≤ k+1), N (k+1-c p) ≤
        (∑ p ∈ (Icc 1 (u.length+k+2)).filter (fun p => c p ≤ k+1), (1/b)^(c p - 1)) * N k := by
      rw [sum_mul]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h4, h5⟩ := mem_filter.mp hp
      have h6 := hc p (mem_Icc.mp h4).1
      rw [show k+1-c p = k-(c p - 1) by omega]
      exact ratio _ (by omega)
    change b * N k ≤ N (k+1)
    change _ ≤ (q : ℝ) * N k at h2
    linarith

theorem countFrom_pos (hg : Good c (u ++ [x])) (hc : ∀ p, 1 ≤ p → 1 ≤ c p) (k : ℕ)
    (hq : ∀ v : List α, v.length < k → (choices (u ++ [x] ++ v)).card = q) :
    0 < countFrom c choices (u ++ [x]) k := by
  induction k with
  | zero => rw [countFrom_zero, ite_eq_left hg]; exact one_pos
  | succ k ih =>
    have h1 := countFrom_growth hx hb hs hc k fun v hv => hq v (by omega)
    have h2 : (0:ℝ) < countFrom c choices (u ++ [x]) k := by
      exact_mod_cast ih fun v hv => hq v (by omega)
    exact_mod_cast (mul_pos (by linarith : 0 < b) h2).trans_le h1

end Growth

theorem good_singleton (hc : ∀ p, 1 ≤ p → 1 ≤ c p) (a : α) : Good c [a] := by
  rintro s p ⟨h1, h2, -⟩
  have := hc p h1
  simp only [List.length_singleton] at h2
  omega

/-- The growth from the empty word. -/
theorem countFrom_growth_nil {q : ℕ} {b : ℝ} (hb : 1 ≤ b)
    (hs : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p) → b + ∑ p ∈ s, (1/b)^(c p - 1) ≤ q)
    (hc : ∀ p, 1 ≤ p → 1 ≤ c p) (k : ℕ)
    (hq : ∀ v : List α, v.length ≤ k → (choices v).card = q) :
    b * countFrom c choices [] k ≤ countFrom c choices [] (k+1) := by
  cases k with
  | zero =>
    have h1 := hs ∅ (by simp)
    rw [sum_empty, add_zero] at h1
    rw [countFrom_succ, countFrom_zero, sum_congr rfl fun a _ => by
      rw [countFrom_zero, List.nil_append, ite_eq_left (good_singleton hc a)], sum_const,
      hq [] le_rfl]
    simpa [good_nil] using h1
  | succ k =>
    rw [countFrom_succ, countFrom_succ (k := k+1)]
    push_cast
    rw [mul_sum]
    exact sum_le_sum fun a _ => countFrom_growth (u := []) (List.not_mem_nil)
      hb hs hc k fun v hv => hq _ (by simp; omega)

theorem countFrom_pos_nil {q : ℕ} {b : ℝ} (hb : 1 ≤ b)
    (hs : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p) → b + ∑ p ∈ s, (1/b)^(c p - 1) ≤ q)
    (hc : ∀ p, 1 ≤ p → 1 ≤ c p) (k : ℕ)
    (hq : ∀ v : List α, v.length < k → (choices v).card = q) : 0 < countFrom c choices [] k := by
  induction k with
  | zero => rw [countFrom_zero, ite_eq_left good_nil]; exact one_pos
  | succ k ih =>
    have h1 := countFrom_growth_nil hb hs hc k fun v hv => hq v (by omega)
    have h2 : (0:ℝ) < countFrom c choices [] k := by exact_mod_cast ih fun v hv => hq v (by omega)
    exact_mod_cast (mul_pos (by linarith : 0 < b) h2).trans_le h1

/-- With `c p = p / t + 1` and `b = 1 + √t` the condition reads `t + 2 √t ≤ q`. -/
theorem sum_div_le {t : ℕ} (ht : 1 ≤ t) (s : Finset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) :
    1 + √t + ∑ p ∈ s, (1/(1 + √t))^(p/t + 1 - 1) ≤ t + 2 * √t := by
  have h0 : 0 < √(t:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ht)
  have h1 : √(t:ℝ) * √t = t := Real.mul_self_sqrt (Nat.cast_nonneg t)
  have hx0 : 0 ≤ 1/(1 + √(t:ℝ)) := by positivity
  have hx1 : 1/(1 + √(t:ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hr : ∀ M, ∑ p ∈ range (t*M), (1/(1 + √(t:ℝ)))^(p/t) =
      t * ∑ j ∈ range M, (1/(1 + √(t:ℝ)))^j := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
      congr 1
      rw [sum_congr rfl fun i hi => by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (mem_range.mp hi), add_zero]]
      simp
  obtain ⟨M, hM⟩ := s.exists_nat_subset_range
  have h2 : insert 0 s ⊆ range (t*(M+1)) := by
    intro p hp
    rw [mem_range]
    have h3 := Nat.le_mul_of_pos_left (M+1) ht
    rcases mem_insert.mp hp with rfl | hp
    · omega
    · have := mem_range.mp (hM hp)
      omega
  have h3 := (sum_le_sum_of_subset_of_nonneg h2 fun p _ _ => pow_nonneg hx0 (p/t)).trans
    (hr (M+1)).le
  rw [sum_insert fun h => absurd (hs 0 h) (by omega), Nat.zero_div, pow_zero] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (geom_le hx0 hx1 _) (Nat.cast_nonneg t))
  have h5 : (t:ℝ) * (1/(1 - 1/(1 + √t))) = t + √t := by
    have h6 : (1:ℝ) - 1/(1 + √t) = √t/(1 + √t) := by field_simp; ring
    rw [h6, one_div_div, mul_div_assoc', div_eq_iff h0.ne']
    linear_combination (-1 : ℝ) * h1
  rw [h5] at h4
  simp only [Nat.add_sub_cancel]
  linarith

end PowerFree
