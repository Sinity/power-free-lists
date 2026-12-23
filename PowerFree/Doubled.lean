module

public import PowerFree.Growth

@[expose] public section

/-!
# Words that begin or end with a doubled letter

The reverse of a good word is good. So as many good words end with a doubled letter as begin with
one (`card_ends_doubled`). If three equal letters in a row are forbidden, the number of words that
begin with a doubled letter is known up to a small error (`doubled_succ_le`, `le_doubled_succ`).
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (wordsOf mem_wordsOf Forced)

variable {α β : Type} {c : ℕ → ℕ} {μ : ℕ} {lam : ℝ}

/-! ## Reversal -/

theorem Power.reverse {w : List α} {s p : ℕ} (h : Power c w s p) :
    Power c w.reverse (w.length - s - p - c p) p := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by rw [List.length_reverse]; omega, fun i hi => ?_⟩
  have h4 := h3 (c p - 1 - i) (by omega)
  rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega),
    show w.length - 1 - (w.length - s - p - c p + i) = s + p + (c p - 1 - i) by omega,
    show w.length - 1 - (w.length - s - p - c p + p + i) = s + (c p - 1 - i) by omega, h4]

theorem Good.reverse {w : List α} (h : Good c w) : Good c w.reverse := by
  intro s p hP
  have h1 := hP.reverse
  rw [List.reverse_reverse] at h1
  exact h _ _ h1

/-! ## Counting -/

variable [Fintype β]

/-- Count words by their first letter. -/
theorem card_filter_cons (Q : List β → Prop) [DecidablePred Q] (k : ℕ) :
    ((wordsOf β (k+1)).filter Q).card = ∑ a, ((wordsOf β k).filter fun v => Q (a :: v)).card := by
  have h : (wordsOf β (k+1)).filter Q =
      univ.biUnion fun a => ((wordsOf β k).filter fun v => Q (a :: v)).image (List.cons a) := by
    ext v
    simp only [mem_filter, mem_wordsOf, mem_biUnion, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      cases v with
      | nil => simp at h1
      | cons a v => exact ⟨a, v, ⟨by simpa using h1, h2⟩, rfl⟩
    · rintro ⟨a, v, ⟨h1, h2⟩, rfl⟩
      exact ⟨by simpa using h1, h2⟩
  rw [h, card_biUnion]
  · exact sum_congr rfl fun a _ => card_image_of_injective _ List.cons_injective
  · intro a _ b _ hne
    refine disjoint_left.mpr fun v ha hb => ?_
    obtain ⟨s, _, rfl⟩ := mem_image.mp ha
    obtain ⟨t, _, ht⟩ := mem_image.mp hb
    exact hne (List.cons.inj ht).1.symm

variable [Inhabited β]

/-- The number of good continuations of a doubled letter. -/
noncomputable def doubled (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] (k : ℕ) : ℕ :=
  F c [(default : β), default] k

theorem F_pair (y : β) (k : ℕ) : F c [y, y] k = doubled c β k := by
  have := F_perm (c := c) (Equiv.swap y default) [y, y] k
  simpa [doubled] using this.symm

/-- The good words after `y` of length `k + 1` that end with a doubled letter. -/
noncomputable def endsDoubled (c : ℕ → ℕ) (y : β) (k : ℕ) : Finset (List β) :=
  (wordsOf β (k+1)).filter fun v => Good c (y :: v) ∧ (y :: v)[k+1]? = (y :: v)[k]?

omit [Inhabited β] in
theorem card_endsDoubled_le (a b : β) (k : ℕ) :
    (endsDoubled c a k).card ≤ (endsDoubled c b k).card := by
  have hπ := (Equiv.swap a b).injective
  refine card_le_card_of_injOn (List.map (Equiv.swap a b)) (fun v hv => ?_)
    (List.map_injective_iff.mpr hπ).injOn
  obtain ⟨h1, h2, h3⟩ := mem_filter.mp (mem_coe.mp hv)
  have e : b :: v.map (Equiv.swap a b) = (a :: v).map (Equiv.swap a b) := by simp
  refine mem_coe.mpr (mem_filter.mpr ⟨?_, ?_, ?_⟩)
  · rw [mem_wordsOf, List.length_map]
    exact mem_wordsOf.mp h1
  · rw [e]
    exact (good_map fun x _ y _ h => hπ h).mpr h2
  · rw [e, List.getElem?_map, List.getElem?_map, h3]

theorem card_ends_doubled (y : β) (k : ℕ) : (endsDoubled c y k).card = doubled c β k := by
  let A := (wordsOf β (k+1+1)).filter fun w => Good c w ∧ w[k+1]? = w[k]?
  let B := (wordsOf β (k+1+1)).filter fun w => Good c w ∧ w[0]? = w[1]?
  have hA : A.card = Fintype.card β * (endsDoubled c y k).card := by
    refine (card_filter_cons (β := β) (fun w => Good c w ∧ w[k+1]? = w[k]?) (k+1)).trans ?_
    rw [← card_univ, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun a _ =>
      le_antisymm (card_endsDoubled_le a y k) (card_endsDoubled_le y a k)
  have hB : B.card = Fintype.card β * doubled c β k := by
    refine (card_filter_cons (β := β) (fun w => Good c w ∧ w[0]? = w[1]?) (k+1)).trans ?_
    rw [← card_univ, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a _ => ?_
    refine (card_filter_cons (fun v => Good c (a :: v) ∧ (a :: v)[0]? = (a :: v)[1]?) k).trans ?_
    rw [sum_eq_single a]
    · rw [← F_pair a k]
      unfold F
      congr 1
      exact filter_congr fun v _ => by simp
    · intro b _ hb
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro v _ ⟨-, h⟩
      exact hb (by simpa using h.symm)
    · exact fun h => absurd (mem_univ a) h
  have hAB : A.card = B.card := by
    refine card_nbij' List.reverse List.reverse (fun w hw => ?_) (fun w hw => ?_)
      (fun w _ => List.reverse_reverse w) fun w _ => List.reverse_reverse w
    all_goals
      obtain ⟨h1, h2, h3⟩ := mem_filter.mp (mem_coe.mp hw)
      have hl := mem_wordsOf.mp h1
      refine mem_coe.mpr (mem_filter.mpr
        ⟨mem_wordsOf.mpr (by rw [List.length_reverse, hl]), h2.reverse, ?_⟩)
      rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega), hl]
    · simpa using h3
    · rw [show k + 1 + 1 - 1 - (k+1) = 0 by omega, show k + 1 + 1 - 1 - k = 1 by omega]
      exact h3
  rw [hA, hB] at hAB
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos hAB

/-! ## Two bounds -/

theorem W_succ_eq (k : ℕ) : W c β (k+1) = ∑ a : β, F c [default, a] k := by
  unfold W
  rw [F_succ]
  rfl

/-- After a doubled letter the same letter is forbidden. -/
theorem doubled_succ_le (h1 : c 1 = 2) (k : ℕ) :
    doubled c β (k+1) + doubled c β k ≤ W c β (k+1) := by
  have h2 : ¬ Good c ([(default : β), default] ++ [default]) := fun h =>
    h 0 1 ⟨one_pos, by simp [h1], fun i hi => by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> rfl⟩
  have h3 : doubled c β (k+1) = ∑ a : β, F c ([default, default] ++ [a]) k := F_succ _ k
  rw [h3, W_succ_eq, ← add_sum_erase univ _ (mem_univ (default : β)), F_bad h2, Nat.zero_add,
    ← add_sum_erase univ (fun a : β => F c [default, a] k) (mem_univ default), Nat.add_comm]
  exact Nat.add_le_add_left (sum_le_sum fun a _ => F_append [default] [default, a] k) _

theorem W_succ_add_doubled_le (h1 : c 1 = 2) (k : ℕ) :
    W c β (k+2) + doubled c β k ≤ Fintype.card β * W c β (k+1) := by
  have h2 := doubled_succ_le (β := β) h1 k
  have h3 : ∑ a ∈ univ.erase (default : β), F c [default, a] (k+1) ≤
      (Fintype.card β - 1) * W c β (k+1) := by
    rw [← card_univ, ← card_erase_of_mem (mem_univ (default : β)), ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun a _ => F_le_W (by simp) _
  have h4 : W c β (k+2) = doubled c β (k+1) +
      ∑ a ∈ univ.erase (default : β), F c [default, a] (k+1) := by
    rw [W_succ_eq, ← add_sum_erase univ _ (mem_univ (default : β))]
    rfl
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card β = n + 1 := ⟨_, (Nat.succ_pred Fintype.card_pos.ne').symm⟩
  rw [hn, Nat.add_sub_cancel] at h3
  rw [hn, h4, Nat.add_mul, Nat.one_mul]
  omega

/-- The words after `a b` that are lost after `a a b`: a power of period `i + 3` begins at the
first letter. -/
theorem F_le_doubled_append (hc : MatchSeq c μ) {a b : β} (hab : a ≠ b) (k : ℕ) :
    F c [a, b] k ≤ F c [a, a, b] k +
      ∑ i ∈ (range (k+1)).filter (fun i => i + c (i+3) ≤ k),
        W c β i * W c β (k - (i + c (i+3))) := by
  let V := (wordsOf β k).filter fun v => Good c ([a, b] ++ v)
  let I := fun i => V.filter fun v => Forced [a, a, b] v (i+3) i (i + c (i+3))
  have hsub : V ⊆ ((wordsOf β k).filter fun v => Good c ([a, a, b] ++ v)) ∪
      ((range (k+1)).filter fun i => i + c (i+3) ≤ k).biUnion I := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_filter.mp hv
    have hl := mem_wordsOf.mp h1
    rw [mem_union]
    by_cases hg : Good c ([a, a, b] ++ v)
    · exact Or.inl (mem_filter.mpr ⟨h1, hg⟩)
    right
    obtain ⟨s, p, hP⟩ := not_good hg
    have hp := hP.1
    have hcp := hc.lt hp
    have hlP := hP.2.1
    simp only [List.length_append, List.length_cons, List.length_nil, hl] at hlP
    rcases Nat.eq_zero_or_pos s with rfl | hs
    swap
    · refine absurd (hP.congr (s' := s-1) fun i _ => ?_) (h2 (s-1) p)
      rw [show s + i = s - 1 + i + 1 by omega]
      rfl
    have h3 : 3 ≤ p := by
      by_contra hn
      have : p = 1 ∨ p = 2 := by omega
      rcases this with rfl | rfl
      · exact hab (by simpa using hP.2.2 1 (by omega))
      · exact hab (by simpa using hP.2.2 0 (by omega))
    obtain ⟨i, rfl⟩ : ∃ i, p = i + 3 := ⟨p-3, by omega⟩
    refine mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩,
      mem_filter.mpr ⟨hv, fun j hj1 hj2 => ?_⟩⟩
    have h4 := hP.2.2 (j-i) (by omega)
    rw [show 0 + (i+3) + (j-i) = [a, a, b].length + j by simp; omega,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h4
    rw [← h4]
    congr 1
    simp only [List.length_cons, List.length_nil]
    omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl
    (card_biUnion_le.trans (sum_le_sum fun i hi => ?_))))
  have h1 := (mem_filter.mp hi).2
  refine count_forced [a, a, b] b (I i) (P := i+3) (fun v hv => ?_) (by simp) (by omega) (by omega)
  obtain ⟨h2, h3⟩ := mem_filter.mp hv
  obtain ⟨h4, h5⟩ := mem_filter.mp h2
  exact ⟨mem_wordsOf.mp h4, Good.right (x := [a]) (by simpa using h5), h3⟩

theorem le_doubled_succ (hc : MatchSeq c μ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {k : ℕ}
    (hs : ∀ j < k, (W c β j : ℝ) ≤ lam * W c β (j+1)) (hx : Fintype.card β * lam^2 < 1) :
    (W c β (k+1) : ℝ) - doubled c β k ≤ doubled c β (k+1) +
      (Fintype.card β - 1) * (lam^4/(1 - Fintype.card β * lam^2) * W c β k) := by
  obtain ⟨T, hT⟩ : ∃ T, T = lam^4/(1 - Fintype.card β * lam^2) * W c β k := ⟨_, rfl⟩
  have h2 : ∀ a ∈ univ.erase (default : β),
      (F c [default, a] k : ℝ) ≤ F c [default, default, a] k + T := by
    intro a ha
    have h3 : (F c [default, a] k : ℝ) ≤ F c [default, default, a] k +
        ∑ i ∈ (range (k+1)).filter (fun i => i + c (i+3) ≤ k),
          (W c β i : ℝ) * W c β (k - (i + c (i+3))) := by
      exact_mod_cast F_le_doubled_append (β := β) hc (ne_of_mem_erase ha).symm k
    refine h3.trans (add_le_add le_rfl ?_)
    calc _ ≤ ∑ i ∈ (range (k+1)).filter (fun i => i + c (i+3) ≤ k),
          lam^4 * W c β k * (Fintype.card β * lam^2)^i := by
          refine sum_le_sum fun i hi => ?_
          have h4 := (mem_filter.mp hi).2
          have h5 := hc.add_sub_le le_rfl (show 1 ≤ i + 3 by omega)
          have h6 := hc.two_le
          have h7 : (W c β i : ℝ) ≤ (Fintype.card β : ℝ)^i := by
            exact_mod_cast W_le_pow (β := β) hc i
          have h8 := ratio_of_step h0 hs h4
          have h9 : lam^(i + c (i+3)) ≤ lam^(4 + 2*i) := pow_le_pow_of_le_one h0 h1 (by omega)
          calc _ ≤ (Fintype.card β : ℝ)^i * (lam^(4 + 2*i) * W c β k) :=
                mul_le_mul h7 (h8.trans (mul_le_mul_of_nonneg_right h9 (by positivity)))
                  (by positivity) (by positivity)
            _ = _ := by rw [pow_add, pow_mul, mul_pow]; ring
      _ ≤ lam^4 * W c β k * (1/(1 - Fintype.card β * lam^2)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (LargeLists.geom_le (by positivity) hx _) (by positivity)
      _ = T := by rw [hT]; ring
  have h3 := sum_le_sum h2
  rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one, hT] at h3
  have h4 : (W c β (k+1) : ℝ) = doubled c β k +
      ∑ a ∈ univ.erase (default : β), (F c [default, a] k : ℝ) := by
    rw [W_succ_eq, ← add_sum_erase univ _ (mem_univ (default : β)), Nat.cast_add, Nat.cast_sum]
    rfl
  have h5 : ∑ a ∈ univ.erase (default : β), (F c [default, default, a] k : ℝ) ≤
      doubled c β (k+1) := by
    have h6 : doubled c β (k+1) = ∑ a : β, F c [default, default, a] k := F_succ _ k
    rw [h6]
    exact_mod_cast sum_le_sum_of_subset (erase_subset (default : β) univ)
  linarith

end PowerFree
