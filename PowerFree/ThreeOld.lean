module

public import PowerFree.ThreeGap

@[expose] public section

/-!
# Letters of the history, for three letters and exponents up to `5/2`

A new letter `o` is better than a letter `y` of `S` by at least the fee at `S`
(`LowSeq.gap_old`). Let `R` be the part of
`S` after the last `y`. It has at most two letters, and they are equal. The exchange of `o` and `y`
gains the words that begin with a word `p` of period `|R| + 1`. If `c (|R| + 1) = |R| + 2`, only one
letter is forbidden after `S o p` (`LowSeq.lower_one_partner`). In the other case `S` ends with
`y x x` and `c 3 = 5` (`LowSeq.lower_three`).
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (get_ne mid_mid mid_left)

variable {β : Type} [Fintype β] [Inhabited β] {c : ℕ → ℕ}

/-- The share `4618/10000` of the words after `S o p` covers the fee and what the exchange loses. -/
theorem LowSeq.gap_old_of_lower (hs : LowSeq c) (hq : Fintype.card β = 3) {B R p : List β}
    {y o : β} (hS : Good c (B ++ y :: R)) (hy : y ∉ R) (ho : o ∉ B ++ y :: R)
    (hpl : p.length + 1 = c (R.length+1))
    (hp : ∀ i, (B ++ y :: R).length + 1 ≤ i → i < (B ++ y :: R).length + 1 + p.length →
      ((B ++ y :: R) ++ o :: p)[i]? = ((B ++ y :: R) ++ o :: p)[i-(R.length+1)]?) {k : ℕ}
    {f : ℝ} (hf : Absorbed c β ((B ++ y :: R).length+1) k f)
    (h : c (R.length+1) < k → 4618/10000 * (W c β (k - c (R.length+1) + 1) : ℝ) ≤
      F c ((B ++ y :: R) ++ o :: p) (k - c (R.length+1) + 1)) :
    (F c ((B ++ y :: R) ++ [y]) k : ℝ) + (crossing c β ((B ++ y :: R).length+1) k + f) ≤
      F c ((B ++ y :: R) ++ [o]) k := by
  have hc := hs.matchSeq
  have h1 := exchange hc hS hy ho hpl hp k
  have hL : (B ++ y :: R).length = B.length + 1 + R.length := by simp; omega
  rcases Nat.lt_or_ge (c (R.length+1)) k with hk | hk
  · rw [ite_eq_left hk.le] at h1
    have h3 := hs.crossing_add_le hq (by omega) hk.le
      (hs.absorbed_mono hq (show 1 ≤ R.length+1 by omega) (by omega) hf)
    have h4 := (hs.growth hq (β := β) (k - c (R.length+1))).1
    have h5 := h hk
    have h6 : (0:ℝ) ≤ W c β (k - c (R.length+1) + 1) := by positivity
    linarith
  · rw [crossing_eq_zero hc (e := R.length+1) (by omega) hk] at h1
    have h3 : (0:ℝ) ≤ if c (R.length+1) ≤ k then
        (F c ((B ++ y :: R) ++ o :: p) (k - c (R.length+1) + 1) : ℝ) else 0 := by
      split <;> positivity
    have h4 := hc.add_sub_le (show 1 ≤ R.length+1 by omega)
      (show R.length+1 ≤ (B ++ y :: R).length+1 by omega)
    have h5 := hf.resolve_right fun h => by omega
    linarith

/-- If `p` has length and period `Q`, the last letter of `S o p` is an `o`, and only the first `o`
stands before it. -/
theorem LowSeq.lower_one_partner (hs : LowSeq c) (hq : Fintype.card β = 3) {S p : List β} {o : β}
    {Q : ℕ} (hS : Good c S) (ho : o ∉ S) (hQ : 1 ≤ Q) (hQS : Q ≤ S.length) (hpl : p.length = Q)
    (hcQ : c Q = Q + 1)
    (hp : ∀ i, S.length + 1 ≤ i → i < S.length + 1 + p.length →
      (S ++ o :: p)[i]? = (S ++ o :: p)[i-Q]?) (k : ℕ) :
    4618/10000 * (W c β k : ℝ) ≤ F c (S ++ o :: p) k := by
  have hc := hs.matchSeq
  have hl : (S ++ o :: p).length = S.length + 1 + Q := by simp; omega
  have h1 := F_lower hc (hs.growthRate hq) (h := S ++ o :: p) (by simp)
    (good_periodic hp hc hS ho hQ (by omega) (by omega)) {Q} (fun _ => 1)
    (fun P d h3 h4 h5 h6 => by
      have h7 := h6 0 h4
      rw [hl] at h5 h7
      rw [show S.length + 1 + Q - 1 - 0 = S.length + Q by omega,
        hp (S.length + Q) (by omega) (by omega), Nat.add_sub_cancel, mid_mid] at h7
      obtain rfl : P = Q := by
        rcases Nat.lt_trichotomy (S.length + Q - P) S.length with h | h | h
        · rw [mid_left h] at h7
          exact absurd h7.symm (get_ne ho _)
        · omega
        · rw [hp _ (by omega) (by omega), mid_left (by omega)] at h7
          exact absurd h7.symm (get_ne ho _)
      refine ⟨mem_singleton_self _, ?_⟩
      by_contra hn
      have h8 := h6 P (by omega)
      rw [hl, show S.length + 1 + P - 1 - P = S.length by omega, mid_mid,
        mid_left (by omega)] at h8
      exact get_ne ho _ h8.symm)
    (fun _ => 753/2000) k (fun P _ => Or.inr ⟨rfl, hs.letterLe hq⟩) (K := 753/2000) (by simp)
  have h2 : (0:ℝ) ≤ W c β k := by positivity
  linarith

theorem getElem?_append_length_add {α : Type*} (B l : List α) (j : ℕ) :
    (B ++ l)[B.length + j]? = l[j]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem periodic_three {α : Type*} (B : List α) (x y o : α) (i : ℕ)
    (h1 : (B ++ y :: [x, x]).length + 1 ≤ i)
    (h2 : i < (B ++ y :: [x, x]).length + 1 + [x, x, o, x].length) :
    ((B ++ y :: [x, x]) ++ o :: [x, x, o, x])[i]? =
      ((B ++ y :: [x, x]) ++ o :: [x, x, o, x])[i-([x, x].length+1)]? := by
  simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2 ⊢
  obtain ⟨j, rfl⟩ : ∃ j, i = B.length + (j+4) := ⟨i - B.length - 4, by omega⟩
  rw [List.append_assoc, show B.length + (j+4) - (0+1+1+1) = B.length + (j+1) by omega,
    getElem?_append_length_add, getElem?_append_length_add]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals rfl

/-- After `y x x o x x o x` the letter `x` is forbidden if `c 3 = 5`. The other visible periods are
2 and some from 5 on, each with one match. -/
theorem LowSeq.lower_three (hs : LowSeq c) (hq : Fintype.card β = 3) {B : List β} {x y o : β}
    (hS : Good c (B ++ y :: [x, x])) (ho : o ∉ B ++ y :: [x, x]) (h3 : c 3 = 5)
    (h4 : ∀ p, 4 ≤ p → p + 2 ≤ c p) (h6 : ∀ p, 6 ≤ p → p + 3 ≤ c p) {k : ℕ} (hk : 2 ≤ k) :
    4618/10000 * (W c β k : ℝ) ≤ F c ((B ++ y :: [x, x]) ++ o :: [x, x, o, x]) k := by
  have hc := hs.matchSeq
  have hl' : GrowthRate c β (197/500) (829/10000) :=
    { hs.growthRate hq with
      crossing_card := hs.crossingLe hq (w := 1) (u := 1) (v := 2) (by omega) (by omega)
        (by omega) h4 h6 (by norm_num) (by norm_num [longRate]) }
  have hg : Good c ((B ++ y :: [x, x]) ++ o :: [x, x, o, x]) :=
    good_periodic (Q := 3) (periodic_three B x y o) hc hS ho (by omega) (by simp)
      (by rw [h3]; simp)
  obtain ⟨hoB, hoy, hox⟩ : o ∉ B ∧ o ≠ y ∧ o ≠ x := by simpa using ho
  rw [List.append_assoc] at hg ⊢
  change Good c (B ++ [y, x, x, o, x, x, o, x]) at hg
  change _ ≤ (F c (B ++ [y, x, x, o, x, x, o, x]) k : ℝ)
  have g := getElem?_append_length_add B [y, x, x, o, x, x, o, x]
  have hl : (B ++ [y, x, x, o, x, x, o, x]).length = B.length + 8 := by simp
  let M := (range (B.length + 9)).filter fun P => 5 ≤ P
  have h2M : 2 ∉ M := fun h => absurd (mem_filter.mp h).2 (by omega)
  have h3M : 3 ∉ insert 2 M := fun h => by
    rcases mem_insert.mp h with h | h
    · omega
    · exact absurd (mem_filter.mp h).2 (by omega)
  have hK : ∑ P ∈ insert 3 (insert 2 M), (if P = 3 then (117/400 : ℝ) else
      (197/500)^(c P - 1)) ≤ 117/400 + ((197/500)^2 + (197/500)^6/(1 - 197/500)) := by
    rw [sum_insert h3M, sum_insert h2M, ite_eq_left rfl, ite_eq_right (by omega), hs.two,
      sum_congr rfl fun P hP => ite_eq_right (by have := (mem_filter.mp hP).2; omega)]
    refine add_le_add le_rfl (add_le_add le_rfl (sum_pow_le (by norm_num) (by norm_num) M
      (fun P => c P - 1) 6 (fun a ha b hb h => ?_) fun a ha => ?_))
    · have ha := (mem_filter.mp ha).2
      have hb := (mem_filter.mp hb).2
      have g1 := h4 a (by omega)
      have g2 := h4 b (by omega)
      rcases Nat.lt_trichotomy a b with h' | h' | h'
      · have := hc.add_sub_le (show 1 ≤ a by omega) h'.le
        omega
      · exact h'
      · have := hc.add_sub_le (show 1 ≤ b by omega) h'.le
        omega
    · have ha := (mem_filter.mp ha).2
      have := h4 a (by omega)
      omega
  have h1 := F_lower hc hl' (by simp) hg (insert 3 (insert 2 M))
    (fun P => if P = 3 then 1 else c P - 1) (fun P d h1 h2 h5 h7 => ?_)
    (fun P => if P = 3 then 117/400 else (197/500)^(c P - 1)) k (fun P _ => ?_) hK
  · have h2 : (0:ℝ) ≤ W c β k := by positivity
    norm_num at h1
    linarith
  · rw [hl] at h5 h7
    have a0 := h7 0 h2
    rw [show B.length + 8 - 1 - 0 = B.length + 7 by omega, g 7] at a0
    change some x = _ at a0
    have a1 : 2 ≤ d → P = 3 := by
      intro hd
      have a1 := h7 1 (by omega)
      rw [show B.length + 8 - 1 - 1 = B.length + 6 by omega, g 6] at a1
      change some o = _ at a1
      rcases Nat.lt_or_ge 6 P with hP | hP
      · rw [List.getElem?_append_left (by omega)] at a1
        exact absurd a1.symm (get_ne hoB _)
      · rw [show B.length + 6 - P = B.length + (6 - P) by omega, g] at a1
        obtain rfl | rfl | rfl | rfl | rfl | rfl :
          P = 1 ∨ P = 2 ∨ P = 3 ∨ P = 4 ∨ P = 5 ∨ P = 6 := by omega
        all_goals first
          | rfl
          | exact absurd (Option.some.inj a1) hox
          | exact absurd (Option.some.inj a1) hoy
    by_cases hP3 : P = 3
    · subst hP3
      refine ⟨mem_insert_self _ _, ?_⟩
      rw [ite_eq_left rfl, h3]
      by_contra hn
      have a2 := h7 4 (by omega)
      rw [show B.length + 8 - 1 - 4 = B.length + 3 by omega, g 3,
        show B.length + 3 - 3 = B.length + 0 by omega, g 0] at a2
      exact hoy (Option.some.inj a2)
    · obtain rfl : d = 1 := by
        by_contra hd
        exact hP3 (a1 (by omega))
      have hP1 : P ≠ 1 := by
        rintro rfl
        rw [show B.length + 7 - 1 = B.length + 6 by omega, g 6] at a0
        exact hox (Option.some.inj a0).symm
      have hP4 : P ≠ 4 := by
        rintro rfl
        rw [show B.length + 7 - 4 = B.length + 3 by omega, g 3] at a0
        exact hox (Option.some.inj a0).symm
      have hcP := hc.lt h1
      rw [ite_eq_right hP3]
      refine ⟨mem_insert_of_mem (mem_insert.mpr ?_), by omega⟩
      by_cases hP2 : P = 2
      · exact Or.inl hP2
      · exact Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩)
  · by_cases hP3 : P = 3
    · subst hP3
      refine Or.inr ⟨ite_eq_left rfl, ?_⟩
      simp only [ite_true]
      refine ⟨by norm_num, fun y' a n hn e1 e2 => ?_⟩
      rw [hl, show B.length + 8 - 1 = B.length + 7 by omega, g 7] at e1
      rw [hl, show B.length + 8 - 3 = B.length + 5 by omega, g 5] at e2
      obtain rfl : x = y' := Option.some.inj e1
      obtain rfl : x = a := Option.some.inj e2
      rw [F_pair, hn]
      exact (hs.growth hq n).2.2 (by omega)
    · simp only [ite_eq_right hP3]
      exact Or.inl le_rfl

/-- A letter `y` of `S` is worse than a new letter `o`, by at least the fee at `S`. -/
theorem LowSeq.gap_old (hs : LowSeq c) (hq : Fintype.card β = 3)
    (h3 : c 3 = 4 ∨ c 3 = 5 ∧ (∀ p, 4 ≤ p → p + 2 ≤ c p) ∧ ∀ p, 6 ≤ p → p + 3 ≤ c p)
    {S : List β} {y o : β} (hS : Good c S) (ho : o ∉ S) (hyS : y ∈ S) {k : ℕ} {f : ℝ}
    (hf : Absorbed c β (S.length+1) k f) :
    (F c (S ++ [y]) k : ℝ) + (crossing c β (S.length+1) k + f) ≤ F c (S ++ [o]) k := by
  obtain ⟨B, R, rfl, hy⟩ := LargeLists.last_split hyS
  have hyo : y ≠ o := by rintro rfl; exact ho hyS
  obtain ⟨x, hx⟩ : ∃ x, ∀ z ∈ R, z = x := by
    have h1 : (univ \ {y, o} : Finset β).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hq, card_pair hyo]
    obtain ⟨x, hx⟩ := card_eq_one.mp h1
    refine ⟨x, fun z hz => ?_⟩
    have h2 : z ∈ univ \ {y, o} := by
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
      exact ⟨by rintro rfl; exact hy hz, by rintro rfl; exact ho (by simp [hz])⟩
    rw [hx] at h2
    exact mem_singleton.mp h2
  have hR : R.length ≤ 2 := by
    by_contra hn
    have hget : ∀ j < R.length, R[j]? = some x := fun j hj => by
      rw [List.getElem?_eq_getElem hj, hx _ (List.getElem_mem hj)]
    refine Good.right (x := B ++ [y]) (by simpa using hS) 0 1
      ⟨one_pos, by rw [hs.one]; omega, fun i hi => ?_⟩
    rw [hs.one] at hi
    rw [hget _ (by omega), hget _ (by omega)]
  have hL : (B ++ y :: R).length = B.length + 1 + R.length := by simp; omega
  by_cases hQ : c (R.length+1) = R.length + 2
  · obtain ⟨p, hpl, hp⟩ := exists_periodic ((B ++ y :: R) ++ [o]) (Q := R.length+1) (by omega)
      (by rw [List.length_append, List.length_singleton]; omega) (R.length+1)
    have e : (B ++ y :: R) ++ [o] ++ p = (B ++ y :: R) ++ o :: p := by simp
    rw [e, List.length_append, List.length_singleton] at hp
    nth_rw 1 [← hpl] at hp
    exact hs.gap_old_of_lower hq hS hy ho (by omega) hp hf fun _ =>
      hs.lower_one_partner hq hS ho (by omega) (by omega) hpl hQ hp _
  · have hR2 : R.length = 2 := by
      by_contra hn
      have h1 : R.length = 0 ∨ R.length = 1 := by omega
      rcases h1 with h1 | h1 <;> rw [h1] at hQ
      · exact hQ hs.one
      · exact hQ hs.two
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hR2
    obtain rfl : a = x := hx a (by simp)
    obtain rfl : b = a := hx b (by simp)
    rcases h3 with h3 | ⟨h3, h4, h6⟩
    · exact absurd h3 hQ
    · exact hs.gap_old_of_lower hq hS hy ho (p := [b, b, o, b]) h3.symm
        (periodic_three B b y o) hf fun hk => hs.lower_three hq hS ho h3 h4 h6 (by omega)

theorem LowSeq.oldLe (hs : LowSeq c) (hq : Fintype.card β = 3)
    (h3 : c 3 = 4 ∨ c 3 = 5 ∧ (∀ p, 4 ≤ p → p + 2 ≤ c p) ∧ ∀ p, 6 ≤ p → p + 3 ≤ c p) :
    OldLe c β := by
  intro S y o hS ho hyS k
  have h1 := hs.gap_old hq h3 hS ho hyS (k := k) (Or.inl le_rfl)
  have h2 := crossing_nonneg (c := c) (β := β) (S.length+1) k
  have h4 : (F c (S ++ [y]) k : ℝ) ≤ F c (S ++ [o]) k := by linarith
  exact_mod_cast h4

end PowerFree
