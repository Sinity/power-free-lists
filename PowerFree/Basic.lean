module

public import LargeLists

@[expose] public section

/-!
# Powers, words and counting functions

A match sequence `c` forbids, for every `p ≥ 1`, that `c p` consecutive letters repeat the letters
`p` places earlier. `Good c w` says that `w` has no such factor. For `c p = p` these are the
square-free words, for `c p = p + 1` the overlap-free words, for `c p = 2 p` the cube-free words.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (wordsOf mem_wordsOf Forced forced_agree exists_perm)

variable {α β : Type} {c : ℕ → ℕ}

/-- A factor of `w` that starts at position `s`, has length `p + c p` and period `p`. -/
def Power (c : ℕ → ℕ) (w : List α) (s p : ℕ) : Prop :=
  0 < p ∧ s + p + c p ≤ w.length ∧ ∀ i < c p, w[s+i]? = w[s+p+i]?

/-- A word without forbidden powers. -/
def Good (c : ℕ → ℕ) (w : List α) : Prop := ∀ s p, ¬ Power c w s p

/-- The sequences for which the comparison is proved: `c 1 ≥ 2`, and every step is at least `μ ≥ 1`.
-/
structure MatchSeq (c : ℕ → ℕ) (μ : ℕ) : Prop where
  one_le : 1 ≤ μ
  two_le : 2 ≤ c 1
  step : ∀ p, 1 ≤ p → c p + μ ≤ c (p+1)

section MatchSeq
variable {μ : ℕ} (hc : MatchSeq c μ)
include hc

theorem MatchSeq.add_mul_le {p : ℕ} (hp : 1 ≤ p) (i : ℕ) : c p + μ * i ≤ c (p+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := hc.step (p+i) (by omega)
    rw [Nat.mul_succ, ← Nat.add_assoc p i 1]
    omega

theorem MatchSeq.add_sub_le {p p' : ℕ} (hp : 1 ≤ p) (h : p ≤ p') : c p + (p' - p) ≤ c p' := by
  have h1 := hc.add_mul_le hp (p'-p)
  have h2 := Nat.le_mul_of_pos_left (p'-p) hc.one_le
  rw [Nat.add_sub_cancel' h] at h1
  omega

theorem MatchSeq.lt {p : ℕ} (hp : 1 ≤ p) : p < c p := by
  have h1 := hc.add_sub_le le_rfl hp
  have h2 := hc.two_le
  omega

end MatchSeq

/-! ## Powers by position -/

theorem not_good {w : List α} (h : ¬ Good c w) : ∃ s p, Power c w s p := by
  unfold Good at h
  push Not at h
  exact h

theorem Power.congr {w w' : List α} {s s' p : ℕ} (h : Power c w s p)
    (he : ∀ i < p + c p, w'[s'+i]? = w[s+i]?) : Power c w' s' p := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, fun i hi => ?_⟩
  · have h4 := he (p + c p - 1) (by omega)
    rw [List.getElem?_eq_getElem (l := w) (by omega)] at h4
    obtain ⟨h5, _⟩ := List.getElem?_eq_some_iff.mp h4
    omega
  · rw [he i (by omega), Nat.add_assoc, he (p+i) (by omega), ← Nat.add_assoc]
    exact h3 i hi

/-- Every letter of a power has an equal letter at distance `p` inside the power. -/
theorem Power.partner {w : List α} {s p i : ℕ} (h : Power c w s p) (hp : p ≤ c p) (h1 : s ≤ i)
    (h2 : i < s + p + c p) :
    (i < s + p ∧ w[i]? = w[i+p]?) ∨ (s + p ≤ i ∧ w[i-p]? = w[i]?) := by
  rcases Nat.lt_or_ge i (s+p) with h3 | h3
  · left
    have h4 := h.2.2 (i-s) (by omega)
    rw [show s + (i-s) = i by omega, show s + p + (i-s) = i + p by omega] at h4
    exact ⟨h3, h4⟩
  · right
    have h4 := h.2.2 (i-s-p) (by omega)
    rw [show s + (i-s-p) = i - p by omega, show s + p + (i-s-p) = i by omega] at h4
    exact ⟨h3, h4⟩

theorem Good.infix {x w y : List α} (h : Good c (x ++ w ++ y)) : Good c w := by
  intro s p hp
  have h1 := hp.2.1
  refine h (x.length+s) p (hp.congr fun i hi => ?_)
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega)]
  congr 1; omega

theorem Good.right {x w : List α} (h : Good c (x ++ w)) : Good c w :=
  Good.infix (x := x) (y := []) (by simpa using h)

theorem Good.left {w y : List α} (h : Good c (w ++ y)) : Good c w :=
  Good.infix (x := []) (y := y) (by simpa using h)

/-- A good word with only one letter is not longer than `c 1`. -/
theorem Good.length_le {w : List α} {a : α} (hw : Good c w) (h : ∀ x ∈ w, x = a) :
    w.length ≤ c 1 := by
  by_contra hn
  refine hw 0 1 ⟨one_pos, by omega, fun i hi => ?_⟩
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    h _ (List.getElem_mem _), h _ (List.getElem_mem _)]

theorem good_map {w : List α} {e : α → β} (he : ∀ a ∈ w, ∀ b ∈ w, e a = e b → a = b) :
    Good c (w.map e) ↔ Good c w := by
  refine forall_congr' fun s => forall_congr' fun p => not_congr ?_
  unfold Power
  rw [List.length_map]
  refine and_congr_right fun h1 => and_congr_right fun h2 => forall₂_congr fun i hi => ?_
  have l1 : s + i < w.length := by omega
  have l2 : s + p + i < w.length := by omega
  simp only [List.getElem?_map, List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l2,
    Option.map_some, Option.some.injEq]
  exact ⟨he _ (List.getElem_mem _) _ (List.getElem_mem _), fun h => by rw [h]⟩

theorem good_of_length {μ : ℕ} (hc : MatchSeq c μ) {w : List α} (h : w.length ≤ 1) : Good c w := by
  rintro s p ⟨h1, h2, -⟩
  have := hc.lt h1
  omega

/-- A word is good if all its proper prefixes are, and no power ends at its last letter. -/
theorem good_snoc {w : List α} {a : α} (hw : Good c w)
    (h : ∀ p, 1 ≤ p → p + c p ≤ w.length + 1 →
      (∀ i < c p, (w ++ [a])[w.length - i]? = (w ++ [a])[w.length - i - p]?) → False) :
    Good c (w ++ [a]) := by
  intro s p hp
  have h2 := hp.2.1
  rw [List.length_append, List.length_singleton] at h2
  by_cases h3 : s + p + c p ≤ w.length
  · exact hw s p (hp.congr fun i hi => (List.getElem?_append_left (by omega)).symm)
  · refine h p hp.1 (by omega) fun i hi => ?_
    have h4 := hp.2.2 (c p - 1 - i) (by omega)
    rw [show w.length - i = s + p + (c p - 1 - i) by omega, ← h4]
    congr 1; omega

/-! ## Words over a finite alphabet -/

section Fin
variable [Fintype β]

/-- The number of words `v` of length `k` with `s v` good. -/
noncomputable def F (c : ℕ → ℕ) (s : List β) (k : ℕ) : ℕ :=
  ((wordsOf β k).filter fun v => Good c (s ++ v)).card

theorem F_zero (s : List β) : F c s 0 = if Good c s then 1 else 0 := by
  have : wordsOf β 0 = {[]} := by ext v; simp
  unfold F
  rw [this, filter_singleton]
  split <;> simp_all

theorem F_succ (s : List β) (k : ℕ) : F c s (k+1) = ∑ a, F c (s ++ [a]) k := by
  unfold F
  have : (wordsOf β (k+1)).filter (fun v => Good c (s ++ v)) =
      univ.biUnion fun a => ((wordsOf β k).filter fun v => Good c (s ++ [a] ++ v)).image
        (List.cons a) := by
    ext v
    simp only [mem_filter, mem_wordsOf, mem_biUnion, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      cases v with
      | nil => simp at h1
      | cons a v => exact ⟨a, v, ⟨by simpa using h1, by simpa using h2⟩, rfl⟩
    · rintro ⟨a, v, ⟨h1, h2⟩, rfl⟩
      exact ⟨by simpa using h1, by simpa using h2⟩
  rw [this, card_biUnion]
  · exact sum_congr rfl fun a _ => card_image_of_injective _ List.cons_injective
  · intro a _ b _ hne
    apply disjoint_left.mpr
    intro v ha hb
    obtain ⟨s, _, rfl⟩ := mem_image.mp ha
    obtain ⟨t, _, ht⟩ := mem_image.mp hb
    exact hne (List.cons.inj ht).1.symm

theorem F_append (x s : List β) (k : ℕ) : F c (x ++ s) k ≤ F c s k := by
  apply card_le_card
  intro v hv
  rw [mem_filter] at hv ⊢
  exact ⟨hv.1, Good.right (x := x) (by simpa using hv.2)⟩

theorem F_bad {s : List β} (h : ¬ Good c s) (k : ℕ) : F c s k = 0 := by
  unfold F
  rw [card_eq_zero, filter_eq_empty_iff]
  intro v _ hv
  exact h hv.left

theorem F_perm (π : β ≃ β) (s : List β) (k : ℕ) : F c (s.map π) k = F c s k := by
  unfold F
  symm
  apply card_bij (fun v _ => v.map π)
  · intro v hv
    simp only [mem_filter, mem_wordsOf, List.length_map] at hv ⊢
    refine ⟨hv.1, ?_⟩
    rw [← List.map_append, good_map (fun a _ b _ h => π.injective h)]
    exact hv.2
  · intro a _ b _ h
    exact List.map_injective_iff.mpr π.injective h
  · intro v hv
    simp only [mem_filter, mem_wordsOf] at hv
    refine ⟨v.map π.symm, ?_, by simp⟩
    simp only [mem_filter, mem_wordsOf, List.length_map]
    refine ⟨hv.1, ?_⟩
    rw [← good_map (e := π) (fun a _ b _ h => π.injective h)]
    simpa using hv.2

/-- The count depends only on the pattern of the letters of the history. -/
theorem F_rename {s : List α} {e e' : α → β} (he : ∀ a ∈ s, ∀ b ∈ s, e a = e b → a = b)
    (he' : ∀ a ∈ s, ∀ b ∈ s, e' a = e' b → a = b) (k : ℕ) :
    F c (s.map e) k = F c (s.map e') k := by
  have hx : ∀ x ∈ s.map e, ∃ a ∈ s, e a = x := by simp
  let f : β → β := fun x => if h : x ∈ s.map e then e' (hx x h).choose else x
  have hfe : ∀ a ∈ s, f (e a) = e' a := by
    intro a ha
    have h : e a ∈ s.map e := List.mem_map_of_mem ha
    simp only [f, h, dite_eq_left]
    have := (hx _ h).choose_spec
    rw [he _ this.1 _ ha this.2]
  obtain ⟨π, hπ⟩ := exists_perm (s.map e).toFinset f (by
    intro x hx' y hy' hxy
    simp only [List.coe_toFinset, Set.mem_ofPred_eq] at hx' hy'
    obtain ⟨a, ha, rfl⟩ := hx x hx'
    obtain ⟨b, hb, rfl⟩ := hx y hy'
    rw [hfe a ha, hfe b hb] at hxy
    rw [he' a ha b hb hxy])
  rw [← F_perm π (s.map e), List.map_map]
  congr 1
  apply List.map_congr_left
  intro a ha
  have h : e a ∈ (s.map e).toFinset := by simpa using ⟨a, ha, rfl⟩
  rw [Function.comp_apply, hπ _ h, hfe a ha]

/-- If `x s p` is not good, the good continuations of `s` that begin with `p` are lost
after `x s`. -/
theorem F_drop {x s p : List β} (h : ¬ Good c (x ++ s ++ p)) {k : ℕ} (hk : p.length ≤ k) :
    F c (x ++ s) k + F c (s ++ p) (k - p.length) ≤ F c s k := by
  have h1 : F c (s ++ p) (k - p.length) =
      (((wordsOf β (k - p.length)).filter fun v => Good c (s ++ p ++ v)).image (p ++ ·)).card :=
    (card_image_of_injective _ (List.append_right_injective p)).symm
  rw [h1]
  unfold F
  rw [← card_union_of_disjoint]
  · apply card_le_card
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · rw [mem_filter] at hv ⊢
      exact ⟨hv.1, Good.right (x := x) (by simpa using hv.2)⟩
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      rw [mem_filter, mem_wordsOf] at hw ⊢
      exact ⟨by rw [List.length_append]; omega, by simpa using hw.2⟩
  · rw [disjoint_left]
    intro v hv hv'
    obtain ⟨v, -, rfl⟩ := mem_image.mp hv'
    have h2 := (mem_filter.mp hv).2
    rw [← List.append_assoc] at h2
    exact h h2.left

variable [Inhabited β]

/-- The number of good continuations of a single letter. -/
noncomputable def W (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] (k : ℕ) : ℕ :=
  F c [(default : β)] k

theorem F_single (y : β) (k : ℕ) : F c [y] k = W c β k := by
  have := F_perm (c := c) (Equiv.swap y default) [y] k
  simpa [W] using this.symm

theorem W_zero {μ : ℕ} (hc : MatchSeq c μ) : W c β 0 = 1 := by
  unfold W
  rw [F_zero, ite_eq_left (good_of_length hc (by simp))]

theorem F_le_W {s : List β} (h : s ≠ []) (k : ℕ) : F c s k ≤ W c β k := by
  obtain ⟨t, y, rfl⟩ : ∃ t y, s = t ++ [y] := ⟨_, _, (List.dropLast_append_getLast h).symm⟩
  exact (F_append t [y] k).trans_eq (F_single y k)

/-- Words in which the letters from `m` to `L - 1` are determined by earlier ones. -/
theorem count_forced (h : List β) (y : β) (S : Finset (List β)) {k P m L : ℕ}
    (hS : ∀ v ∈ S, v.length = k ∧ Good c (y :: v) ∧ Forced h v P m L)
    (hh : h ≠ []) (hP : 0 < P) (hmk : m ≤ k) : S.card ≤ W c β m * W c β (k - L) := by
  have h1 : (S.image (List.take m)).card ≤ W c β m := by
    rw [← F_single y m]
    apply card_le_card
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    rw [mem_filter, mem_wordsOf]
    refine ⟨by simp [(hS u hu).1, hmk], ?_⟩
    have := (hS u hu).2.1
    rw [← List.take_append_drop m u, ← List.cons_append] at this
    exact this.left
  rw [mul_comm]
  refine (card_le_mul_card_image (f := List.take m) S (W c β (k-L)) ?_).trans
    (Nat.mul_le_mul_left _ h1)
  intro x hx
  obtain ⟨v₀, hv₀, rfl⟩ := mem_image.mp hx
  have hall : ∀ v ∈ S.filter (fun x => x.take m = v₀.take m), v.take L = v₀.take L := by
    intro v hv
    rw [mem_filter] at hv
    exact forced_agree hh hP (hS v hv.1).2.2 (hS v₀ hv₀).2.2 hv.2
  refine le_trans ?_ (F_le_W (s := y :: v₀.take L) (by simp) (k-L))
  apply card_le_card_of_injOn (List.drop L)
  · intro v hv
    have h2 := hall v hv
    have hv' := (mem_filter.mp hv).1
    simp only [coe_filter, Set.mem_ofPred_eq, mem_wordsOf, List.length_drop, (hS v hv').1,
      true_and]
    rw [← h2, List.cons_append, List.take_append_drop]
    exact (hS v hv').2.1
  · intro v hv v' hv' heq
    rw [← List.take_append_drop L v, ← List.take_append_drop L v', hall v hv, hall v' hv']
    rw [show v.drop L = v'.drop L from heq]

end Fin

end PowerFree
