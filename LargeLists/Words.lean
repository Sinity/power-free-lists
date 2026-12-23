module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# Words over a finite alphabet

All words of a given length, renaming of letters, letters by position, and words that repeat earlier
letters.
-/

namespace LargeLists

open Finset
open scoped Classical

theorem geom_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (s : Finset ℕ) :
    ∑ i ∈ s, x^i ≤ 1/(1-x) := by
  have h2 : 0 < 1 - x := by linarith
  have h3 : ∀ n : ℕ, ∑ i ∈ range n, x^i ≤ 1/(1-x) := fun n => by
    rw [geom_sum_eq h1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 n]) h2.le
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  exact (sum_le_sum_of_subset_of_nonneg hn fun i _ _ => pow_nonneg h0 i).trans (h3 n)

variable {α β : Type}

theorem last_split {S : List β} {y : β} (hy : y ∈ S) : ∃ B R, S = B ++ y :: R ∧ y ∉ R := by
  obtain ⟨a, b, h, hn⟩ := List.eq_append_cons_of_mem (List.mem_reverse.mpr hy)
  refine ⟨b.reverse, a.reverse, ?_, by simpa using hn⟩
  have := congrArg List.reverse h
  simpa using this

theorem map_update {l : List α} {c : α} (hc : c ∉ l) (e : α → β) (b : β) :
    (l ++ [c]).map (Function.update e c b) = l.map e ++ [b] := by
  rw [List.map_append]
  congr 1
  · apply List.map_congr_left
    intro a ha
    exact Function.update_of_ne (by rintro rfl; exact hc ha) _ _
  · simp

/-! ## Letters by position -/

theorem get_ne {S : List α} {o : α} (h : o ∉ S) (i : ℕ) : S[i]? ≠ some o :=
  fun hi => h (List.mem_of_getElem? hi)

theorem mid_mid (S R : List α) (o : α) : (S ++ o :: R)[S.length]? = some o := by simp

theorem mid_right (S R : List α) (o : α) (i : ℕ) :
    (S ++ o :: R)[S.length + 1 + i]? = R[i]? := by
  rw [List.getElem?_append_right (by omega), show S.length + 1 + i - S.length = i + 1 by omega]
  simp

theorem mid_left {S R : List α} {i : ℕ} (hi : i < S.length) : (S ++ R)[i]? = S[i]? :=
  List.getElem?_append_left hi

/-- The letters of `v` at positions `m ≤ i < L` repeat those `P` places earlier in `h v`. -/
def Forced (h v : List β) (P m L : ℕ) : Prop :=
  ∀ i, m ≤ i → i < L → v[i]? = (h ++ v)[h.length + i - P]?

theorem forced_agree {h v v' : List β} {P m L : ℕ} (hh : h ≠ []) (hP : 0 < P)
    (hv : Forced h v P m L) (hv' : Forced h v' P m L) (he : v.take m = v'.take m) :
    v.take L = v'.take L := by
  have hl := List.length_pos_iff.mpr hh
  have key : ∀ i, i < L → v[i]? = v'[i]? := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      by_cases him : i < m
      · have := congrArg (fun l => l[i]?) he
        simpa [List.getElem?_take, him] using this
      · rw [hv i (by omega) hi, hv' i (by omega) hi]
        by_cases hc : h.length + i - P < h.length
        · rw [List.getElem?_append_left hc, List.getElem?_append_left hc]
        · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
          exact ih _ (by omega) (by omega)
  apply List.ext_getElem?
  intro i
  by_cases hi : i < L
  · simp [hi, key i hi]
  · simp [hi]

/-! ## Finite alphabets -/

variable [Fintype β]

/-- All words of length `k`. -/
noncomputable def wordsOf (β : Type) [Fintype β] (k : ℕ) : Finset (List β) :=
  (univ : Finset (Fin k → β)).image List.ofFn

@[simp] theorem mem_wordsOf {k : ℕ} {v : List β} : v ∈ wordsOf β k ↔ v.length = k := by
  unfold wordsOf
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp
  · rintro rfl; exact ⟨v.get, List.ofFn_get v⟩

/-- An injective partial map extends to a permutation. -/
theorem exists_perm (s : Finset β) (f : β → β) (hf : Set.InjOn f s) :
    ∃ π : β ≃ β, ∀ a ∈ s, π a = f a := by
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset β))
    (card_univ.symm) (s := s) (f := f) (subset_univ _) hf
  exact ⟨g.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x)), fun a ha => hg a ha⟩

theorem exists_naming (s : List α) (h : s.toFinset.card ≤ Fintype.card β) [Nonempty β] :
    ∃ e : α → β, ∀ a ∈ s, ∀ b ∈ s, e a = e b → a = b := by
  obtain ⟨f⟩ : Nonempty (↥s.toFinset ↪ β) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_coe])
  refine ⟨fun a => if h : a ∈ s.toFinset then f ⟨a, h⟩ else Classical.arbitrary β, ?_⟩
  intro a ha b hb hab
  have ha' := List.mem_toFinset.mpr ha
  have hb' := List.mem_toFinset.mpr hb
  simp only [ha', hb', dite_eq_left] at hab
  exact congrArg Subtype.val (f.injective hab)

end LargeLists
