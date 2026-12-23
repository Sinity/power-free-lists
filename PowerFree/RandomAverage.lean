module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Averages over trees

A law on words in which no letter ever has conditional probability above `1 / q` is at least as good
as some tree in which every word is followed by `q` letters: `exists_choices`.
-/

namespace PowerFree.Random

open Finset

variable {α : Type*}

/-- Words of length `n` in which the letter after each prefix `u` is in `choices u`. -/
def paths (choices : List α → Finset α) (n : ℕ) : Set (List α) :=
  {w | w.length = n ∧ ∀ u a v, w = u ++ a :: v → a ∈ choices u}

/-- Words of length `k` after `u` in which the letter after each prefix `v` is in
`choices (u ++ v)`. -/
def pathsFrom (choices : List α → Finset α) (u : List α) (k : ℕ) : Set (List α) :=
  {w | w.length = k ∧ ∀ v a x, w = v ++ a :: x → a ∈ choices (u ++ v)}

lemma pathsFrom_zero (choices : List α → Finset α) (u : List α) :
    pathsFrom choices u 0 = {[]} := by
  ext w
  simp only [pathsFrom, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.length_eq_zero_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, by simp [h]⟩⟩

lemma cons_mem_pathsFrom {choices : List α → Finset α} {u : List α} {k : ℕ} {a : α} {w : List α} :
    a :: w ∈ pathsFrom choices u (k + 1) ↔
      a ∈ choices u ∧ w ∈ pathsFrom choices (u ++ [a]) k := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h2 [] a w rfl, by simpa using h1, fun v b x h => ?_⟩
    simpa using h2 (a :: v) b x (by simp [h])
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by simpa using h2, fun v b x h => ?_⟩
    cases v with
    | nil => simp only [List.nil_append, List.cons.injEq] at h; simpa [← h.1] using h1
    | cons c v =>
      simp only [List.cons_append, List.cons.injEq] at h
      simpa [← h.1] using h3 v b x h.2

lemma finite_pathsFrom (choices : List α → Finset α) (k : ℕ) :
    ∀ u, (pathsFrom choices u k).Finite := by
  induction k with
  | zero => intro u; simp [pathsFrom_zero]
  | succ k ih =>
    intro u
    refine ((choices u).finite_toSet.biUnion fun a _ =>
      (ih (u ++ [a])).image (List.cons a)).subset fun w hw => ?_
    cases w with
    | nil => simp [pathsFrom] at hw
    | cons a w =>
      have := cons_mem_pathsFrom.mp hw
      exact Set.mem_biUnion (mem_coe.mpr this.1) (Set.mem_image_of_mem _ this.2)

/-- The paths are counted by their first letter. -/
lemma ncard_succ (choices : List α → Finset α) (G : List α → Prop) (u : List α) (k : ℕ) :
    Set.ncard {w ∈ pathsFrom choices u (k + 1) | G (u ++ w)} =
      ∑ a ∈ choices u, Set.ncard {w ∈ pathsFrom choices (u ++ [a]) k | G (u ++ [a] ++ w)} := by
  classical
  have hf (a : α) : {w ∈ pathsFrom choices (u ++ [a]) k | G (u ++ [a] ++ w)}.Finite :=
    (finite_pathsFrom choices k _).subset fun _ h => h.1
  have h : {w ∈ pathsFrom choices u (k + 1) | G (u ++ w)} =
      ↑((choices u).biUnion fun a => (hf a).toFinset.image (List.cons a)) := by
    ext w
    cases w with
    | nil => simp [pathsFrom]
    | cons a w =>
      have h1 := cons_mem_pathsFrom (choices := choices) (u := u) (k := k) (a := a) (w := w)
      simp only [Set.mem_ofPred_eq, h1, coe_biUnion, coe_image, Set.Finite.coe_toFinset]
      simp
      tauto
  rw [h, Set.ncard_coe_finset, card_biUnion]
  · refine sum_congr rfl fun a _ => ?_
    rw [card_image_of_injective _ List.cons_injective, Set.ncard_eq_toFinset_card _ (hf a)]
  · intro a _ b _ hab
    refine disjoint_left.mpr fun w h1 h2 => hab ?_
    obtain ⟨v, -, rfl⟩ := mem_image.mp h1
    obtain ⟨w, -, h⟩ := mem_image.mp h2
    exact (List.cons.inj h).1.symm

/-- The `q` least values of `x`: no other weights `p a ≤ s / q` with sum `s` give less. -/
lemma exists_least [Fintype α] {q : ℕ} (hq : 0 < q) (hc : q ≤ Fintype.card α) (x : α → ℝ) :
    ∃ S : Finset α, #S = q ∧ ∀ (p : α → ℝ) (s : ℝ), (∀ a, 0 ≤ p a) → (∀ a, q * p a ≤ s) →
      ∑ a, p a = s → s * ∑ a ∈ S, x a ≤ q * ∑ a, p a * x a := by
  classical
  obtain ⟨S, hS, hmin⟩ := exists_min_image (powersetCard q univ) (fun S => ∑ a ∈ S, x a)
    (powersetCard_nonempty.mpr (by simpa using hc))
  have hcard := (mem_powersetCard.mp hS).2
  obtain ⟨c, hcS, hmax⟩ := exists_max_image S x (card_pos.mp (by omega))
  have hout : ∀ b ∉ S, x c ≤ x b := by
    intro b hb
    have hb' : b ∉ S.erase c := fun h => hb (mem_of_mem_erase h)
    have h := hmin (insert b (S.erase c)) (mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_insert_of_notMem hb', card_erase_of_mem hcS]; omega⟩)
    rw [sum_insert hb', ← add_sum_erase S x hcS] at h
    linarith
  refine ⟨S, hcard, fun p s h0 h1 hs => ?_⟩
  have key : ∑ a, (q * p a - if a ∈ S then s else 0) * (x a - x c) =
      q * ∑ a, p a * x a - s * ∑ a ∈ S, x a := by
    have e : ∀ a, (q * p a - if a ∈ S then s else 0) * (x a - x c) =
        q * (p a * x a) - x c * q * p a - (if a ∈ S then s * x a else 0) +
          if a ∈ S then s * x c else 0 := by
      intro a
      split_ifs <;> ring
    simp only [e]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hs,
      ← sum_filter, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum, sum_const, hcard,
      nsmul_eq_mul]
    ring
  have hnn : 0 ≤ ∑ a, (q * p a - if a ∈ S then s else 0) * (x a - x c) := by
    refine sum_nonneg fun a _ => ?_
    by_cases ha : a ∈ S
    · rw [ite_eq_left ha]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [h1 a]) (by linarith [hmax a ha])
    · rw [ite_eq_right ha, sub_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg q) (h0 a)) (by linarith [hout a ha])
  linarith

/-- **The averaging lemma.** Let `m u` be the probability that a random word of length `n` begins
with `u`, and `e u` the probability that it does and has the property `G`. If no letter has
conditional probability above `1 / q`, then in some tree of depth `n` in which every word is
followed by `q` letters, the part of the paths with the property `G` is at most the probability of
`G`. -/
theorem exists_choices [Fintype α] {q : ℕ} (hq : 0 < q) (hc : q ≤ Fintype.card α) (n : ℕ)
    (G : List α → Prop) (m e : List α → ℝ) (h0 : ∀ u, 0 ≤ m u)
    (hm : ∀ u, u.length < n → ∑ a, m (u ++ [a]) = m u)
    (hle : ∀ u, u.length < n → ∀ a, q * m (u ++ [a]) ≤ m u)
    (he : ∀ u, u.length < n → ∑ a, e (u ++ [a]) = e u) (hn : ∀ u, u.length = n → G u → m u ≤ e u)
    (he0 : ∀ u, 0 ≤ e u) :
    ∃ choices : List α → Finset α, (∀ u, #(choices u) = q) ∧
      m [] * Set.ncard {w ∈ paths choices n | G w} ≤ q ^ n * e [] := by
  classical
  choose low hlow hleast using fun x : α → ℝ => exists_least hq hc x
  -- the least number of paths with the property `G` after a word
  let L : ℕ → List α → ℝ := fun k => Nat.rec (fun u => if G u then 1 else 0)
    (fun _ F u => ∑ a ∈ low (fun a => F (u ++ [a])), F (u ++ [a])) k
  have hL (k : ℕ) (u : List α) :
      L (k + 1) u = ∑ a ∈ low (fun a => L k (u ++ [a])), L k (u ++ [a]) := rfl
  let choices : List α → Finset α := fun u => low fun a => L (n - u.length - 1) (u ++ [a])
  have h1 : ∀ k u, u.length + k = n →
      (Set.ncard {w ∈ pathsFrom choices u k | G (u ++ w)} : ℝ) = L k u := by
    intro k
    induction k with
    | zero =>
      intro u _
      by_cases h : G u
      · have : {w ∈ pathsFrom choices u 0 | G (u ++ w)} = {[]} := by
          rw [pathsFrom_zero]; ext w; simp +contextual [h]
        simp [this, L, h]
      · have : {w ∈ pathsFrom choices u 0 | G (u ++ w)} = ∅ := by
          rw [pathsFrom_zero]; ext w; simp +contextual [h]
        simp [this, L, h]
    | succ k ih =>
      intro u hu
      have hk : n - u.length - 1 = k := by omega
      rw [ncard_succ, Nat.cast_sum, hL]
      simp only [choices, hk]
      exact sum_congr rfl fun a _ => ih _ (by simp; omega)
  have h2 : ∀ k u, u.length + k = n → m u * L k u ≤ q ^ k * e u := by
    intro k
    induction k with
    | zero =>
      intro u hu
      by_cases h : G u
      · simpa [L, h] using hn u hu h
      · simpa [L, h] using he0 u
    | succ k ih =>
      intro u hu
      have hlt : u.length < n := by omega
      calc m u * L (k + 1) u ≤ q * ∑ a, m (u ++ [a]) * L k (u ++ [a]) :=
            hleast _ _ _ (fun a => h0 _) (hle u hlt) (hm u hlt)
        _ ≤ q * ∑ a, q ^ k * e (u ++ [a]) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ih _ ?_) (Nat.cast_nonneg q)
            simp; omega
        _ = q ^ (k + 1) * e u := by rw [← mul_sum, he u hlt]; ring
  refine ⟨choices, fun u => hlow _, ?_⟩
  have h3 : {w ∈ paths choices n | G w} = {w ∈ pathsFrom choices [] n | G ([] ++ w)} := by
    simp [paths, pathsFrom]
  rw [h3, h1 n [] (by simp)]
  exact h2 n [] (by simp)

end PowerFree.Random
