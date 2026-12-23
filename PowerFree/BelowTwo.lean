module

public import Mathlib.Data.List.GetD
public import PowerFree.Doubled
public import PowerFree.Main

@[expose] public section

/-!
# Counting good words by evaluation

`count` counts the good words that follow given lists, letter by letter. It is used for
exponents below 2, where some lists leave fewer good words than constant lists.

The lists are given by names of letters. The letters of a word are named `0, 1, 2, …` in the order
of their first appearance, and then come letters that have not been used.
-/

namespace PowerFree

variable {α : Type} {c : ℕ → ℕ}

/-! ## Good continuations, letter by letter -/

section
open Finset
open scoped Classical
open LargeLists (continuations)

variable {choices : List α → Finset α}

theorem countFrom_zero (u : List α) :
    countFrom c choices u 0 = if Good c u then 1 else 0 := by
  unfold countFrom continuations
  rw [filter_singleton, List.append_nil]
  split <;> rfl

theorem countFrom_succ (u : List α) (k : ℕ) :
    countFrom c choices u (k+1) = ∑ a ∈ choices u, countFrom c choices (u ++ [a]) k := by
  unfold countFrom
  rw [continuations, filter_biUnion, card_biUnion]
  · refine sum_congr rfl fun a _ => ?_
    rw [filter_image, card_image_of_injective _ List.cons_injective]
    simp
  · intro a _ b _ hne
    refine disjoint_left.mpr fun v ha hb => ?_
    obtain ⟨s, _, rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    obtain ⟨t, _, ht⟩ := mem_image.mp (mem_filter.mp hb).1
    exact hne (List.cons.inj ht).1.symm

theorem countFrom_bad {u : List α} (h : ¬ Good c u) (k : ℕ) : countFrom c choices u k = 0 := by
  unfold countFrom
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun v _ hv => h hv.left

end

theorem good_nil : Good c ([] : List α) := fun s p h => by
  have h1 := h.1
  have h2 := h.2.1
  rw [List.length_nil] at h2
  omega

/-! ## Evaluation

Here words are written backwards, so that the last letter comes first. -/

/-- A forbidden power of period `p` at the beginning of `r`. -/
def Begins (c : ℕ → ℕ) (r : List ℕ) (p : ℕ) : Prop :=
  0 < p ∧ p + c p ≤ r.length ∧ r.take (c p) = (r.drop p).take (c p)

instance (r : List ℕ) (p : ℕ) : Decidable (Begins c r p) :=
  inferInstanceAs (Decidable (0 < p ∧ p + c p ≤ r.length ∧ r.take (c p) = (r.drop p).take (c p)))

theorem begins_iff {r : List ℕ} {p : ℕ} : Begins c r p ↔ Power c r 0 p := by
  unfold Begins Power
  refine and_congr_right fun _ => ?_
  rw [Nat.zero_add]
  refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h => List.ext_getElem? fun i => ?_⟩
  · have := congrArg (·[i]?) h
    simpa [List.getElem?_take, hi] using this
  · by_cases hi : i < c p
    · simpa [List.getElem?_take, hi] using h i hi
    · simp [hi]

theorem good_cons_iff {r : List ℕ} {a : ℕ} (hr : Good c r) :
    Good c (a :: r) ↔ ∀ p < r.length + 2, ¬ Begins c (a :: r) p := by
  refine ⟨fun h p _ hp => h 0 p (begins_iff.mp hp), fun h s p hP => ?_⟩
  have h1 := hP.2.1
  rw [List.length_cons] at h1
  cases s with
  | zero => exact h p (by omega) (begins_iff.mpr hP)
  | succ s =>
    refine hr s p ⟨hP.1, by omega, fun i hi => ?_⟩
    have h2 := hP.2.2 i hi
    rwa [show s + 1 + i = s + i + 1 by omega, show s + 1 + p + i = s + p + i + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_cons_succ] at h2

/-- The number of good words that continue the good word `r` by `k` letters below 5 and follow the
lists. -/
def count (c : ℕ → ℕ) (lists : List ℕ → List ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | k+1, r => ([0, 1, 2, 3, 4].map fun a =>
      if a ∈ lists r ∧ ∀ p < r.length + 2, ¬ Begins c (a :: r) p then count c lists k (a :: r)
      else 0).sum

theorem count_eq {lists : List ℕ → List ℕ}
    (h : ∀ r, (∀ a ∈ r, a < 5) → ∀ a ∈ lists r, a < 5) (k : ℕ) (r : List ℕ) (hr : Good c r)
    (hr5 : ∀ a ∈ r, a < 5) :
    count c lists k r = countFrom c (fun u => (lists u.reverse).toFinset) r.reverse k := by
  induction k generalizing r with
  | zero => rw [count, countFrom_zero, ite_eq_left hr.reverse]
  | succ k ih =>
    have h1 : (lists r).toFinset = (Finset.range 5).filter (· ∈ lists r) := by
      ext a
      simpa using h r hr5 a
    have h2 : ∀ a < 5, (if a ∈ lists r ∧ ∀ p < r.length + 2, ¬ Begins c (a :: r) p then
        count c lists k (a :: r) else 0) = if a ∈ lists r then
          countFrom c (fun u => (lists u.reverse).toFinset) (r.reverse ++ [a]) k else 0 := by
      intro a ha
      by_cases hg : Good c (a :: r)
      · refine if_congr (and_iff_left ((good_cons_iff hr).mp hg)) ?_ rfl
        rw [ih _ hg (List.forall_mem_cons.mpr ⟨ha, hr5⟩), List.reverse_cons]
      · rw [ite_eq_right fun h => hg ((good_cons_iff hr).mpr h.2),
          countFrom_bad fun h => hg (by simpa using h.reverse), ite_self]
    rw [count, countFrom_succ, List.reverse_reverse, h1, Finset.sum_filter]
    simp [Finset.sum_range_succ, h2, Nat.add_assoc]

/-! ## Names of letters -/

/-- The letters of `r` in the order of their first appearance, then the other ones below 5. -/
def letters (r : List ℕ) : List ℕ := ([4, 3, 2, 1, 0] ++ r).dedup.reverse

/-- The list after `r`, if `names` tells which names to offer after a word written in names. -/
def offer (names : List ℕ → List ℕ) (r : List ℕ) : List ℕ :=
  (names (r.map (letters r).idxOf)).map fun i => (letters r).getD i 0

theorem mem_letters {r : List ℕ} {a : ℕ} : a ∈ letters r ↔ a < 5 ∨ a ∈ r := by
  simp only [letters, List.mem_reverse, List.mem_dedup, List.mem_append]
  refine or_congr_left ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem le_length_letters (r : List ℕ) : 5 ≤ (letters r).length :=
  le_trans (Finset.card_le_card (s := Finset.range 5) fun _ ha =>
    List.mem_toFinset.mpr (mem_letters.mpr (.inl (Finset.mem_range.mp ha))))
    (List.toFinset_card_le _)

theorem offer_lt {names : List ℕ → List ℕ} (h : ∀ v, ∀ i ∈ names v, i < 5) (r : List ℕ)
    (hr : ∀ a ∈ r, a < 5) : ∀ a ∈ offer names r, a < 5 := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  have h1 := (h _ i hi).trans_le (le_length_letters r)
  rw [List.getD_eq_getElem _ _ h1]
  exact (mem_letters.mp (List.getElem_mem h1)).elim id (hr _)

theorem offer_nodup {names : List ℕ → List ℕ} (h : ∀ v, (names v).Nodup ∧ ∀ i ∈ names v, i < 5)
    (r : List ℕ) : (offer names r).Nodup := by
  have h1 : (letters r).Nodup := List.nodup_reverse.mpr (List.nodup_dedup _)
  have h2 := le_length_letters r
  refine (h _).1.map_on fun i hi j hj hij => ?_
  have hi := (h _).2 i hi
  have hj := (h _).2 j hj
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hij
  exact h1.getElem_inj_iff.mp hij

/-- Three letters: only after a word `0 1` the letters `1, 2, 3` are offered, else `0, 1, 2`. -/
def namesThree (r : List ℕ) : List ℕ := if r = [1, 0] then [1, 2, 3] else [0, 1, 2]

/-- Four letters: six exceptions, after `01231`, `012314`, `0123140`, `0123142`, `01231401` and
`01231421`. -/
def namesFour (r : List ℕ) : List ℕ :=
  if r = [1, 3, 2, 1, 0] ∨ r = [2, 4, 1, 3, 2, 1, 0] then [1, 2, 3, 4]
  else if r = [4, 1, 3, 2, 1, 0] ∨ r = [1, 0, 4, 1, 3, 2, 1, 0] ∨
    r = [1, 2, 4, 1, 3, 2, 1, 0] then [0, 1, 2, 4]
  else if r = [0, 4, 1, 3, 2, 1, 0] then [0, 1, 3, 4]
  else [0, 1, 2, 3]

/-! ## The counts -/

theorem count_five_thirds : count (fun p => (2 * p + 2) / 3) (offer namesThree) 8 [] = 24 ∧
    count (fun p => (2 * p + 2) / 3) (fun _ => List.range 3) 8 [] = 30 := by
  decide +kernel

theorem count_eight_fifths : count (fun p => (3 * p + 4) / 5) (offer namesThree) 8 [] = 24 ∧
    count (fun p => (3 * p + 4) / 5) (fun _ => List.range 3) 8 [] = 30 := by
  decide +kernel

theorem count_eight_fifths_plus : count (fun p => 3 * p / 5 + 1) (offer namesThree) 8 [] = 24 ∧
    count (fun p => 3 * p / 5 + 1) (fun _ => List.range 3) 8 [] = 30 := by
  decide +kernel

theorem count_three_halves_plus : count (fun p => 1 * p / 2 + 1) (offer namesThree) 8 [] = 24 ∧
    count (fun p => 1 * p / 2 + 1) (fun _ => List.range 3) 8 [] = 30 := by
  decide +kernel

theorem count_three_halves : count (fun p => (1 * p + 1) / 2) (offer namesFour) 9 [] = 192 ∧
    count (fun p => (1 * p + 1) / 2) (fun _ => List.range 4) 9 [] = 216 := by
  decide +kernel

theorem count_seven_fifths_plus : count (fun p => 2 * p / 5 + 1) (offer namesFour) 9 [] = 192 ∧
    count (fun p => 2 * p / 5 + 1) (fun _ => List.range 4) 9 [] = 216 := by
  decide +kernel

end PowerFree
