module

public import Mathlib.Data.List.GetD
public import Mathlib.Logic.Equiv.Basic
public import PowerFree.Doubled
public import PowerFree.Main

@[expose] public section

/-!
# Counting good words by evaluation

For exponents below 2 some lists leave fewer good words than constant lists. `fewest` counts the
good words that follow such lists. It goes through the words up to the names of the letters: a word
has the letters `0, …, b-1`, and all other letters have the same number of good continuations
(`countFrom_map`), so only the letter `b` is tried. After each word all but one of `M` letters are
offered, and the letter with the most good continuations is left out. Without this omission the
same program counts the words for the constant list of `M` letters. `exists_choices` says that
there are lists with this count.
-/

namespace PowerFree

variable {α : Type} {c : ℕ → ℕ}

/-! ## Good continuations, letter by letter -/

section
open Finset
open scoped Classical
open LargeLists (Path continuations mem_continuations)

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

variable {choices' : List α → Finset α} in
theorem countFrom_congr {h : List α} (hh : ∀ v, choices (h ++ v) = choices' (h ++ v)) (k : ℕ) :
    countFrom c choices h k = countFrom c choices' h k := by
  unfold countFrom
  congr 1
  ext v
  simp only [mem_filter, mem_continuations, Path, hh]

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

/-- `f n`, where `n` is evaluated first. -/
def force (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec (f 0) (fun n _ => f (n+1)) n

theorem force_eq (n : ℕ) (f : ℕ → ℕ) : force n f = f n := by cases n <;> rfl

/-- `s` plus the sum of `l`. If `skip` holds, the largest number in `m :: l` is subtracted. -/
def total (skip : Bool) (s m : ℕ) : List ℕ → ℕ
  | [] => if skip then s - m else s
  | a :: l => force a fun a => force (s+a) fun s => force (max m a) fun m => total skip s m l

theorem total_eq (skip : Bool) (l : List ℕ) (s m : ℕ) :
    total skip s m l = s + l.sum - if skip then max m (l.foldr max 0) else 0 := by
  induction l generalizing s m with
  | nil => cases skip <;> simp [total]
  | cons a l ih =>
    rw [total, force_eq, force_eq, force_eq, ih, List.sum_cons, List.foldr_cons, Nat.add_assoc,
      Nat.max_assoc]

/-- The least number of good words that continue the word `r` with the letters `0, …, b-1` by `k`
letters, if all of `M` letters, or all but one, are offered each time. -/
def fewest (c : ℕ → ℕ) (M : ℕ) (skip : Bool) : ℕ → List ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, r, b =>
    let next := fun x => if ∀ p < r.length + 2, ¬ Begins c (x :: r) p then
      fewest c M skip k (x :: r) (max b (x+1)) else 0
    if b < M then force (next b) fun f =>
      total skip 0 0 ((List.range b).map next ++ List.replicate (M-b) f)
    else total skip 0 0 ((List.range b).map next)

/-! ## Lists with this count -/

open Finset

theorem countFrom_map {choices : List ℕ → Finset ℕ} (π : ℕ ≃ ℕ) (u : List ℕ) (k : ℕ) :
    countFrom c (fun v => (choices (v.map π.symm)).map π.toEmbedding) (u.map π) k =
      countFrom c choices u k := by
  induction k generalizing u with
  | zero =>
    classical
    rw [countFrom_zero, countFrom_zero]
    exact if_congr (good_map fun _ _ _ _ h => π.injective h) rfl rfl
  | succ k ih =>
    rw [countFrom_succ, countFrom_succ, List.map_map, Equiv.symm_comp_self, List.map_id, sum_map]
    refine sum_congr rfl fun a _ => ?_
    rw [← ih, List.map_append]
    rfl

/-- Lists of `q` letters below `M`. -/
def Lists (q M : ℕ) (choices : List ℕ → Finset ℕ) : Prop :=
  ∀ v, (choices v).card = q ∧ choices v ⊆ range M

theorem exists_choices {M : ℕ} (hM : 1 ≤ M) (skip : Bool) (k : ℕ) (r : List ℕ) (b : ℕ)
    (hb : b ≤ M) (hr : ∀ x ∈ r, x < b) (hg : Good c r) :
    ∃ choices, Lists (if skip then M - 1 else M) M choices ∧
      countFrom c choices r.reverse k = fewest c M skip k r b := by
  obtain ⟨q, hq⟩ : ∃ q, q = if skip then M - 1 else M := ⟨_, rfl⟩
  rw [← hq]
  have hqM : q ≤ M := by rw [hq]; split <;> omega
  have h0 : Lists q M fun _ => range q := fun _ =>
    ⟨card_range q, range_subset_range.mpr hqM⟩
  induction k generalizing r b with
  | zero =>
    classical
    exact ⟨_, h0, by rw [countFrom_zero, ite_eq_left hg.reverse, fewest]⟩
  | succ k ih =>
    let next := fun x => if ∀ p < r.length + 2, ¬ Begins c (x :: r) p then
      fewest c M skip k (x :: r) (max b (x+1)) else 0
    let num := fun x => if x < b then next x else next b
    have h1 : ∀ x ≤ b, x < M → ∃ choices, Lists q M choices ∧
        countFrom c choices (r.reverse ++ [x]) k = next x := by
      intro x hx hxM
      by_cases hgx : Good c (x :: r)
      · obtain ⟨ch, h2, h3⟩ := ih (x :: r) (max b (x+1)) (by omega)
          (List.forall_mem_cons.mpr ⟨by omega, fun y hy => (hr y hy).trans_le (le_max_left _ _)⟩)
          hgx
        refine ⟨ch, h2, ?_⟩
        rw [← List.reverse_cons, h3]
        exact (ite_eq_left ((good_cons_iff hg).mp hgx)).symm
      · refine ⟨_, h0, ?_⟩
        rw [countFrom_bad fun h => hgx (by simpa using h.reverse)]
        exact (ite_eq_right fun h => hgx ((good_cons_iff hg).mpr h)).symm
    have h2 : ∀ x, ∃ choices, Lists q M choices ∧
        (x < M → countFrom c choices (r.reverse ++ [x]) k = num x) := by
      intro x
      by_cases hxM : x < M
      swap
      · exact ⟨_, h0, fun h => absurd h hxM⟩
      rcases Nat.lt_or_ge x b with hx | hx
      · obtain ⟨ch, h3, h4⟩ := h1 x hx.le hxM
        exact ⟨ch, h3, fun _ => by simp only [num, hx, ite_true, h4]⟩
      · obtain ⟨ch, h3, h4⟩ := h1 b le_rfl (by omega)
        let π := Equiv.swap b x
        have h5 : (r.reverse ++ [b]).map π = r.reverse ++ [x] := by
          rw [List.map_append, List.map_singleton, Equiv.swap_apply_left]
          congr 1
          refine (List.map_congr_left fun y hy => ?_).trans (List.map_id _)
          have := hr y (List.mem_reverse.mp hy)
          exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        refine ⟨fun v => (ch (v.map π.symm)).map π.toEmbedding, fun v => ⟨?_, fun y hy => ?_⟩,
          fun _ => ?_⟩
        · rw [card_map]
          exact (h3 _).1
        · obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
          have hz := mem_range.mp ((h3 _).2 hz)
          rw [mem_range, Equiv.coe_toEmbedding]
          simp only [π, Equiv.swap_apply_def]
          split_ifs <;> omega
        · rw [← h5, countFrom_map, h4]
          simp only [num, Nat.not_lt.mpr hx, ite_false]
    choose ch h3 h4 using h2
    -- the list at `r` and the lists after it
    have glue : ∀ A : Finset ℕ, A.card = q → A ⊆ range M → ∃ choices, Lists q M choices ∧
        countFrom c choices r.reverse (k+1) = ∑ x ∈ A, num x := by
      intro A hA hAM
      refine ⟨fun v => if v = r.reverse then A else ch (v.getD r.length 0) v, fun v => ?_, ?_⟩
      · simp only
        split
        exacts [⟨hA, hAM⟩, h3 _ v]
      · rw [countFrom_succ, ite_eq_left rfl]
        refine sum_congr rfl fun x hx => ?_
        rw [← h4 x (mem_range.mp (hAM hx))]
        refine countFrom_congr (fun v => ?_) k
        have h5 : r.reverse ++ [x] ++ v ≠ r.reverse := fun h => by
          have := congrArg List.length h
          simp at this
        have h6 : (r.reverse ++ [x] ++ v).getD r.length 0 = x := by
          simp [List.getD_eq_getElem?_getD]
        rw [ite_eq_right h5, h6]
    -- the program
    have h5 : fewest c M skip (k+1) r b = total skip 0 0 ((List.range M).map num) := by
      have h6 : (List.range M).map num =
          (List.range b).map next ++ List.replicate (M-b) (next b) := by
        conv_lhs => rw [show M = b + (M-b) by omega, List.range_add, List.map_append, List.map_map]
        congr 1
        · refine List.map_congr_left fun x hx => ?_
          simp only [num, List.mem_range.mp hx, ite_true]
        · refine List.eq_replicate_iff.mpr ⟨by simp, fun y hy => ?_⟩
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
          simp [num]
      rw [h6, fewest]
      split
      · rw [force_eq]
      · rw [show M - b = 0 by omega, List.replicate_zero, List.append_nil]
    have h6 : ((List.range M).map num).sum = ∑ x ∈ range M, num x := rfl
    rw [h5, total_eq, h6, Nat.zero_add]
    cases skip with
    | false =>
      obtain rfl : q = M := by simpa using hq
      simpa using glue (range q) (card_range q) subset_rfl
    | true =>
      have hq : q = M - 1 := by simpa using hq
      obtain ⟨x, hx, hmax⟩ := exists_max_image (range M) num ⟨0, mem_range.mpr hM⟩
      have h7 : ((List.range M).map num).foldr max 0 = num x := by
        have h8 : ∀ l : List ℕ, (∀ y ∈ l, y ≤ num x) → l.foldr max 0 ≤ num x := fun l => by
          induction l with
          | nil => simp
          | cons a l ih => simp only [List.forall_mem_cons, List.foldr_cons, max_le_iff]; tauto
        have h9 : ∀ l : List ℕ, num x ∈ l → num x ≤ l.foldr max 0 := fun l => by
          induction l with
          | nil => simp
          | cons a l ih =>
            simp only [List.mem_cons, List.foldr_cons, le_max_iff]
            exact fun h => h.imp (fun h => h.le) ih
        refine le_antisymm (h8 _ fun y hy => ?_)
          (h9 _ (List.mem_map_of_mem (List.mem_range.mpr (mem_range.mp hx))))
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact hmax z (mem_range.mpr (List.mem_range.mp hz))
      obtain ⟨choices, h8, h9⟩ := glue ((range M).erase x)
        (by rw [card_erase_of_mem hx, card_range, hq]) (erase_subset _ _)
      refine ⟨choices, h8, ?_⟩
      have := add_sum_erase (range M) num hx
      rw [h9, h7, Nat.zero_max, ite_eq_left rfl]
      omega

/-! ## The counts -/

theorem count_five_thirds : fewest (fun p => (2 * p + 2) / 3) 4 true 8 [] 0 = 24 ∧
    fewest (fun p => (2 * p + 2) / 3) 3 false 8 [] 0 = 30 := by
  decide +kernel

theorem count_eight_fifths : fewest (fun p => (3 * p + 4) / 5) 4 true 8 [] 0 = 24 ∧
    fewest (fun p => (3 * p + 4) / 5) 3 false 8 [] 0 = 30 := by
  decide +kernel

theorem count_eight_fifths_plus : fewest (fun p => 3 * p / 5 + 1) 4 true 8 [] 0 = 24 ∧
    fewest (fun p => 3 * p / 5 + 1) 3 false 8 [] 0 = 30 := by
  decide +kernel

theorem count_three_halves_plus : fewest (fun p => 1 * p / 2 + 1) 4 true 8 [] 0 = 24 ∧
    fewest (fun p => 1 * p / 2 + 1) 3 false 8 [] 0 = 30 := by
  decide +kernel

theorem count_three_halves : fewest (fun p => (1 * p + 1) / 2) 5 true 9 [] 0 = 192 ∧
    fewest (fun p => (1 * p + 1) / 2) 4 false 9 [] 0 = 216 := by
  decide +kernel

theorem count_seven_fifths_plus : fewest (fun p => 2 * p / 5 + 1) 5 true 9 [] 0 = 192 ∧
    fewest (fun p => 2 * p / 5 + 1) 4 false 9 [] 0 = 216 := by
  decide +kernel

theorem count_three_halves_five : fewest (fun p => (1 * p + 1) / 2) 6 true 9 [] 0 = 17880 ∧
    fewest (fun p => (1 * p + 1) / 2) 5 false 9 [] 0 = 18000 := by
  decide +kernel

theorem count_seven_fifths_plus_five : fewest (fun p => 2 * p / 5 + 1) 6 true 9 [] 0 = 17880 ∧
    fewest (fun p => 2 * p / 5 + 1) 5 false 9 [] 0 = 18000 := by
  decide +kernel

theorem count_four_thirds_plus_five : fewest (fun p => 1 * p / 3 + 1) 6 true 9 [] 0 = 16440 ∧
    fewest (fun p => 1 * p / 3 + 1) 5 false 9 [] 0 = 16560 := by
  decide +kernel

theorem count_five_fourths_plus_five : fewest (fun p => 1 * p / 4 + 1) 6 true 10 [] 0 = 960 ∧
    fewest (fun p => 1 * p / 4 + 1) 5 false 10 [] 0 = 1080 := by
  decide +kernel

theorem count_four_thirds_five : fewest (fun p => (1 * p + 2) / 3) 6 true 11 [] 0 = 1200 ∧
    fewest (fun p => (1 * p + 2) / 3) 5 false 11 [] 0 = 1440 := by
  decide +kernel

end PowerFree
