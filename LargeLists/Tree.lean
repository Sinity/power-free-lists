module

public import Mathlib

@[expose] public section

/-!
# Trees of words

A function `choices` gives the letters that may follow each word. `continuations`
and `nodes` are the words that can be written.
-/

namespace LargeLists

open Finset
open scoped Classical

/-- All words of length `n` that can follow the prefix `u`, when the letters
allowed after a word `v` are those in `choices v`. -/
noncomputable def continuations {α : Type} (choices : List α → Finset α) (u : List α) :
    ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => (choices u).biUnion fun a =>
      (continuations choices (u ++ [a]) n).image (List.cons a)

variable {α : Type}

/-- `v` can be written after `u` when the allowed letters are given by `choices`. -/
def Path (choices : List α → Finset α) (u v : List α) : Prop :=
  ∀ v₁ a v₂, v = v₁ ++ a :: v₂ → a ∈ choices (u ++ v₁)

theorem Path.prefix {choices : List α → Finset α} {w p r : List α} (h : Path choices [] w)
    (he : w = p ++ r) : Path choices [] p := by
  intro v₁ a v₂ hp
  exact h v₁ a (v₂ ++ r) (by rw [he, hp]; simp)

theorem mem_continuations {choices : List α → Finset α} {u v : List α} {n : ℕ} :
    v ∈ continuations choices u n ↔ v.length = n ∧ Path choices u v := by
  induction n generalizing u v with
  | zero =>
    simp only [continuations, mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun v₁ a v₂ h => by simp at h⟩
    · rintro ⟨h, _⟩; exact List.length_eq_zero_iff.mp h
  | succ n ih =>
    simp only [continuations, mem_biUnion, mem_image]
    constructor
    · rintro ⟨a, ha, v', hv', rfl⟩
      obtain ⟨h1, h2⟩ := ih.mp hv'
      refine ⟨by simp [h1], ?_⟩
      intro v₁ b v₂ h
      cases v₁ with
      | nil =>
        have := (List.cons.inj h).1
        rw [List.append_nil, ← this]; exact ha
      | cons c v₁ =>
        have h3 := List.cons.inj h
        have := h2 v₁ b v₂ h3.2
        rw [← h3.1]; simpa using this
    · rintro ⟨h1, h2⟩
      cases v with
      | nil => simp at h1
      | cons a v' =>
        refine ⟨a, by simpa using h2 [] a v' rfl, v', ih.mpr ⟨by simpa using h1, ?_⟩, rfl⟩
        intro v₁ b v₂ h
        have := h2 (a :: v₁) b v₂ (by rw [h]; rfl)
        simpa using this

variable (choices : List α → Finset α)

/-- Vertices of depth `d`. -/
noncomputable def nodes (d : ℕ) : Finset (List α) := continuations choices [] d

variable {choices}

theorem mem_nodes {d : ℕ} {w : List α} : w ∈ nodes choices d ↔ w.length = d ∧ Path choices [] w :=
  mem_continuations

theorem path_snoc {u : List α} {c : α} :
    Path choices [] (u ++ [c]) ↔ Path choices [] u ∧ c ∈ choices u := by
  constructor
  · intro h
    exact ⟨h.prefix rfl, by simpa using h u c [] rfl⟩
  · rintro ⟨h1, h2⟩ v₁ a v₂ h
    rcases List.eq_nil_or_concat v₂ with rfl | ⟨v', b, rfl⟩
    · obtain ⟨rfl, h3⟩ := List.append_inj' h rfl
      obtain rfl := (List.cons.inj h3).1
      simpa using h2
    · apply h1 v₁ a v'
      rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
      exact List.append_inj_left' h rfl

/-- The tree in which only `h` can be written first. Below `h` it is the given one. -/
noncomputable def below (h : List α) (choices : List α → Finset α) (u : List α) : Finset α :=
  if u.length < h.length then (h[u.length]?).toFinset else choices u

theorem path_below {h : List α} {u : List α} (hu : u.length ≤ h.length) :
    Path (below h choices) [] u ↔ u <+: h := by
  induction u using List.reverseRecOn with
  | nil => simp [Path]
  | append_singleton u c ih =>
    rw [List.length_append, List.length_singleton] at hu
    rw [path_snoc, ih (by omega), below, ite_eq_left (by omega), Option.mem_toFinset,
      Option.mem_def]
    constructor
    · rintro ⟨⟨t, rfl⟩, h2⟩
      cases t with
      | nil => simp at h2
      | cons b t =>
        simp only [List.length_append, List.length_cons, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h2
        exact ⟨t, by simp [h2]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨c :: t, by simp⟩, by simp⟩

end LargeLists
