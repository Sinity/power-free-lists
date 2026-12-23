module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Range

@[expose] public section

/-!
# Infinite words

If finitely many letters can follow each word and there are words of every length, then there is an
infinite word: `exists_infinite`. It is found letter by letter; each time some letter can still be
followed by arbitrarily long words.
-/

namespace PowerFree

variable {α : Type*} {Q : List α → Prop} {S : List α → Finset α}

/-- Arbitrarily long words with the property `Q` begin with `u`. -/
def Extends (Q : List α → Prop) (u : List α) : Prop :=
  ∀ k, ∃ v : List α, v.length = k ∧ Q (u ++ v)

theorem Extends.snoc (hQ : ∀ u v, Q (u ++ v) → Q u) (hS : ∀ u a, Q (u ++ [a]) → a ∈ S u)
    {u : List α} (hu : Extends Q u) : ∃ a, Extends Q (u ++ [a]) := by
  by_contra! h
  simp only [Extends, not_forall, not_exists, not_and] at h
  choose k hk using h
  obtain ⟨v, hv, hv'⟩ := hu ((S u).sup k + 1)
  obtain ⟨a, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hv
  have h1 : Q (u ++ [a] ++ v) := by simpa using hv'
  have h2 : k a ≤ v.length := by
    have := Finset.le_sup (f := k) (hS u a (hQ _ v h1))
    rw [List.length_cons] at hv
    omega
  refine hk a (v.take (k a)) (by simpa using h2) (hQ _ (v.drop (k a)) ?_)
  rwa [List.append_assoc _ (v.take _), List.take_append_drop]

/-- **Compactness.** -/
theorem exists_infinite (hQ : ∀ u v, Q (u ++ v) → Q u) (hS : ∀ u a, Q (u ++ [a]) → a ∈ S u)
    (h : ∀ n, ∃ w : List α, w.length = n ∧ Q w) :
    ∃ f : ℕ → α, ∀ n, Q ((List.range n).map f) := by
  choose next hnext using fun u : {u // Extends Q u} => u.2.snoc hQ hS
  let g : ℕ → {u // Extends Q u} :=
    Nat.rec ⟨[], by simpa [Extends] using h⟩ fun _ u => ⟨u.1 ++ [next u], hnext u⟩
  have hg (n : ℕ) : (List.range n).map (fun i => next (g i)) = (g n).1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, ih]
      rfl
  refine ⟨fun i => next (g i), fun n => ?_⟩
  obtain ⟨v, hv, h1⟩ := (g n).2 0
  rw [List.length_eq_zero_iff] at hv
  rwa [hg, ← List.append_nil (g n).1, ← hv]

end PowerFree
