module

public import PowerFree.Equality
public import PowerFree.TwoPayers

@[expose] public section

/-!
# Two letters: a letter once more or the other letter

For `c 1 = 3` and steps of at least 2, more good words begin with `0 1` than with `0 0`, and more
with `0 0 1` than with `0 0 0` (`Class.runLt`). `TwoSeq` collects what the equality for fixed lists
needs.
-/

namespace PowerFree

variable {α : Type} {c c₀ : ℕ → ℕ} {K Q : ℕ}

/-- After `0 0` the letter `1` leaves more good words than a third `0`. -/
theorem Class.F_run_lt (h : Class c c₀ K Q) {k : ℕ} (hk : 1 ≤ k) :
    F c [(0 : Fin 2), 0, 0] k < F c [(0 : Fin 2), 0, 1] k := by
  rcases Nat.lt_or_ge k 4 with h4 | h4
  · -- Words of length at most 6 are good if they do not contain `x x x x`.
    have hle : ∀ p, 1 ≤ p → least 0 1 p ≤ c p := fun p hp => by
      have h2 := h.seq.add_mul_le le_rfl (p-1)
      rw [show 1 + (p-1) = p by omega, h.one] at h2
      unfold least
      omega
    have h1 : Known c (least 0 1) 1 := ⟨h.seq, h.one, hle, fun p hp hp' => by
      obtain rfl : p = 1 := by omega
      exact h.one⟩
    have h2 := le_low h1 (N := 6) (fun p hp => by unfold least; omega) [0, 0, 0] k (by simp; omega)
    have h3 := low_le hle (w := [0, 0]) (good_short h1 (by simp)) 1 k
    have h5 : ∀ k < 4, 1 ≤ k → low (least 0 1) [0, 0, 0] k < low (least 0 1) [0, 0, 1] k := by
      decide +kernel
    exact h2.trans_lt ((h5 k h4 hk).trans_le h3)
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k-1, by omega⟩
    have hs := h.slow (n+3)
    have h1 := F_two (c := c) [0, 0, 0] n
    have h2 := F_two (c := c) [0, 0] (n+1)
    simp only [List.cons_append, List.nil_append] at h1 h2
    rw [F_bad (four_bad h.one 0)] at h1
    have h3 : F c [(0 : Fin 2), 0, 0, 1] n ≤ F c [(0 : Fin 2), 1] n := F_append [0, 0] [0, 1] n
    have h5 := hs.change n (by omega) (by omega)
    have h6 := hs.change (n+2) (by omega) (by omega)
    have h7 := W_eq (c := c) (n+2)
    have h8 := hs.step (n+1) (by omega)
    have h9 := hs.step (n+2) (by omega)
    have h10 := h.W_mono (Nat.zero_le (n+1))
    rw [W_zero h.seq] at h10
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

theorem Class.runLt (h : Class c c₀ K Q) : RunLt c (Fin 2) := by
  intro y o hyo i k hi hi' hk
  rw [h.one] at hi' hk
  have h1 : ∀ y o : Fin 2, o ≠ y → (Equiv.swap y 0) o = 1 := by decide
  have h2 := F_perm (c := c) (Equiv.swap y 0) (List.replicate i y ++ [y]) k
  have h3 := F_perm (c := c) (Equiv.swap y 0) (List.replicate i y ++ [o]) k
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil,
    Equiv.swap_apply_left, h1 y o hyo] at h2 h3
  rw [← h2, ← h3]
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
  · have h4 := (h.slow (k+1)).strict k (Nat.lt_succ_self k) (by omega)
    rw [W_eq] at h4
    change F c [(0 : Fin 2), 0] k < F c [(0 : Fin 2), 1] k
    omega
  · exact h.F_run_lt (by omega)

/-- What is proved for two letters and a match sequence `c`. -/
structure TwoSeq (c : ℕ → ℕ) (α : Type) : Prop where
  seq : MatchSeq c 2
  treeBound : TreeBound c (Fin 2) α
  runLt : RunLt c (Fin 2)
  three_le : 3 ≤ c 1

theorem TwoSeq.lt (h : TwoSeq c α) {p : ℕ} (hp : 1 ≤ p) : 2*p < c p := by
  have h1 := h.seq.add_mul_le le_rfl (p-1)
  rw [show 1 + (p-1) = p by omega] at h1
  have := h.three_le
  omega

theorem Class.twoSeq (h : Class c c₀ K Q) : TwoSeq c α :=
  ⟨h.seq, h.treeBound, h.runLt, h.one.ge⟩

/-- Exponents from 4 on. -/
theorem ExponentSeq.twoSeq {a : ℝ} (h : ExponentSeq a c) (ha : 3 ≤ a) : TwoSeq c α := by
  have h1 : 3 ≤ c 1 := by
    have : a ≤ c 1 := by simpa using h.le 1
    exact_mod_cast ha.trans this
  exact ⟨h.matchSeq (by norm_num) (by norm_num; linarith), h.treeBound_two ha,
    runLt_two (h.matchSeq (by norm_num) (by exact_mod_cast ha)) h1 (Fintype.card_fin 2), h1⟩

end PowerFree
