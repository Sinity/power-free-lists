module

public import PowerFree.TwoGrowth

@[expose] public section

/-!
# Two letters: the gaps

The word `S` between two letters `1` is a run of one to three letters `0`. `gap_return` compares
`S 1` with `1 S 1`, and `gap_same` with `S 0`. A fee which satisfies `FeeOk` is covered in both
cases.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (wordsOf mem_wordsOf)

variable {c c₀ : ℕ → ℕ} {K : ℕ}

/-- What is checked for a class of match sequences. -/
structure Checked (c₀ : ℕ → ℕ) (K Q : ℕ) : Prop where
  four : 4 ≤ K
  two : 2 ≤ Q
  far : ∀ p, 4 < p → 11 < p + c₀ p
  mono : ∀ N i, 1 ≤ N → c₀ N ≤ c₀ (N+i)
  long : c₀ 4 = 12 → c₀ 2 = 6 ∧ c₀ 3 = 9 ∧ 14 ≤ c₀ 5 ∧ 17 ≤ c₀ 6 ∧ 20 ≤ c₀ 7 ∧ 23 ≤ c₀ 8
  base : baseOk c₀ = true
  growth : growthOk c₀ Q = true
  words : ∀ L, 1 ≤ L → L ≤ 3 → gainsOk c₀ K L = true
  ret : ∀ L, 1 ≤ L → L ≤ 3 → returnOk c₀ K Q L = true
  small : ∀ L, 1 ≤ L → L ≤ 3 → (L = 3 ∧ c₀ 4 = 12) ∨ returnSmallOk c₀ L = true
  old : ∀ L, 1 ≤ L → L ≤ 2 → oldOk c₀ K Q L = true

/-- A class that is checked, and one of its match sequences. -/
structure Class (c c₀ : ℕ → ℕ) (K Q : ℕ) : Prop extends Known c c₀ K, Checked c₀ K Q

variable {Q : ℕ}

theorem Class.known (h : Class c c₀ K Q) : Known c c₀ 4 :=
  ⟨h.seq, h.one, h.le, fun p h1 h2 => h.eq p h1 (h2.trans h.four)⟩

theorem Class.slow (h : Class c c₀ K Q) (k : ℕ) : Slow c k :=
  slow_all h.known h.far h.base h.two h.growth k

theorem Class.W_eq_low (h : Class c c₀ K Q) {k : ℕ} (hk : k ≤ 9) :
    W c (Fin 2) k = low c₀ [0] k := by
  rw [← F_single (0 : Fin 2)]
  exact le_antisymm (le_low h.known h.far _ _ (by simp; omega))
    (low_le h.le (w := []) (good_short h.known (by simp)) 0 k)

theorem Class.W_mono (h : Class c c₀ K Q) {i j : ℕ} (hij : i ≤ j) :
    W c (Fin 2) i ≤ W c (Fin 2) j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := (h.slow (j+1)).step j (Nat.lt_succ_self j)
    omega

/-! ## The programs `fine`, `spoiled` and `worth` -/

theorem good_of_fine (hle : ∀ p, 1 ≤ p → c₀ p ≤ c p) {w : List (Fin 2)}
    (h : fine c₀ w = true) : Good c w := by
  unfold fine at h
  rw [List.all_eq_true] at h
  have h1 : ∀ n ≤ w.length, Good c (w.take n) := by
    intro n
    induction n with
    | zero =>
      rintro - s p ⟨h1, h2, -⟩
      simp at h2
      omega
    | succ n ih =>
      intro hn
      have h2 := h n (List.mem_range.mpr (by omega))
      rw [List.take_succ_eq_append_getElem (by omega)] at h2 ⊢
      exact good_of_ends hle (ih (by omega)) (by simpa using h2)
  simpa using h1 w.length le_rfl

theorem bad_of_spoiled (hK : Known c c₀ K) {w : List (Fin 2)} (h : spoiled c₀ K w = true) :
    ¬ Good c w := by
  unfold spoiled at h
  rw [List.any_eq_true] at h
  obtain ⟨i, -, h1⟩ := h
  intro hg
  rw [← List.take_append_drop (i+1) w] at hg
  exact hK.not_good h1 hg.left

theorem low_le_of_good (hle : ∀ p, 1 ≤ p → c₀ p ≤ c p) {h : List (Fin 2)} (hh : h ≠ [])
    (hg : Good c h) (k : ℕ) : low c₀ h k ≤ F c h k := by
  obtain ⟨t, l, rfl⟩ : ∃ t l, h = t ++ [l] := ⟨_, _, (List.dropLast_append_getLast hh).symm⟩
  exact low_le hle hg.left l k

theorem Class.worth_le (hK : Class c c₀ K Q) {h : List (Fin 2)} (hh : h ≠ []) {k : ℕ}
    (hk : 4 ≤ k) : worth c₀ K Q h * W c (Fin 2) k ≤ 10^9 * F c h k := by
  unfold worth
  split
  · rename_i hf
    have hs := hK.slow k
    have := lost_le hK.toKnown (hs.short (few_of_known hK.toKnown) hk) hs.step hK.two hh
      (good_of_fine hK.le hf)
    rw [Nat.sub_mul]
    omega
  · simp

/-! ## Gains -/

theorem sum_gains_le (h : List (Fin 2)) (j : ℕ) (G : List (List (Fin 2)))
    (hG : G.Pairwise fun p q => apart p q = true) :
    (G.map fun p => if p.length ≤ j then F c (h ++ p) (j - p.length) else 0).sum ≤
      ((wordsOf (Fin 2) j).filter fun v => Good c (h ++ v) ∧ ∃ p ∈ G, p <+: v).card := by
  induction G with
  | nil => simp
  | cons p G ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hG
    rw [List.map_cons, List.sum_cons]
    have h3 : (if p.length ≤ j then F c (h ++ p) (j - p.length) else 0) ≤
        ((wordsOf (Fin 2) j).filter fun v => Good c (h ++ v) ∧ p <+: v).card := by
      split
      · unfold F
        rw [← card_image_of_injective _ (List.append_right_injective p)]
        refine card_le_card fun v hv => ?_
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
        rw [mem_filter, mem_wordsOf] at hw ⊢
        exact ⟨by rw [List.length_append]; omega, by simpa using hw.2, List.prefix_append _ _⟩
      · exact Nat.zero_le _
    refine (Nat.add_le_add h3 (ih h2)).trans ?_
    rw [← card_union_of_disjoint]
    · refine card_le_card fun v hv => ?_
      rcases mem_union.mp hv with hv | hv
      · obtain ⟨a1, a2, a3⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨a1, a2, p, by simp, a3⟩
      · obtain ⟨a1, a2, q, a3, a4⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨a1, a2, q, by simp [a3], a4⟩
    · rw [disjoint_left]
      intro v hv hv'
      obtain ⟨-, -, a1⟩ := mem_filter.mp hv
      obtain ⟨-, -, q, a2, a3⟩ := mem_filter.mp hv'
      have h4 := h1 q a2
      unfold apart at h4
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        List.isPrefixOf_iff_prefix] at h4
      rcases List.prefix_or_prefix_of_prefix a1 a3 with h5 | h5
      · exact h4.1 h5
      · exact h4.2 h5

theorem add_gains_le (x h : List (Fin 2)) (j : ℕ) (G : List (List (Fin 2)))
    (hG : G.Pairwise fun p q => apart p q = true) (hb : ∀ p ∈ G, ¬ Good c (x ++ h ++ p)) :
    F c (x ++ h) j +
        (G.map fun p => if p.length ≤ j then F c (h ++ p) (j - p.length) else 0).sum ≤
      F c h j := by
  refine (Nat.add_le_add_left (sum_gains_le h j G hG) _).trans ?_
  unfold F
  rw [← card_union_of_disjoint]
  · refine card_le_card fun v hv => ?_
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨a1, a2⟩ := mem_filter.mp hv
      rw [List.append_assoc] at a2
      exact mem_filter.mpr ⟨a1, a2.right⟩
    · obtain ⟨a1, a2, -⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨a1, a2⟩
  · rw [disjoint_left]
    intro v hv hv'
    obtain ⟨-, a1⟩ := mem_filter.mp hv
    obtain ⟨-, -, p, a2, t, rfl⟩ := mem_filter.mp hv'
    rw [← List.append_assoc] at a1
    exact hb p a2 a1.left

/-! ## Fees -/

/-- The fee `f` at an edge after a run of `L` letters, if `j` letters are to come, is bounded by the
program. -/
structure FeeOk (c c₀ : ℕ → ℕ) (L j : ℕ) (f : ℝ) : Prop where
  none : j < c (L+1) → f ≤ 0
  rate : ∀ k, j = k + c (L+1) → (10:ℝ)^9 * f ≤ feeAt c₀ L * W c (Fin 2) k
  small : ¬ (L = 3 ∧ c₀ 4 = 12) → ∀ k < 6, j = k + c (L+1) → f ≤ feeSmall c₀ (L+1) k
  long : L = 3 ∧ c₀ 4 = 12 → ∀ k < 11, j = k + c (L+1) → f ≤ 0

theorem Class.feeSmall_le (h : Class c c₀ K Q) {N k : ℕ} (hN : 1 ≤ N) (hN4 : N ≤ 4) (hk : k < 6) :
    crossing c (Fin 2) N (k + c N) ≤ feeSmall c₀ N k := by
  have hcN : c N = c₀ N := h.eq N hN (hN4.trans h.four)
  unfold crossing feeSmall
  have hbd : ∀ x ∈ crossingPairs c N (k + c N), x.1 + x.2 < 3 := by
    intro x hx
    have h1 := (mem_filter.mp hx).2
    have h2 := h.seq.add_mul_le hN (1 + x.1 + x.2)
    rw [show N + (1 + x.1 + x.2) = N + 1 + x.1 + x.2 by omega] at h2
    omega
  have hmap : ∀ x ∈ crossingPairs c N (k + c N), x.1 + x.2 ∈ range 3 := fun x hx =>
    mem_range.mpr (hbd x hx)
  norm_cast
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_le_sum fun m hm => ?_
  have hm3 := mem_range.mp hm
  have hin : ∀ x ∈ (crossingPairs c N (k + c N)).filter (fun x => x.1 + x.2 = m),
      W c (Fin 2) x.2 * W c (Fin 2) (k + c N - (x.2 + c (N+1+x.1+x.2))) ≤
        (fun r => if r + c₀ (N+1+m) ≤ k + c₀ N then
          low c₀ [0] r * low c₀ [0] (k + c₀ N - (r + c₀ (N+1+m))) else 0) x.2 := by
    intro x hx
    obtain ⟨hx, hxm⟩ := mem_filter.mp hx
    have h1 := (mem_filter.mp hx).2
    rw [show N + 1 + x.1 + x.2 = N + 1 + m by omega] at h1 ⊢
    have h2 := h.le (N+1+m) (by omega)
    have h3 := h.seq.add_mul_le hN (1 + m)
    rw [show N + (1 + m) = N + 1 + m by omega] at h3
    have h4 := h.mono N (1+m) hN
    rw [show N + (1 + m) = N + 1 + m by omega] at h4
    simp only
    rw [ite_eq_left (by omega), ← h.W_eq_low (by omega), ← h.W_eq_low (by omega)]
    exact Nat.mul_le_mul_left _ (h.W_mono (by omega))
  refine (sum_le_sum hin).trans ?_
  rw [← sum_image (s := (crossingPairs c N (k + c N)).filter (fun x => x.1 + x.2 = m))
    (g := Prod.snd) (f := fun r => if r + c₀ (N+1+m) ≤ k + c₀ N then
      low c₀ [0] r * low c₀ [0] (k + c₀ N - (r + c₀ (N+1+m))) else 0)]
  · refine sum_le_sum_of_subset fun r hr => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    have := (mem_filter.mp hx).2
    exact mem_range.mpr (by omega)
  · intro x hx y hy hxy
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    exact Prod.ext (by omega) hxy

/-! ## The letter that returns -/

theorem Class.gap_return (h : Class c c₀ K Q) {L j : ℕ} (h1 : 1 ≤ L) (h3 : L ≤ 3) {f : ℝ}
    (hf : FeeOk c c₀ L j f) : (F c ([1] ++ run L) j : ℝ) + f ≤ F c (run L) j := by
  have h0 : (F c ([1] ++ run L) j : ℝ) ≤ F c (run L) j := by exact_mod_cast F_append [1] (run L) j
  have hcN : c (L+1) = c₀ (L+1) := h.eq _ (by omega) (by have := h.four; omega)
  rcases Nat.lt_or_ge j (c (L+1)) with hj | hj
  · have := hf.none hj
    linarith
  obtain ⟨k, rfl⟩ : ∃ k, j = k + c (L+1) := ⟨j - c (L+1), by omega⟩
  have hw := h.words L h1 h3
  unfold gainsOk at hw
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨hw1, hw2⟩ := hw
  have hw3 : ∀ p ∈ gains c₀ L, ¬ Good c ([1] ++ run L ++ p) ∧ c₀ (L+1) ≤ p.length ∧
      p.length ≤ c₀ (L+1) + if L = 3 ∧ c₀ 4 = 12 then 6 else 3 := fun p hp => by
    have := hw2 p hp
    rw [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨bad_of_spoiled h.toKnown this.1, this.2⟩
  have hg := add_gains_le [1] (run L) (k + c (L+1)) (gains c₀ L) hw1 fun p hp => (hw3 p hp).1
  set g := ((gains c₀ L).map fun p => if p.length ≤ k + c (L+1) then
    F c (run L ++ p) (k + c (L+1) - p.length) else 0).sum with hgdef
  suffices hfg : f ≤ g by
    have : (F c ([1] ++ run L) (k + c (L+1)) : ℝ) + g ≤ F c (run L) (k + c (L+1)) := by
      exact_mod_cast hg
    linarith
  have hne : ∀ p, run L ++ p ≠ [] := by simp [run]
  have hrate := hf.rate k rfl
  have hfin : feeAt c₀ L * W c (Fin 2) k ≤ 10^9 * g → f ≤ g := by
    intro h5
    have h6 : (feeAt c₀ L : ℝ) * W c (Fin 2) k ≤ 10^9 * g := by exact_mod_cast h5
    linarith
  by_cases hlarge : (if L = 3 ∧ c₀ 4 = 12 then 6 else 3) + 4 ≤ k
  · -- the general bounds
    apply hfin
    have h5 := h.ret L h1 h3
    unfold returnOk at h5
    rw [decide_eq_true_eq] at h5
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 48^6 by norm_num)
    calc 48^6 * (feeAt c₀ L * W c (Fin 2) k)
        = feeAt c₀ L * 48^6 * W c (Fin 2) k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h5
      _ ≤ 48^6 * (10^9 * g) := ?_
    rw [hgdef, ← List.sum_map_mul_right, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun p hp => ?_
    obtain ⟨-, h6, h7⟩ := hw3 p hp
    rw [← hcN] at h6 h7 ⊢
    obtain ⟨d, hd⟩ : ∃ d, p.length = c (L+1) + d := ⟨p.length - c (L+1), by omega⟩
    have hd6 : d ≤ 6 ∧ d + 4 ≤ k := by
      split at hlarge <;> split at h7 <;> omega
    rw [ite_eq_left (by omega), hd, Nat.add_sub_cancel_left,
      show k + c (L+1) - (c (L+1) + d) = k - d by omega]
    have h8 := h.worth_le (hne p) (show 4 ≤ k - d by omega)
    have h9 : ∀ i, i + 4 ≤ k → 25^i * W c (Fin 2) k ≤ 48^i * W c (Fin 2) (k-i) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        have a1 := ih (by omega)
        have a2 := (h.slow k).upper (k-(i+1)) (by omega) (by omega)
        rw [show k - (i+1) + 1 = k - i by omega] at a2
        calc 25^(i+1) * W c (Fin 2) k = 25 * (25^i * W c (Fin 2) k) := by ring
          _ ≤ 25 * (48^i * W c (Fin 2) (k-i)) := Nat.mul_le_mul_left _ a1
          _ = 48^i * (25 * W c (Fin 2) (k-i)) := by ring
          _ ≤ 48^i * (48 * W c (Fin 2) (k-(i+1))) := Nat.mul_le_mul_left _ a2
          _ = _ := by ring
    calc _ = worth c₀ K Q (run L ++ p) * 48^(6-d) * (25^d * W c (Fin 2) k) := by ring
      _ ≤ worth c₀ K Q (run L ++ p) * 48^(6-d) * (48^d * W c (Fin 2) (k-d)) :=
          Nat.mul_le_mul_left _ (h9 d hd6.2)
      _ = 48^(6-d) * 48^d * (worth c₀ K Q (run L ++ p) * W c (Fin 2) (k-d)) := by ring
      _ = 48^6 * (worth c₀ K Q (run L ++ p) * W c (Fin 2) (k-d)) := by
          rw [← pow_add, Nat.sub_add_cancel hd6.1]
      _ ≤ _ := Nat.mul_le_mul_left _ h8
  · by_cases hlong : L = 3 ∧ c₀ 4 = 12
    · rw [ite_eq_left hlong] at hlarge
      exact (hf.long hlong k (by omega) rfl).trans (Nat.cast_nonneg _)
    · rw [ite_eq_right hlong] at hlarge
      have h5 := (h.small L h1 h3).resolve_left hlong
      unfold returnSmallOk at h5
      rw [List.all_eq_true] at h5
      have h6 := of_decide_eq_true (h5 k (List.mem_range.mpr (by omega)))
      have h7 : gainSmall c₀ L k ≤ g := by
        refine List.sum_le_sum fun p hp => ?_
        rw [hcN]
        by_cases h8 : p.length ≤ k + c₀ (L+1)
        · rw [ite_eq_left h8]
          split
          · rename_i h9
            rw [Bool.and_eq_true] at h9
            exact low_le_of_good h.le (hne p) (good_of_fine h.le h9.1) _
          · exact Nat.zero_le _
        · rw [ite_eq_right h8, ite_eq_right (by simp [h8])]
      rcases h6 with ⟨h8, h9⟩ | h8
      · refine (hf.small hlong k h8 rfl).trans ?_
        exact_mod_cast h9.trans h7
      · apply hfin
        rw [h.W_eq_low (by omega)]
        exact h8.trans (Nat.mul_le_mul_left _ h7)

/-! ## The letter of the run -/

theorem crossing_le_split {e N : ℕ} (he : e ≤ N) (k : ℕ) :
    crossing c (Fin 2) e k ≤ ∑ x ∈ (crossingPairs c e k).filter (fun x => x.1 + e + 1 ≤ N),
      (W c (Fin 2) x.2 : ℝ) * W c (Fin 2) (k - (x.2 + c (e+1+x.1+x.2))) +
        crossing c (Fin 2) N k := by
  unfold crossing
  rw [← sum_filter_add_sum_filter_not (crossingPairs c e k) (fun x => x.1 + e + 1 ≤ N)]
  refine add_le_add le_rfl ?_
  have hg : ∀ x ∈ (crossingPairs c e k).filter (fun x => ¬ x.1 + e + 1 ≤ N),
      N + 1 + (x.1 - (N-e)) + x.2 = e + 1 + x.1 + x.2 := fun x hx => by
    have := (mem_filter.mp hx).2
    omega
  rw [sum_congr rfl fun x hx => by rw [← hg x hx],
    ← sum_image (s := (crossingPairs c e k).filter (fun x => ¬ x.1 + e + 1 ≤ N))
      (g := fun x => (x.1 - (N-e), x.2)) (f := fun x =>
        (W c (Fin 2) x.2 : ℝ) * W c (Fin 2) (k - (x.2 + c (N+1+x.1+x.2))))]
  · refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => by positivity
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have h1 := hg x hx
    obtain ⟨h2, h3⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨h4, h5⟩ := mem_product.mp h2
    rw [mem_range] at h4 h5
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by simp only; omega),
      mem_range.mpr h5⟩, by simp only [h1]; exact h3⟩
  · intro x hx y hy hxy
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (by omega) hxy.2

theorem Class.gap_same (h : Class c c₀ K Q) {L j : ℕ} (h1 : 1 ≤ L) (h2 : L ≤ 2) {f : ℝ}
    (hf : FeeOk c c₀ L j f) :
    (F c (List.replicate L (0 : Fin 2) ++ [0]) j : ℝ) + f ≤ F c (run L) j := by
  have hc := h.seq
  have hone := h.one
  have hcN : c (L+1) = c₀ (L+1) := h.eq _ (by omega) (by have := h.four; omega)
  have hstep := hc.add_mul_le le_rfl L
  rw [show 1 + L = L + 1 by omega, hone] at hstep
  -- the exchange of the two letters
  have hex : (F c (List.replicate L (0 : Fin 2) ++ [0]) j : ℝ) +
      (if c 1 ≤ j then (F c (run L ++ [1, 1]) (j - c 1 + 1) : ℝ) else 0) +
        crossing c (Fin 2) (L+1) j ≤ F c (run L) j + crossing c (Fin 2) 1 j := by
    have h3 : L = 1 ∨ L = 2 := by omega
    rcases h3 with rfl | rfl
    · exact exchange hc (B := []) (R := []) (p := [1, 1]) (y := (0 : Fin 2)) (o := 1)
        (good_short h.known (by simp)) (by simp) (by simp) (by simp [hone]) (fun i a1 a2 => by
          simp only [List.nil_append, List.length_cons, List.length_nil] at a1 a2
          interval_cases i <;> rfl) j
    · exact exchange hc (B := [0]) (R := []) (p := [1, 1]) (y := (0 : Fin 2)) (o := 1)
        (good_short h.known (by simp)) (by simp) (by simp) (by simp [hone]) (fun i a1 a2 => by
          simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at a1 a2
          interval_cases i <;> rfl) j
  rw [hone] at hex
  rcases Nat.lt_or_ge j 3 with hj | hj
  · rw [ite_eq_right (by omega), crossing_eq_zero hc le_rfl (by omega)] at hex
    have := crossing_nonneg (c := c) (β := Fin 2) (L+1) j
    have := hf.none (by omega)
    linarith
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
  rw [ite_eq_left hj, Nat.add_sub_cancel] at hex
  have hsplit := crossing_le_split (c := c) (show 1 ≤ L + 1 by omega) (k+3)
  have hs := (h.slow k).step
  have hsum := sum_pairs_le h.toKnown hs (m₀ := 0) (A := L-1) (sub := 3) le_rfl hone.ge
    ((crossingPairs c 1 (k+3)).filter (fun x => x.1 + 1 + 1 ≤ L + 1)) fun x hx => by
      obtain ⟨a1, a2⟩ := mem_filter.mp hx
      exact ⟨Nat.zero_le _, fun _ => by omega, (mem_filter.mp a1).2⟩
  -- the fee
  have hfee : (10:ℝ)^9 * f ≤
      ((feeAt c₀ L * 4^(c₀ (L+1) - 3) / 7^(c₀ (L+1) - 3) + 1 : ℕ) : ℝ) * W c (Fin 2) k := by
    rcases Nat.lt_or_ge (k+3) (c (L+1)) with hk | hk
    · have a1 := hf.none hk
      have : (0:ℝ) ≤ ((feeAt c₀ L * 4^(c₀ (L+1) - 3) / 7^(c₀ (L+1) - 3) + 1 : ℕ) : ℝ) *
        W c (Fin 2) k := by positivity
      linarith
    · have a1 := hf.rate (k + 3 - c (L+1)) (by omega)
      have a2 := hs.ratio (i := c (L+1) - 3) (by omega)
      rw [show k - (c (L+1) - 3) = k + 3 - c (L+1) by omega] at a2
      rw [← hcN]
      set e := c (L+1) - 3
      have a3 : feeAt c₀ L * 4^e < 7^e * (feeAt c₀ L * 4^e / 7^e + 1) :=
        Nat.lt_mul_div_succ _ (by positivity)
      have a4 : (feeAt c₀ L : ℝ) * 4^e ≤ 7^e * (feeAt c₀ L * 4^e / 7^e + 1 : ℕ) := by
        exact_mod_cast a3.le
      have a5 : (feeAt c₀ L : ℝ) * (4/7)^e ≤ (feeAt c₀ L * 4^e / 7^e + 1 : ℕ) := by
        rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith
      calc _ ≤ _ := a1
        _ ≤ (feeAt c₀ L : ℝ) * ((4/7)^e * W c (Fin 2) k) :=
            mul_le_mul_of_nonneg_left a2 (by positivity)
        _ = (feeAt c₀ L : ℝ) * (4/7)^e * W c (Fin 2) k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right a5 (by positivity)
  -- the gain
  have hgain : oldFee c₀ L * W c (Fin 2) k ≤ 10^9 * F c (run L ++ [1, 1]) (k+1) := by
    have a1 : F c (run L ++ [1, 1, 0]) k ≤ F c (run L ++ [1, 1]) (k+1) := by
      rw [F_two, List.append_assoc]
      exact Nat.le_add_right _ _
    refine le_trans ?_ (Nat.mul_le_mul_left _ a1)
    have a2 := h.old L h1 h2
    unfold oldOk at a2
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at a2
    have hne : run L ++ [1, 1, 0] ≠ [] := by simp
    rcases Nat.lt_or_ge k 4 with hk | hk
    · rw [h.W_eq_low (by omega)]
      refine (of_decide_eq_true (a2.2 k (List.mem_range.mpr hk))).trans
        (Nat.mul_le_mul_left _ (low_le_of_good h.le hne (good_of_fine h.le ?_) k))
      by_contra hn
      have a3 := a2.1
      unfold worth at a3
      rw [ite_eq_right hn] at a3
      unfold oldFee at a3
      exact absurd a3 (by rw [← Nat.add_assoc]; exact Nat.not_succ_le_zero _)
    · exact (Nat.mul_le_mul_right _ a2.1).trans (h.worth_le hne hk)
  have hgain' : ((rate c₀ 1 0 (L-1) 3 : ℕ) : ℝ) * W c (Fin 2) k +
      ((feeAt c₀ L * 4^(c₀ (L+1) - 3) / 7^(c₀ (L+1) - 3) + 1 : ℕ) : ℝ) * W c (Fin 2) k ≤
        10^9 * F c (run L ++ [1, 1]) (k+1) := by
    rw [← add_mul]
    exact_mod_cast hgain
  linarith

end PowerFree
