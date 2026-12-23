module

public import PowerFree.Basic

@[expose] public section

/-!
# Growth of the reference counts, and a lower bound after a given history

`W_lower` and `W_lower_run` bound the counts `W c β (k+1)` from below. `crossing` bounds the words
in which a power reaches far beyond the history. `Rates` collects what the later files use: the
growth of `W` and the size of `crossing`. From it follows a lower bound for `F c h k` in terms of
the matches at the end of `h` (`F_lower`, `lower_snoc`).
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (wordsOf mem_wordsOf Forced forced_agree geom_le)

/-! ## Geometric sums -/

theorem sum_pow_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (s : Finset ℕ) (f : ℕ → ℕ) (e : ℕ)
    (hf : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b) (he : ∀ a ∈ s, e ≤ f a) :
    ∑ a ∈ s, x^(f a) ≤ x^e/(1-x) := by
  have h2 : ∀ a ∈ s, x^(f a) = x^e * x^(f a - e) := by
    intro a ha
    rw [← pow_add]
    congr 1
    have := he a ha
    omega
  rw [sum_congr rfl h2, ← mul_sum, div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0 _)
  rw [← sum_image (s := s) (g := fun a => f a - e) (f := fun i => x^i)]
  · exact geom_le h0 h1 _
  · intro a ha b hb h
    have h3 := he a ha
    have h4 := he b hb
    simp only at h
    exact hf a ha b hb (by omega)

theorem sum_pow_mul_pow_le {x y : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (hy : 0 ≤ y) (hy1 : y < 1)
    (s : Finset (ℕ × ℕ)) : ∑ a ∈ s, x^a.1 * y^a.2 ≤ 1/((1-x)*(1-y)) := by
  calc _ ≤ ∑ a ∈ s.image Prod.fst ×ˢ s.image Prod.snd, x^a.1 * y^a.2 :=
        sum_le_sum_of_subset_of_nonneg subset_product fun _ _ _ => by positivity
    _ = (∑ a ∈ s.image Prod.fst, x^a) * ∑ b ∈ s.image Prod.snd, y^b := by
        rw [sum_product, sum_mul_sum]
    _ ≤ 1/(1-x) * (1/(1-y)) :=
        mul_le_mul (geom_le hx hx1 _) (geom_le hy hy1 _) (sum_nonneg fun _ _ => by positivity)
          (one_div_nonneg.mpr (by linarith))
    _ = _ := by rw [one_div_mul_one_div]

/-! ## Growth -/

variable {β : Type} [Fintype β] [Inhabited β] {c : ℕ → ℕ} {μ : ℕ} {lam : ℝ}

/-- Continuations of `y` by `k + 1` letters that are good without the last letter and in which the
last `c p` letters repeat those `p` places earlier. -/
noncomputable def badWords (c : ℕ → ℕ) (y : β) (k p : ℕ) : Finset (List β) :=
  ((wordsOf β (k+1)).filter fun u => Good c (y :: u.take k)).filter fun u =>
    Forced [y] u p (k+1-c p) (k+1)

/-- Extend the good words of length `k` by all letters. Only those periods occur whose powers fit
into a word of length `k + 2`. -/
theorem W_lower_of (hc : MatchSeq c μ) (k : ℕ) (y : β) (g : ℕ → ℕ)
    (hg : ∀ p, 1 ≤ p → p + c p ≤ k+2 → (badWords c y k p).card ≤ g p) :
    Fintype.card β * W c β k ≤
      W c β (k+1) + ∑ p ∈ (Icc 1 (k+1)).filter (fun p => p + c p ≤ k+2), g p := by
  let E := (wordsOf β (k+1)).filter fun u => Good c (y :: u.take k)
  have hE : Fintype.card β * W c β k ≤ E.card := by
    rw [← F_single y k]
    unfold F
    rw [← card_univ, ← card_product]
    apply card_le_card_of_injOn (fun x => x.2 ++ [x.1])
    · rintro ⟨a, v⟩ hv
      simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, mem_coe, mem_filter,
        mem_wordsOf] at hv
      simp only [E, mem_coe, mem_filter, mem_wordsOf, List.length_append, hv.1,
        List.length_singleton, true_and]
      rw [List.take_append_of_le_length hv.1.ge, List.take_of_length_le hv.1.le]
      exact hv.2
    · rintro ⟨a, v⟩ _ ⟨a', v'⟩ _ h
      have := List.append_inj' h rfl
      simp at this
      simp [this]
  have hsub : E ⊆ ((wordsOf β (k+1)).filter fun u => Good c ([y] ++ u)) ∪
      ((Icc 1 (k+1)).filter (fun p => p + c p ≤ k+2)).biUnion (badWords c y k) := by
    intro u hu
    have hu' := mem_filter.mp hu
    have hlen := mem_wordsOf.mp hu'.1
    rw [mem_union]
    by_cases hg : Good c ([y] ++ u)
    · left; exact mem_filter.mpr ⟨hu'.1, hg⟩
    right
    obtain ⟨s, p, hP⟩ := not_good hg
    have hl := hP.2.1
    have hcp := hc.lt hP.1
    simp only [List.length_append, List.length_singleton, hlen] at hl
    have hend : s + p + c p = k + 2 := by
      by_contra hne
      refine hu'.2 s p (hP.congr fun i hi => ?_)
      have e : y :: u.take k = ([y] ++ u).take (k+1) := by simp
      rw [e, List.getElem?_take_of_lt (by omega)]
    have hp := hP.1
    rw [mem_biUnion]
    refine ⟨p, mem_filter.mpr ⟨mem_Icc.mpr (by omega), by omega⟩, mem_filter.mpr ⟨hu, ?_⟩⟩
    intro i h1 h2
    have h3 := hP.2.2 (i - (k+1-c p)) (by omega)
    have e1 : s + p + (i - (k+1-c p)) = i + 1 := by omega
    have e2 : [y].length + i - p = s + (i - (k+1-c p)) := by simp; omega
    rw [e2, h3, e1]
    simp
  calc _ ≤ E.card := hE
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by
      rw [← F_single y (k+1)]
      refine Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun p hp => ?_)) _
      obtain ⟨h1, h2⟩ := mem_filter.mp hp
      exact hg p (mem_Icc.mp h1).1 h2

omit [Inhabited β] in
theorem take_injOn_badWords (hc : MatchSeq c μ) (k : ℕ) (y : β) {p : ℕ} (hp : 1 ≤ p) :
    Set.InjOn (List.take (k+1-c p)) (badWords c y k p : Set (List β)) := by
  intro u hu v hv he
  have := hc.lt hp
  have hu1 := mem_filter.mp hu
  have hv1 := mem_filter.mp hv
  have := forced_agree (by simp) (by omega) hu1.2 hv1.2 he
  have l1 := mem_wordsOf.mp (mem_filter.mp hu1.1).1
  have l2 := mem_wordsOf.mp (mem_filter.mp hv1.1).1
  rwa [List.take_of_length_le l1.le, List.take_of_length_le l2.le] at this

omit [Inhabited β] in
theorem good_take_of_mem {k p m : ℕ} {y : β} {u : List β} (hu : u ∈ badWords c y k p)
    (hm : m ≤ k) : u.length = k + 1 ∧ Good c (y :: u.take m) := by
  obtain ⟨h1, h2⟩ := mem_filter.mp (mem_filter.mp hu).1
  refine ⟨mem_wordsOf.mp h1, ?_⟩
  have h3 : y :: u.take k = (y :: u.take m) ++ (u.take k).drop m := by
    rw [show u.take m = (u.take k).take m by rw [List.take_take]; congr 1; omega, List.cons_append,
      List.take_append_drop]
  rw [h3] at h2
  exact h2.left

theorem card_badWords_le (hc : MatchSeq c μ) (k : ℕ) (y : β) {p : ℕ} (hp : 1 ≤ p)
    (hcp : c p ≤ k+1) : (badWords c y k p).card ≤ W c β (k+1-c p) := by
  have := hc.lt hp
  rw [← F_single y (k+1-c p)]
  refine card_le_card_of_injOn (List.take (k+1-c p)) (fun u hu => ?_)
    (take_injOn_badWords hc k y hp)
  obtain ⟨h1, h2⟩ := good_take_of_mem (m := k+1-c p) hu (by omega)
  simp only [mem_coe, mem_filter, mem_wordsOf, List.length_take, h1]
  exact ⟨by omega, h2⟩

theorem filter_fit_subset (c : ℕ → ℕ) (k : ℕ) : (Icc 1 (k+1)).filter (fun p => p + c p ≤ k+2) ⊆
    (Icc 1 (k+1)).filter fun p => c p ≤ k+1 := by
  intro p hp
  obtain ⟨h1, h2⟩ := mem_filter.mp hp
  have := (mem_Icc.mp h1).1
  exact mem_filter.mpr ⟨h1, by omega⟩

theorem W_lower (hc : MatchSeq c μ) (k : ℕ) :
    Fintype.card β * W c β k ≤
      W c β (k+1) + ∑ p ∈ (Icc 1 (k+1)).filter (fun p => c p ≤ k+1), W c β (k+1-c p) :=
  (W_lower_of hc k default _ fun _ h1 _ => card_badWords_le hc k default h1 (by omega)).trans
    (Nat.add_le_add_left (sum_le_sum_of_subset (filter_fit_subset c k)) _)

/-- If the last `c 1` letters repeat the letter before them, then the letter before that one is
different, since otherwise the word was not good before. -/
theorem card_badWords_one (hc : MatchSeq c μ) {k : ℕ} (y : β) (hk : c 1 ≤ k) :
    (badWords c y k 1).card ≤ (Fintype.card β - 1) * W c β (k - c 1) := by
  have h2c := hc.two_le
  obtain ⟨n, hn⟩ : ∃ n, n = k - c 1 := ⟨_, rfl⟩
  have hn1 : k + 1 - c 1 = n + 1 := by omega
  let A := (wordsOf β n).filter fun v => Good c ([y] ++ v)
  let next : List β → Finset (List β) := fun v =>
    (univ.filter fun a => (y :: v)[n]? ≠ some a).image fun a => v ++ [a]
  have h1 : (badWords c y k 1).card ≤ (A.biUnion next).card := by
    refine card_le_card_of_injOn (List.take (k+1-c 1)) (fun u hu => ?_)
      (take_injOn_badWords hc k y le_rfl)
    rw [hn1]
    obtain ⟨h1, h2⟩ := good_take_of_mem (m := n) hu (by omega)
    obtain ⟨-, h3⟩ := good_take_of_mem (m := k) hu le_rfl
    have h4 := (mem_filter.mp (mem_coe.mp hu)).2
    have h5 : n < u.length := by omega
    refine mem_coe.mpr (mem_biUnion.mpr ⟨u.take n, mem_filter.mpr
      ⟨mem_wordsOf.mpr (by rw [List.length_take]; omega), h2⟩, mem_image.mpr
      ⟨u[n], mem_filter.mpr ⟨mem_univ _, fun h6 => ?_⟩, by simp⟩⟩)
    -- otherwise the word had a power of period one already
    have h7 : (y :: u)[n]? = (y :: u)[n+1]? := by
      rw [List.getElem?_cons_succ, List.getElem?_eq_getElem h5, ← h6]
      have e : y :: u.take n = (y :: u).take (n+1) := by simp
      rw [e, List.getElem?_take_of_lt (by omega)]
    have e : y :: u.take k = (y :: u).take (k+1) := by simp
    refine h3 n 1 ⟨one_pos, ?_, fun i hi => ?_⟩
    · rw [e, List.length_take, List.length_cons]
      omega
    · rw [e, List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
      rcases Nat.eq_zero_or_pos i with rfl | h8
      · exact h7
      · have h9 := h4 (n+i) (by omega) (by omega)
        rw [show [y].length + (n+i) - 1 = n + i by simp] at h9
        rw [show n + 1 + i = n + i + 1 by omega, List.getElem?_cons_succ, h9]
        rfl
  refine h1.trans (card_biUnion_le.trans ?_)
  have h2 : ∀ v ∈ A, (next v).card ≤ Fintype.card β - 1 := by
    intro v hv
    have hlen := mem_wordsOf.mp (mem_filter.mp hv).1
    refine card_image_le.trans ?_
    have h3 : n < (y :: v).length := by simp [hlen]
    have h4 : (univ.filter fun a => (y :: v)[n]? ≠ some a) = univ.erase (y :: v)[n] := by
      ext a
      rw [List.getElem?_eq_getElem h3]
      simp [eq_comm]
    rw [h4, card_erase_of_mem (mem_univ _), card_univ]
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, smul_eq_mul, mul_comm, ← hn, ← F_single y n]
  rfl

/-- The sharper recurrence, with the exact form of the powers of period one. -/
theorem W_lower_run (hc : MatchSeq c μ) {k : ℕ} (hk : c 1 ≤ k) :
    Fintype.card β * W c β k ≤ W c β (k+1) + ((Fintype.card β - 1) * W c β (k - c 1) +
      ∑ p ∈ (Icc 2 (k+1)).filter (fun p => c p ≤ k+1), W c β (k+1-c p)) := by
  have h1 := W_lower_of hc k (default : β)
    (fun p => if p = 1 then (Fintype.card β - 1) * W c β (k - c 1) else W c β (k+1-c p))
    fun p h1 h2 => by
      by_cases hp : p = 1
      · subst hp
        simpa using card_badWords_one hc default hk
      · rw [ite_eq_right hp]
        exact card_badWords_le hc k default h1 (by omega)
  refine h1.trans (Nat.add_le_add_left
    ((sum_le_sum_of_subset (filter_fit_subset c k)).trans (le_of_eq ?_)) _)
  have h2 : (Icc 1 (k+1)).filter (fun p => c p ≤ k+1) =
      insert 1 ((Icc 2 (k+1)).filter (fun p => c p ≤ k+1)) := by
    ext p
    simp only [mem_filter, mem_insert, mem_Icc]
    constructor
    · rintro ⟨⟨h3, h4⟩, h5⟩
      rcases Nat.eq_or_lt_of_le h3 with h6 | h6
      · exact Or.inl h6.symm
      · exact Or.inr ⟨⟨h6, h4⟩, h5⟩
    · rintro (rfl | ⟨⟨h3, h4⟩, h5⟩)
      · exact ⟨⟨le_rfl, by omega⟩, by omega⟩
      · exact ⟨⟨by omega, h4⟩, h5⟩
  rw [h2, sum_insert (by simp), ite_eq_left rfl]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have := (mem_Icc.mp (mem_filter.mp hp).1).1
  rw [ite_eq_right (by omega)]

theorem W_succ_le (k : ℕ) : W c β (k+1) ≤ Fintype.card β * W c β k := by
  have h : W c β (k+1) = ∑ a : β, F c [default, a] k := by
    unfold W; rw [F_succ]; rfl
  rw [h, ← card_univ, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun a _ => F_le_W (by simp) k

theorem W_le_pow (hc : MatchSeq c μ) (r : ℕ) : W c β r ≤ Fintype.card β ^ r := by
  induction r with
  | zero => simp [W_zero hc]
  | succ r ih =>
    rw [pow_succ, mul_comm]
    exact (W_succ_le r).trans (Nat.mul_le_mul_left _ ih)

/-- A bound for one step gives a bound for `i` steps. -/
theorem ratio_of_step (h0 : 0 ≤ lam) {k i : ℕ} (hs : ∀ j < k, (W c β j : ℝ) ≤ lam * W c β (j+1))
    (hi : i ≤ k) : (W c β (k-i) : ℝ) ≤ lam^i * W c β k := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := hs (k-(i+1)) (by omega)
    rw [show k-(i+1)+1 = k-i by omega] at h1
    calc _ ≤ _ := h1
      _ ≤ lam * (lam^i * W c β k) := mul_le_mul_of_nonneg_left (ih (by omega)) h0
      _ = _ := by ring

/-- **Growth**, from the sharper recurrence. Here `T` bounds the terms of the periods from 2 on, and
`hb` is used for the words of length at most `c 1`. -/
theorem W_step_run (hc : MatchSeq c μ) (h0 : 0 < lam)
    (hb : 1/lam + 1/(Fintype.card β : ℝ)^(c 1 - 1) ≤ Fintype.card β) {T : ℝ}
    (hT : ∀ s : Finset ℕ, (∀ p ∈ s, 2 ≤ p) → ∑ p ∈ s, lam^(c p - 1) ≤ T)
    (hg : 1/lam + (Fintype.card β - 1) * lam^(c 1) + T ≤ Fintype.card β) (k : ℕ) :
    (W c β k : ℝ) ≤ lam * W c β (k+1) := by
  have hq : 1 ≤ Fintype.card β := Fintype.card_pos
  have hq' : (1:ℝ) ≤ Fintype.card β := by exact_mod_cast hq
  have h2c := hc.two_le
  have hsmall : ∀ k, k + 1 < c 1 → Fintype.card β * W c β k ≤ W c β (k+1) := by
    intro k hk
    have h := W_lower (β := β) hc k
    rwa [filter_false_of_mem, sum_empty, Nat.add_zero] at h
    intro p hp
    have := hc.add_sub_le le_rfl (mem_Icc.mp hp).1
    omega
  have hpow : ∀ k, k < c 1 → Fintype.card β ^ k ≤ W c β k := by
    intro k
    induction k with
    | zero => simp [W_zero hc]
    | succ k ih =>
      intro hk
      rw [pow_succ, mul_comm]
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (hsmall k hk)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hW : (0:ℝ) ≤ W c β k := by positivity
    suffices h : 1/lam * (W c β k : ℝ) ≤ W c β (k+1) by
      calc (W c β k : ℝ) = lam * (1/lam * W c β k) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h h0.le
    rcases Nat.lt_trichotomy (k+1) (c 1) with h | h | h
    · have h2 : (Fintype.card β : ℝ) * W c β k ≤ W c β (k+1) := by exact_mod_cast hsmall k h
      have h3 : 1/lam ≤ Fintype.card β := (le_add_of_nonneg_right (by positivity)).trans hb
      exact (mul_le_mul_of_nonneg_right h3 hW).trans h2
    · have h2 := W_lower (β := β) hc k
      have h3 : (Icc 1 (k+1)).filter (fun p => c p ≤ k+1) = {1} := by
        ext p
        simp only [mem_filter, mem_Icc, mem_singleton]
        constructor
        · rintro ⟨⟨h4, -⟩, h5⟩
          have := hc.add_sub_le le_rfl h4
          omega
        · rintro rfl
          omega
      rw [h3, sum_singleton, show k + 1 - c 1 = 0 by omega, W_zero hc] at h2
      have h4 : (Fintype.card β : ℝ) * W c β k ≤ W c β (k+1) + 1 := by exact_mod_cast h2
      have h5 : (Fintype.card β : ℝ)^(c 1 - 1) ≤ W c β k := by
        rw [show c 1 - 1 = k by omega]
        exact_mod_cast hpow k (by omega)
      have h6 : 1 ≤ 1/(Fintype.card β : ℝ)^(c 1 - 1) * W c β k := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
        exact h5
      have h7 := mul_le_mul_of_nonneg_right hb hW
      rw [add_mul] at h7
      linarith
    · have hr : ∀ i ≤ k, (W c β (k-i) : ℝ) ≤ lam^i * W c β k := fun i hi =>
        ratio_of_step h0.le ih hi
      have h2 : (Fintype.card β : ℝ) * W c β k ≤ W c β (k+1) +
          ((Fintype.card β - 1) * W c β (k - c 1) +
            ∑ p ∈ (Icc 2 (k+1)).filter (fun p => c p ≤ k+1), (W c β (k+1-c p) : ℝ)) := by
        have h3 := W_lower_run (β := β) hc (show c 1 ≤ k by omega)
        have h4 : ((Fintype.card β - 1 : ℕ) : ℝ) = Fintype.card β - 1 := by
          rw [Nat.cast_sub hq, Nat.cast_one]
        rw [← h4]
        exact_mod_cast h3
      have h5 : ((Fintype.card β : ℝ) - 1) * W c β (k - c 1) ≤
          (Fintype.card β - 1) * (lam^(c 1) * W c β k) :=
        mul_le_mul_of_nonneg_left (hr _ (by omega)) (by linarith)
      have h6 : ∑ p ∈ (Icc 2 (k+1)).filter (fun p => c p ≤ k+1), (W c β (k+1-c p) : ℝ) ≤
          T * W c β k := by
        calc _ ≤ ∑ p ∈ (Icc 2 (k+1)).filter (fun p => c p ≤ k+1), lam^(c p - 1) * W c β k := by
              refine sum_le_sum fun p hp => ?_
              obtain ⟨h7, h8⟩ := mem_filter.mp hp
              have h9 := (mem_Icc.mp h7).1
              have := hc.lt (show 1 ≤ p by omega)
              have h10 := hr (c p - 1) (by omega)
              rwa [show k - (c p - 1) = k + 1 - c p by omega] at h10
          _ = (∑ p ∈ (Icc 2 (k+1)).filter (fun p => c p ≤ k+1), lam^(c p - 1)) * W c β k := by
              rw [sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right
              (hT _ fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).1) hW
      have h7 := mul_le_mul_of_nonneg_right hg hW
      rw [add_mul, add_mul] at h7
      linarith

/-! ## Powers that reach far beyond the history -/

/-- Pairs `(a, i)`: the power starts `e + 1 + a` letters before the end of the history, its first
period ends `i` letters after it, and it ends within the next `k` letters. -/
def crossingPairs (c : ℕ → ℕ) (e k : ℕ) : Finset (ℕ × ℕ) :=
  (range (k+1) ×ˢ range (k+1)).filter fun x => x.2 + c (e+1+x.1+x.2) ≤ k

/-- An upper bound for the continuations by `k` letters in which a power starts more than `e`
letters before the end of the history and its first period reaches at least to that end. The same
sum bounds the fee at an edge. -/
noncomputable def crossing (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] (e k : ℕ) : ℝ :=
  ∑ x ∈ crossingPairs c e k, (W c β x.2 : ℝ) * W c β (k - (x.2 + c (e+1+x.1+x.2)))

/-- The part of `crossing` with `a + i ≥ m`: these periods stay with the first payer. -/
noncomputable def firstFee (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] (m e k : ℕ) : ℝ :=
  ∑ x ∈ (crossingPairs c e k).filter (fun x => m ≤ x.1 + x.2),
    (W c β x.2 : ℝ) * W c β (k - (x.2 + c (e+1+x.1+x.2)))

theorem firstFee_zero (e k : ℕ) : firstFee c β 0 e k = crossing c β e k := by
  simp [firstFee, crossing]

theorem firstFee_le (m e k : ℕ) : firstFee c β m e k ≤ crossing c β e k :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

theorem firstFee_eq_zero {m e k : ℕ} (h : ∀ n, m < n → k < c (e+n)) : firstFee c β m e k = 0 := by
  unfold firstFee
  rw [filter_false_of_mem, sum_empty]
  rintro ⟨a, i⟩ hx hm
  have h1 := (mem_filter.mp hx).2
  have h2 := h (1+a+i) (by simp only at hm; omega)
  rw [show e + (1+a+i) = e+1+a+i by omega] at h2
  simp only at h1
  omega

theorem crossing_eq_zero (hc : MatchSeq c μ) {e k : ℕ} (he : 1 ≤ e) (h : k ≤ c e) :
    crossing c β e k = 0 := by
  unfold crossing crossingPairs
  rw [filter_false_of_mem, sum_empty]
  rintro ⟨a, i⟩ _
  have := hc.add_sub_le he (show e ≤ e+1+a+i by omega)
  simp only
  omega

theorem crossing_nonneg (e k : ℕ) : 0 ≤ crossing c β e k :=
  sum_nonneg fun _ _ => by positivity

/-- The pairs with `a ≥ N - e` contribute at least `crossing c β N k` to `crossing c β e k`. -/
theorem crossing_split (hc : MatchSeq c μ) {e N : ℕ} (he : e ≤ N) (k : ℕ) :
    ∑ x ∈ (crossingPairs c e k).filter (fun x => x.1 + e + 1 ≤ N),
        (W c β x.2 : ℝ) * W c β (k - (x.2 + c (e+1+x.1+x.2))) + crossing c β N k ≤
      crossing c β e k := by
  let g : ℕ × ℕ → ℕ × ℕ := fun x => (x.1 + (N - e), x.2)
  have hg : ∀ x : ℕ × ℕ, e + 1 + (g x).1 + (g x).2 = N + 1 + x.1 + x.2 := fun x => by
    simp only [g]
    omega
  have h1 : crossing c β N k = ∑ x ∈ (crossingPairs c N k).image g,
      (W c β x.2 : ℝ) * W c β (k - (x.2 + c (e+1+x.1+x.2))) := by
    rw [sum_image fun x _ y _ h => by
      simp only [g, Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2]
    exact sum_congr rfl fun x _ => by rw [hg]
  rw [h1, ← sum_union]
  · refine sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) fun y hy => ?_)
      fun _ _ _ => by positivity
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have h2 := (mem_filter.mp hx).2
    have h3 := hc.lt (show 1 ≤ N + 1 + x.1 + x.2 by omega)
    have h4 : (g x).1 = x.1 + (N - e) := rfl
    have h5 : (g x).2 = x.2 := rfl
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, ?_⟩
    · omega
    · omega
    · rw [hg]
      omega
  · rw [disjoint_left]
    intro y hy hy'
    obtain ⟨x, -, rfl⟩ := mem_image.mp hy'
    have := (mem_filter.mp hy).2
    simp only [g] at this
    omega

/-- A bound for the periods from `e + M + 1` on from lower bounds `r + w m - t` for the match
sequence. The power has period `e + m`, and its first period ends `i < m` letters after the
history. -/
theorem firstFee_le_of (hc : MatchSeq c μ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hs : ∀ k, (W c β k : ℝ) ≤ lam * W c β (k+1)) {x : ℝ} (hx : x = Fintype.card β * lam)
    {e r t M : ℕ} (k : ℕ) {w : ℕ → ℕ} (ht : ∀ m, M < m → t ≤ w m)
    (hw : ∀ m, M < m → r + w m ≤ c (e+m) + t) {φ : ℝ}
    (hφ : ∀ K, ∑ m ∈ (range K).filter (M < ·), lam^(w m) * ∑ i ∈ range m, x^i ≤ φ) :
    lam^t * firstFee c β M e k ≤ φ * W c β (k-r) := by
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  unfold firstFee
  set A := (crossingPairs c e k).filter (fun x => M ≤ x.1 + x.2) with hA
  have hterm : ∀ y ∈ A, lam^t * ((W c β y.2 : ℝ) * W c β (k - (y.2 + c (e+1+y.1+y.2)))) ≤
      lam^(w (1+y.1+y.2)) * x^y.2 * W c β (k-r) := by
    rintro ⟨a, i⟩ hy
    obtain ⟨hy, hm⟩ := mem_filter.mp hy
    have h3 := (mem_filter.mp hy).2
    simp only at h3 hm ⊢
    have h4 := hw (1+a+i) (by omega)
    have h4' := ht (1+a+i) (by omega)
    rw [show e + (1+a+i) = e+1+a+i by omega] at h4
    have h5 := ratio_of_step h0 (fun j _ => hs j) (k := k-r) (i := i + c (e+1+a+i) - r) (by omega)
    rw [show k - r - (i + c (e+1+a+i) - r) = k - (i + c (e+1+a+i)) by omega] at h5
    have h6 : lam^t * lam^(i + c (e+1+a+i) - r) ≤ lam^(i + w (1+a+i)) := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one h0 h1 (by omega)
    have h7 : (W c β i : ℝ) ≤ (Fintype.card β : ℝ)^i := by exact_mod_cast W_le_pow (β := β) hc i
    calc _ ≤ lam^t * ((Fintype.card β : ℝ)^i * (lam^(i + c (e+1+a+i) - r) * W c β (k-r))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h7 h5 (by positivity) (by positivity))
            (by positivity)
      _ = (Fintype.card β : ℝ)^i * (lam^t * lam^(i + c (e+1+a+i) - r) * W c β (k-r)) := by ring
      _ ≤ (Fintype.card β : ℝ)^i * (lam^(i + w (1+a+i)) * W c β (k-r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 (by positivity))
            (by positivity)
      _ = _ := by rw [hx, mul_pow, pow_add]; ring
  let g : ℕ × ℕ → (_ : ℕ) × ℕ := fun y => ⟨1+y.1+y.2, y.2⟩
  have hinj : Set.InjOn g (A : Set (ℕ × ℕ)) := by
    rintro ⟨a, i⟩ _ ⟨a', i'⟩ _ h
    simp only [g, Sigma.mk.injEq, heq_eq_eq] at h
    simp only [Prod.mk.injEq]
    omega
  have hsub : A.image g ⊆ ((range (2*k+2)).filter (M < ·)).sigma range := by
    intro z hz
    obtain ⟨⟨a, i⟩, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hy, hm⟩ := mem_filter.mp hy
    have h3 := mem_product.mp (mem_filter.mp hy).1
    simp only [mem_range] at h3 hm
    simp only [g, mem_sigma, mem_range, mem_filter]
    omega
  rw [mul_sum]
  calc _ ≤ _ := sum_le_sum hterm
    _ = (∑ y ∈ A, lam^(w (1+y.1+y.2)) * x^y.2) * W c β (k-r) := by rw [sum_mul]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (hφ (2*k+2))) (by positivity)
      calc _ = ∑ z ∈ A.image g, lam^(w z.1) * x^z.2 := (sum_image hinj).symm
        _ ≤ ∑ z ∈ ((range (2*k+2)).filter (M < ·)).sigma range, lam^(w z.1) * x^z.2 :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = _ := by
            rw [sum_sigma]
            exact sum_congr rfl fun m _ => by simp only [mul_sum]

/-- A bound for `crossing` from lower bounds `r + w m` for the match sequence. -/
theorem crossing_le_of (hc : MatchSeq c μ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hs : ∀ k, (W c β k : ℝ) ≤ lam * W c β (k+1)) {x : ℝ} (hx : x = Fintype.card β * lam)
    {e r : ℕ} (k : ℕ) {w : ℕ → ℕ} (hw : ∀ m, 1 ≤ m → r + w m ≤ c (e+m)) {φ : ℝ}
    (hφ : ∀ K, ∑ m ∈ range K, lam^(w m) * ∑ i ∈ range m, x^i ≤ φ) :
    crossing c β e k ≤ φ * W c β (k-r) := by
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h := firstFee_le_of hc h0 h1 hs hx k (t := 0) (M := 0) (fun _ _ => Nat.zero_le _) hw
    fun K => (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => by positivity).trans (hφ K)
  rwa [pow_zero, one_mul, firstFee_zero] at h

/-- After any history `t y`, at most the share `κ` of the words `v` with `y v` good complete a power
whose first period contains the last two letters of the history. -/
def CrossingLe (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] (κ : ℝ) : Prop :=
  ∀ (t : List β) (y : β) (S : Finset (List β)) (k : ℕ),
    (∀ v ∈ S, v.length = k ∧ Good c (y :: v) ∧
      ∃ s p, Power c (t ++ [y] ++ v) s p ∧ s + 1 ≤ t.length ∧ t.length + 1 ≤ s + p) →
    (S.card : ℝ) ≤ κ * W c β k

/-- The counts grow at least by the factor `1/lam` with each letter, and few words complete a power
that begins before the last letter of the history. -/
structure GrowthRate (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] (lam κ : ℝ) : Prop where
  pos : 0 < lam
  lt_one : lam < 1
  step : ∀ k, (W c β k : ℝ) ≤ lam * W c β (k+1)
  crossing_card : CrossingLe c β κ

/-- What the proof needs to know about the counts, for steps at least `μ`: besides the growth, `φ`
bounds the words in which a power crosses the end of the history, and `ω` is the largest fee of an
edge. The last condition compares the fee with the gap at a letter of `S`. -/
structure Rates (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] (μ : ℕ) (lam φ κ ω : ℝ) : Prop
    extends GrowthRate c β lam κ where
  crossing_le : ∀ e k, 1 ≤ e → c e ≤ k → crossing c β e k ≤ φ * W c β (k - c e)
  nonneg : 0 ≤ φ
  le : φ ≤ ω
  old_letter : lam^μ * ω + φ + κ + lam^3/(1-lam) ≤ 1

theorem GrowthRate.ratio {κ : ℝ} (hl : GrowthRate c β lam κ) {k i : ℕ} (hi : i ≤ k) :
    (W c β (k-i) : ℝ) ≤ lam^i * W c β k :=
  ratio_of_step hl.pos.le (fun j _ => hl.step j) hi

/-- The fee `f` is at most `ω` times the number of words left after `c e` of `k` letters. -/
def FeeLe (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] (ω : ℝ) (e k : ℕ) (f : ℝ) : Prop :=
  (k < c e → f ≤ 0) ∧ (c e ≤ k → f ≤ ω * W c β (k - c e))

variable {φ κ ω : ℝ}

theorem feeLe_crossing (hc : MatchSeq c μ) (hl : Rates c β μ lam φ κ ω) {e k : ℕ} (he : 1 ≤ e) :
    FeeLe c β ω e k (crossing c β e k) :=
  ⟨fun h => (crossing_eq_zero hc he h.le).le, fun h => (hl.crossing_le e k he h).trans
    (mul_le_mul_of_nonneg_right hl.le (by positivity))⟩

theorem feeLe_zero (hl : Rates c β μ lam φ κ ω) {e k : ℕ} : FeeLe c β ω e k 0 :=
  ⟨fun _ => le_rfl, fun _ => mul_nonneg (hl.nonneg.trans hl.le) (by positivity)⟩

/-- The words in which a power crosses the end of the history, with a condition `r` on the pair
`(a, i)`. -/
theorem count_crossing_filter (hc : MatchSeq c μ) (r : ℕ × ℕ → Prop) [DecidablePred r]
    (h : List β) (y : β) (S : Finset (List β)) {e k : ℕ}
    (hh : h ≠ []) (hS : ∀ v ∈ S, v.length = k ∧ Good c (y :: v) ∧
      ∃ s p, Power c (h ++ v) s p ∧ s + e + 1 ≤ h.length ∧ h.length ≤ s + p ∧
        r (h.length - s - (e+1), s + p - h.length)) :
    (S.card : ℝ) ≤ ∑ x ∈ (crossingPairs c e k).filter r,
      (W c β x.2 : ℝ) * W c β (k - (x.2 + c (e+1+x.1+x.2))) := by
  let C := fun x : ℕ × ℕ => S.filter fun v =>
    Forced h v (e+1+x.1+x.2) x.2 (x.2 + c (e+1+x.1+x.2))
  have hsub : S ⊆ ((crossingPairs c e k).filter r).biUnion C := by
    intro v hv
    obtain ⟨h1, -, s, p, hP, h2, h3, hr⟩ := hS v hv
    have h4 := hP.2.1
    have h5 := hc.lt hP.1
    rw [List.length_append, h1] at h4
    have hp : e + 1 + (h.length - s - (e+1)) + (s + p - h.length) = p := by omega
    rw [mem_biUnion]
    refine ⟨(h.length - s - (e+1), s + p - h.length), mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, ?_⟩, hr⟩, mem_filter.mpr ⟨hv, ?_⟩⟩
    · simp only; omega
    · simp only; omega
    · simp only [hp]; omega
    · simp only [hp]
      intro i hi1 hi2
      have h6 := hP.2.2 (i - (s+p-h.length)) (by omega)
      rw [show s + p + (i - (s+p-h.length)) = h.length + i by omega,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h6
      rw [← h6]
      congr 1; omega
  have hC : ∀ x ∈ (crossingPairs c e k).filter r,
      (C x).card ≤ W c β x.2 * W c β (k - (x.2 + c (e+1+x.1+x.2))) := by
    intro x hx
    have h1 := (mem_filter.mp (mem_filter.mp hx).1).2
    refine count_forced h y (C x) (P := e+1+x.1+x.2) (fun v hv => ?_) hh (by omega) (by omega)
    obtain ⟨h2, h3⟩ := mem_filter.mp hv
    exact ⟨(hS v h2).1, (hS v h2).2.1, h3⟩
  have h1 := (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum hC))
  exact_mod_cast h1

/-- The words that `crossing` bounds. -/
theorem count_crossing (hc : MatchSeq c μ) (h : List β) (y : β) (S : Finset (List β)) {e k : ℕ}
    (hh : h ≠ []) (hS : ∀ v ∈ S, v.length = k ∧ Good c (y :: v) ∧
      ∃ s p, Power c (h ++ v) s p ∧ s + e + 1 ≤ h.length ∧ h.length ≤ s + p) :
    (S.card : ℝ) ≤ crossing c β e k := by
  have h1 := count_crossing_filter hc (fun _ => True) h y S (e := e) (k := k) hh fun v hv => by
    obtain ⟨h2, h3, s, p, h4, h5, h6⟩ := hS v hv
    exact ⟨h2, h3, s, p, h4, h5, h6, trivial⟩
  unfold crossing
  simpa only [filter_true] using h1

theorem crossing_card_of (hc : MatchSeq c μ) {κ : ℝ}
    (h : ∀ k, crossing c β 1 k ≤ κ * W c β k) : CrossingLe c β κ := by
  intro t y S k hS
  refine (count_crossing hc (t ++ [y]) y S (by simp) fun v hv => ?_).trans (h k)
  obtain ⟨h1, h2, s, p, h3, h4, h5⟩ := hS v hv
  refine ⟨h1, h2, s, p, h3, ?_, ?_⟩ <;>
  · rw [List.length_append, List.length_singleton]
    omega

/-! ## Lower bounds -/

/-- After a good word, a new letter is at least as good as a letter of the word. -/
def OldLe (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] : Prop :=
  ∀ (S : List β) (y o : β), Good c S → o ∉ S → y ∈ S → ∀ k, F c (S ++ [y]) k ≤ F c (S ++ [o]) k

/-- After a double letter there are at most `x` times as many words as after a single one. -/
def PairLe (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] (x : ℝ) : Prop :=
  ∀ k, (F c [(default : β), default] k : ℝ) ≤ x * W c β (k+1)

/-- After the last letter of `h`, at most the share `x` of the words of length `k` begin with the
letter that stands `P` places before the end of `h`. -/
def LetterLe (c : ℕ → ℕ) (h : List β) (P : ℕ) (x : ℝ) (k : ℕ) : Prop :=
  0 ≤ x ∧ ∀ (y a : β) (n : ℕ), k = n + 1 → h[h.length-1]? = some y → h[h.length-P]? = some a →
    (F c [y, a] n : ℝ) ≤ x * W c β k

theorem PairLe.letterLe {x : ℝ} (hx : 0 ≤ x) (hp : PairLe c β x) {h : List β} {k : ℕ} :
    LetterLe c h 1 x k := by
  refine ⟨hx, ?_⟩
  rintro y a n rfl h1 h2
  obtain rfl : y = a := Option.some.inj (h1.symm.trans h2)
  have h3 := F_perm (c := c) (Equiv.swap y default) [y, y] n
  rw [← h3]
  simpa using hp n

/-- **Lower bound.** Let `M` contain every period `P` at which the last `d ≥ 1` letters of `t y`
repeat earlier ones, and let `c P - d ≥ l P`. Each such period spoils at most the share `x P` of the
continuations. This is `lam ^ l P`, or a bound for the words that begin with a given letter if
one more letter completes the power. The share `a` of the words with the property `A` is given up at
once, and the periods that force this property need not be in `M`. -/
theorem F_lower_of (hc : MatchSeq c μ) {κ' : ℝ} (hl : GrowthRate c β lam κ') {t : List β} {y : β}
    (hg : Good c (t ++ [y])) {k : ℕ} (A : List β → Prop) (M : Finset ℕ) (l : ℕ → ℕ)
    (hM : ∀ P d, 1 ≤ P → 1 ≤ d → P + d ≤ (t ++ [y]).length →
      (∀ i < d, (t ++ [y])[(t ++ [y]).length-1-i]? = (t ++ [y])[(t ++ [y]).length-1-i-P]?) →
      d < c P → (P ∈ M ∧ l P + d ≤ c P) ∨ ∀ v, Forced (t ++ [y]) v P 0 (c P - d) → A v)
    (x : ℕ → ℝ) (hx : ∀ P ∈ M, lam^(l P) ≤ x P ∨ l P = 1 ∧ LetterLe c (t ++ [y]) P (x P) k)
    {a κ K : ℝ}
    (hA : (((wordsOf β k).filter fun v => Good c (y :: v) ∧ A v).card : ℝ) ≤ a * W c β k)
    (hC : ∀ S : Finset (List β), (∀ v ∈ S, v.length = k ∧ Good c (y :: v) ∧ ¬ A v ∧
      ∃ s p, Power c (t ++ [y] ++ v) s p ∧ s + 1 ≤ t.length ∧ t.length + 1 ≤ s + p) →
      (S.card : ℝ) ≤ κ * W c β k)
    (hK : ∑ P ∈ M, x P ≤ K) : (1 - a - κ - K) * W c β k ≤ F c (t ++ [y]) k := by
  set h := t ++ [y] with hdef
  have hh : h ≠ [] := by simp [hdef]
  have hH : h.length = t.length + 1 := by simp [hdef]
  have h0 := hl.pos
  have gl : ∀ (v : List β) i, i < h.length → (h ++ v)[i]? = h[i]? := fun v i hi =>
    List.getElem?_append_left hi
  have gr : ∀ (v : List β) i, (h ++ v)[h.length + i]? = v[i]? := fun v i => by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have gt : ∀ (v : List β) i, (h ++ v)[t.length + i]? = ([y] ++ v)[i]? := fun v i => by
    have : h ++ v = t ++ ([y] ++ v) := by simp [hdef]
    rw [this, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  clear_value h
  let V := (wordsOf β k).filter fun v => Good c ([y] ++ v)
  let C := V.filter fun v => ¬ A v ∧
    ∃ s p, Power c (h ++ v) s p ∧ s + 1 + 1 ≤ h.length ∧ h.length ≤ s + p
  let I := fun P => V.filter fun v => 0 < P ∧ l P ≤ k ∧ Forced h v P 0 (l P)
  have hsub : V ⊆
      ((wordsOf β k).filter fun v => Good c (h ++ v)) ∪ C ∪ M.biUnion I ∪ V.filter A := by
    intro v hv
    have hv' := mem_filter.mp hv
    have hlen := mem_wordsOf.mp hv'.1
    rw [mem_union, mem_union, mem_union]
    by_cases hAv : A v
    · right; exact mem_filter.mpr ⟨hv, hAv⟩
    left
    by_cases hgv : Good c (h ++ v)
    · left; left; exact mem_filter.mpr ⟨hv'.1, hgv⟩
    obtain ⟨s, P, hP⟩ := not_good hgv
    have hlP := hP.2.1
    have hP0 := hP.1
    rw [List.length_append, hlen] at hlP
    have h1 : s + 1 < h.length := by
      by_contra hs
      refine hv'.2 (s - t.length) P (hP.congr fun i hi => ?_)
      rw [← gt]
      congr 1; omega
    have h2 : h.length < s + P + c P := by
      by_contra hs
      exact hg s P (hP.congr fun i hi => (gl v _ (by omega)).symm)
    by_cases hcen : h.length ≤ s + P
    · left; right
      exact mem_filter.mpr ⟨hv, hAv, s, P, hP, h1, hcen⟩
    · right
      have hforced : ∀ L ≤ c P - (h.length - s - P), Forced h v P 0 L := by
        intro L hL i _ hi2
        have := hP.2.2 (h.length - s - P + i) (by omega)
        rw [show s + P + (h.length - s - P + i) = h.length + i by omega, gr] at this
        rw [← this]
        congr 1; omega
      have h5 := hM P (h.length - s - P) (by omega) (by omega) (by omega) (by
        intro i hi
        have := hP.2.2 (h.length - s - P - 1 - i) (by omega)
        rw [gl v _ (by omega), gl v _ (by omega)] at this
        rw [show h.length - 1 - i = s + P + (h.length - s - P - 1 - i) by omega, ← this]
        congr 1; omega) (by omega)
      obtain ⟨hPM, hd⟩ := h5.resolve_right fun h5 => hAv (h5 v (hforced _ le_rfl))
      rw [mem_biUnion]
      exact ⟨P, hPM, mem_filter.mpr ⟨hv, hP0, by omega, hforced _ (by omega)⟩⟩
  have hV : V.card = W c β k := F_single y k
  have hC' : (C.card : ℝ) ≤ κ * W c β k := by
    refine hC C fun v hv => ?_
    obtain ⟨h1, h7, s, p, h2, h5, h6⟩ := mem_filter.mp hv
    obtain ⟨h3, h4⟩ := mem_filter.mp h1
    exact ⟨mem_wordsOf.mp h3, h4, h7, s, p, h2, by omega, by omega⟩
  have hA' : ((V.filter A).card : ℝ) ≤ a * W c β k := by
    refine le_trans ?_ hA
    exact_mod_cast card_le_card fun v hv => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hv
      obtain ⟨h3, h4⟩ := mem_filter.mp h1
      exact mem_filter.mpr ⟨h3, h4, h2⟩
  have hI : ∀ P ∈ M, ((I P).card : ℝ) ≤ x P * W c β k := by
    intro P hPM
    by_cases hP : 0 < P ∧ l P ≤ k
    swap
    · have h1 : I P = ∅ := by
        simp only [I]
        rw [filter_eq_empty_iff]
        exact fun v _ h => hP ⟨h.1, h.2.1⟩
      have h2 : 0 ≤ x P := by
        rcases hx P hPM with h2 | ⟨-, h2, -⟩
        · exact (pow_nonneg h0.le _).trans h2
        · exact h2
      rw [h1, card_empty, Nat.cast_zero]
      positivity
    rcases hx P hPM with h2 | ⟨h2, -, h3⟩
    · have h1 := count_forced h y (I P) (P := P) (m := 0) (L := l P) (k := k) (fun v hv => by
        obtain ⟨h1, -, -, h2⟩ := mem_filter.mp hv
        obtain ⟨h3, h4⟩ := mem_filter.mp h1
        exact ⟨mem_wordsOf.mp h3, h4, h2⟩) hh hP.1 (by omega)
      rw [W_zero hc, one_mul] at h1
      exact (le_trans (by exact_mod_cast h1) (hl.ratio hP.2)).trans
        (mul_le_mul_of_nonneg_right h2 (by positivity))
    · -- the next letter is forced
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k-1, by omega⟩
      obtain ⟨a, ha⟩ : ∃ a, h[h.length-P]? = some a :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have h4 : h[h.length-1]? = some y := by
        have h6 := gt [] 0
        rw [List.append_nil, Nat.add_zero, show t.length = h.length - 1 by omega] at h6
        simpa using h6
      refine le_trans ?_ (h3 y a k rfl h4 ha)
      have h5 : ∀ v ∈ I P, ∃ v', v = a :: v' ∧ v'.length = k ∧ Good c ([y, a] ++ v') := by
        intro v hv
        obtain ⟨h1, -, -, h5⟩ := mem_filter.mp hv
        obtain ⟨h6, h7⟩ := mem_filter.mp h1
        have h8 := mem_wordsOf.mp h6
        have h9 := h5 0 le_rfl (by omega)
        rw [Nat.add_zero, gl v _ (by omega), ha] at h9
        cases v with
        | nil => simp at h8
        | cons b v' =>
          obtain rfl : b = a := by simpa using h9
          exact ⟨v', rfl, by simpa using h8, by simpa using h7⟩
      have h6 : (I P).card ≤ F c [y, a] k := by
        unfold F
        refine card_le_card_of_injOn List.tail (fun v hv => ?_) fun v hv w hw he => ?_
        · obtain ⟨v', rfl, h6, h7⟩ := h5 v hv
          exact mem_filter.mpr ⟨mem_wordsOf.mpr h6, h7⟩
        · obtain ⟨v', rfl, -⟩ := h5 v hv
          obtain ⟨w', rfl, -⟩ := h5 w hw
          rw [show v' = w' from he]
      exact_mod_cast h6
  have hN : W c β k ≤ F c h k + C.card + ∑ P ∈ M, (I P).card + (V.filter A).card := by
    rw [← hV]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_biUnion_le)) le_rfl))
  have hN' : (W c β k : ℝ) ≤ F c h k + C.card + ∑ P ∈ M, ((I P).card : ℝ) +
      (V.filter A).card := by
    exact_mod_cast hN
  have h1 := sum_le_sum hI
  rw [← sum_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) (W c β k))
  linarith

/-- The lower bound with nothing given up at once. -/
theorem F_lower (hc : MatchSeq c μ) (hl : GrowthRate c β lam κ) {h : List β}
    (hh : h ≠ []) (hg : Good c h) (M : Finset ℕ) (l : ℕ → ℕ)
    (hM : ∀ P d, 1 ≤ P → 1 ≤ d → P + d ≤ h.length →
      (∀ i < d, h[h.length-1-i]? = h[h.length-1-i-P]?) → P ∈ M ∧ l P + d ≤ c P)
    (x : ℕ → ℝ) (k : ℕ) (hx : ∀ P ∈ M, lam^(l P) ≤ x P ∨ l P = 1 ∧ LetterLe c h P (x P) k)
    {K : ℝ} (hK : ∑ P ∈ M, x P ≤ K) : (1 - κ - K) * W c β k ≤ F c h k := by
  obtain ⟨t, y, rfl⟩ : ∃ t y, h = t ++ [y] := ⟨_, _, (List.dropLast_append_getLast hh).symm⟩
  have h1 := F_lower_of hc hl hg (fun _ => False) M l
    (fun P d h1 h2 h3 h4 _ => Or.inl (hM P d h1 h2 h3 h4)) x hx (a := 0) (by simp)
    (fun S hS => hl.crossing_card t y S k fun v hv => by
      obtain ⟨g1, g2, -, g3⟩ := hS v hv
      exact ⟨g1, g2, g3⟩) hK
  rwa [sub_zero] at h1

/-- The same after one more letter `a`. The hypothesis `1 ≤ l P` also makes `w a` good. -/
theorem lower_snoc_of (hc : MatchSeq c μ) (hl : GrowthRate c β lam κ) {w : List β}
    {a : β} (hw : Good c w) (M : Finset ℕ) (l : ℕ → ℕ)
    (hM : ∀ P d, 1 ≤ P → 1 ≤ d → P + d ≤ w.length + 1 →
      (∀ i < d, (w ++ [a])[w.length-i]? = (w ++ [a])[w.length-i-P]?) →
      P ∈ M ∧ 1 ≤ l P ∧ l P + d ≤ c P)
    (x : ℕ → ℝ) (k : ℕ)
    (hx : ∀ P ∈ M, lam^(l P) ≤ x P ∨ l P = 1 ∧ LetterLe c (w ++ [a]) P (x P) k)
    {K : ℝ} (hK : ∑ P ∈ M, x P ≤ K) :
    (1 - κ - K) * W c β k ≤ F c (w ++ [a]) k := by
  have hg : Good c (w ++ [a]) := good_snoc hw fun p h1 h2 h3 => by
    have := hc.lt h1
    have := (hM p (c p) h1 (by omega) h2 h3).2
    omega
  refine F_lower hc hl (by simp) hg M l (fun P d h1 h2 h3 h4 => ?_) x k hx hK
  rw [List.length_append, List.length_singleton] at h3
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at h4
  have := hM P d h1 h2 h3 h4
  exact ⟨this.1, this.2.2⟩

/-- The same with the cost `lam ^ l P` for every period. -/
theorem lower_snoc (hc : MatchSeq c μ) (hl : GrowthRate c β lam κ) {w : List β}
    {a : β} (hw : Good c w) (M : Finset ℕ) (l : ℕ → ℕ)
    (hM : ∀ P d, 1 ≤ P → 1 ≤ d → P + d ≤ w.length + 1 →
      (∀ i < d, (w ++ [a])[w.length-i]? = (w ++ [a])[w.length-i-P]?) →
      P ∈ M ∧ 1 ≤ l P ∧ l P + d ≤ c P)
    {K : ℝ} (hK : ∑ P ∈ M, lam^(l P) ≤ K) (k : ℕ) :
    (1 - κ - K) * W c β k ≤ F c (w ++ [a]) k :=
  lower_snoc_of hc hl hw M l hM (fun P => lam^(l P)) k (fun _ _ => Or.inl le_rfl) hK

end PowerFree
