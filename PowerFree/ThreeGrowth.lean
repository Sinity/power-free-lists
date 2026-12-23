module

public import PowerFree.Doubled

@[expose] public section

/-!
# Growth for three letters and exponents up to `5/2`

Here `c 1 = 2` and `c 2 = 3`. The words that end with a power of period 1, 2 or 3 are counted
exactly enough (`card_badWords_one_le`, `card_badWords_two_le`, `card_badWords_three_le`) that the
counts grow at least by the factor `500/197` with each letter. The proof bounds at the same time the
share of the words that begin with a doubled letter (`LowSeq.growth`).
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (wordsOf mem_wordsOf)

variable {β : Type} [Fintype β] {c : ℕ → ℕ} {μ : ℕ}

/-! ## Powers of short period at the end -/

/-- The words in `badWords` by position: the last `c p` letters repeat, and there was no power
before the last letter. -/
theorem badWords_facts {k p : ℕ} {y : β} {u : List β} (hu : u ∈ badWords c y k p) :
    u.length = k + 1 ∧
      (∀ j, k + 1 - c p ≤ j → j < k + 1 → (y :: u)[j+1]? = (y :: u)[j+1-p]?) ∧
      ∀ s r, 1 ≤ r → s + r + c r ≤ k + 1 → ∃ i < c r, (y :: u)[s+i]? ≠ (y :: u)[s+r+i]? := by
  obtain ⟨h1, h2⟩ := good_take_of_mem hu le_rfl
  refine ⟨h1, fun j hj1 hj2 => ?_, fun s r hr hs => ?_⟩
  · have h3 := (mem_filter.mp hu).2 j hj1 hj2
    rw [List.getElem?_cons_succ, h3, List.length_singleton, Nat.add_comm 1 j]
    rfl
  · by_contra hn
    push Not at hn
    have e : y :: u.take k = (y :: u).take (k+1) := by simp
    refine h2 s r ⟨hr, ?_, fun i hi => ?_⟩
    · rw [e, List.length_take, List.length_cons]
      omega
    · rw [e, List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
      exact hn i hi

omit [Fintype β] in
theorem cons_take_getElem? {y : β} {u : List β} {m j : ℕ} (hj : j ≤ m) :
    (y :: u.take m)[j]? = (y :: u)[j]? := by
  have e : y :: u.take m = (y :: u).take (m+1) := by simp
  rw [e, List.getElem?_take_of_lt (by omega)]

omit [Fintype β] in
theorem getElem?_eq_some_getD {w : List β} {j : ℕ} (hj : j < w.length) (y : β) :
    w[j]? = some (w.getD j y) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl

variable [Inhabited β]

theorem card_badWords_one_le (hc : MatchSeq c μ) (h1 : c 1 = 2) (y : β) (k : ℕ) :
    (badWords c y (k+1) 1).card ≤ doubled c β k := by
  rw [← card_ends_doubled y k]
  refine card_le_card_of_injOn (List.take (k+1)) (fun u hu => ?_) fun u hu v hv he => ?_
  · obtain ⟨h2, h3⟩ := good_take_of_mem (m := k+1) hu le_rfl
    obtain ⟨-, h4, -⟩ := badWords_facts hu
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_wordsOf.mpr (by rw [List.length_take]; omega), h3, ?_⟩)
    rw [cons_take_getElem? le_rfl, cons_take_getElem? (by omega)]
    exact h4 k (by omega) (by omega)
  · refine take_injOn_badWords hc (k+1) y le_rfl hu hv ?_
    have h2 := congrArg (List.take (k+1+1-c 1)) he
    rwa [List.take_take, List.take_take, min_eq_left (by omega)] at h2

omit [Inhabited β] in
theorem card_ne_ne (hq : Fintype.card β = 3) (x z : β) :
    (univ.filter fun a => a ≠ x ∧ a ≠ z).card ≤ 1 + if x = z then 1 else 0 := by
  have h1 : (univ.filter fun a => a ≠ x ∧ a ≠ z) = (univ.erase x).erase z := by
    ext a
    simp [and_comm]
  rw [h1]
  by_cases h : x = z
  · rw [h, erase_eq_of_notMem (notMem_erase z _), card_erase_of_mem (mem_univ _), card_univ, hq]
    simp
  · rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, hq]
    simp

/-- Words of length `m + 1` after `y`, with weight 2 if the last two letters agree. -/
theorem sum_ends (y : β) (m : ℕ) :
    ∑ v ∈ (wordsOf β (m+1)).filter (fun v => Good c (y :: v)),
      (if (y :: v)[m]? = (y :: v)[m+1]? then 1 else 0) = doubled c β m := by
  rw [← card_ends_doubled y m, endsDoubled, ← card_filter, filter_filter]
  congr 1
  exact filter_congr fun v _ => and_congr_right fun _ => eq_comm

/-- Period 2: the first period consists of the last letter `z` of a good word and a letter that
differs from `z` and from the letter before `z`. -/
theorem card_badWords_two_le (hc : MatchSeq c μ) (h1 : c 1 = 2) (h2 : c 2 = 3)
    (hq : Fintype.card β = 3) (y : β) (m : ℕ) :
    (badWords c y (m+4) 2).card ≤ W c β (m+1) + doubled c β m := by
  let A := (wordsOf β (m+1)).filter fun v => Good c (y :: v)
  let next : List β → Finset (List β) := fun v =>
    (univ.filter fun a => a ≠ (y :: v).getD m y ∧ a ≠ (y :: v).getD (m+1) y).image fun a => v ++ [a]
  have h3 : (badWords c y (m+4) 2).card ≤ (A.biUnion next).card := by
    refine card_le_card_of_injOn (List.take (m+2)) (fun u hu => ?_) (by
      have := take_injOn_badWords hc (m+4) y (p := 2) (by omega)
      rwa [show m + 4 + 1 - c 2 = m + 2 by omega] at this)
    obtain ⟨h3, h4, h5⟩ := badWords_facts hu
    obtain ⟨-, h6⟩ := good_take_of_mem (m := m+1) hu (by omega)
    have e3 := h4 (m+2) (by omega) (by omega)
    have e4 := h4 (m+3) (by omega) (by omega)
    simp only [show m + 2 + 1 - 2 = m + 1 by omega, show m + 3 + 1 - 2 = m + 2 by omega] at e3 e4
    have h7 : m + 1 < u.length := by omega
    have h8 : (y :: u)[m+2]? = some u[m+1] := by
      rw [List.getElem?_cons_succ, List.getElem?_eq_getElem h7]
    have h9 : ∀ j ≤ m + 1, (y :: u)[j]? = some ((y :: u.take (m+1)).getD j y) := by
      intro j hj
      rw [← cons_take_getElem? hj]
      exact getElem?_eq_some_getD (by rw [List.length_cons, List.length_take]; omega) y
    refine mem_coe.mpr (mem_biUnion.mpr ⟨u.take (m+1), mem_filter.mpr
      ⟨mem_wordsOf.mpr (by rw [List.length_take]; omega), h6⟩, mem_image.mpr
      ⟨u[m+1], mem_filter.mpr ⟨mem_univ _, fun h => ?_, fun h => ?_⟩, by simp⟩⟩)
    · obtain ⟨i, hi, hne⟩ := h5 m 2 (by omega) (by omega)
      have e2 : (y :: u)[m+2]? = (y :: u)[m]? := by rw [h8, h9 m (by omega), h]
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact hne e2.symm
      · exact hne e3.symm
      · exact hne e4.symm
    · obtain ⟨i, hi, hne⟩ := h5 (m+1) 1 (by omega) (by omega)
      have e2 : (y :: u)[m+2]? = (y :: u)[m+1]? := by rw [h8, h9 (m+1) le_rfl, h]
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact hne e2.symm
      · exact hne (e2.trans e3.symm)
  refine h3.trans (card_biUnion_le.trans ?_)
  have h4 : ∀ v ∈ A, (next v).card ≤ 1 + if (y :: v)[m]? = (y :: v)[m+1]? then 1 else 0 := by
    intro v hv
    have hl := mem_wordsOf.mp (mem_filter.mp hv).1
    refine card_image_le.trans ((card_ne_ne hq _ _).trans (Nat.add_le_add_left (le_of_eq ?_) 1))
    have h5 : m < (y :: v).length := by rw [List.length_cons]; omega
    have h6 : m + 1 < (y :: v).length := by rw [List.length_cons]; omega
    rw [getElem?_eq_some_getD h5 y, getElem?_eq_some_getD h6 y]
    simp only [Option.some.injEq]
  refine (sum_le_sum h4).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_ends, sum_const, smul_eq_mul, mul_one, ← F_single y (m+1)]
  rfl

omit [Inhabited β] in
theorem card_pairs (hq : Fintype.card β = 3) (x z : β) :
    (univ.filter fun a : β × β => a.2 ≠ x ∧ ¬ (x = z ∧ z = a.1) ∧ ¬ (z = a.1 ∧ a.1 = a.2)).card +
      (if x = z then 1 else 0) ≤ 5 := by
  have key : ∀ x z : Fin 3, (univ.filter fun a : Fin 3 × Fin 3 =>
      a.2 ≠ x ∧ ¬ (x = z ∧ z = a.1) ∧ ¬ (z = a.1 ∧ a.1 = a.2)).card +
      (if x = z then 1 else 0) ≤ 5 := by decide
  let e : β ≃ Fin 3 := Fintype.equivFinOfCardEq hq
  refine le_trans (Nat.add_le_add ?_ (le_of_eq ?_)) (key (e x) (e z))
  · refine card_le_card_of_injOn (Prod.map e e) (fun a ha => ?_)
      (e.injective.prodMap e.injective).injOn
    simpa using ha
  · simp only [e.injective.eq_iff]

/-- Period 3: the first period consists of the last letter of a good word and two more letters, and
the letter before it must not continue the period to the left. -/
theorem card_badWords_three_le (hc : MatchSeq c μ) (h1 : c 1 = 2) (h3 : c 3 = 4)
    (hq : Fintype.card β = 3) (y : β) (m : ℕ) :
    (badWords c y (m+6) 3).card + doubled c β m ≤ 5 * W c β (m+1) := by
  let A := (wordsOf β (m+1)).filter fun v => Good c (y :: v)
  let next : List β → Finset (List β) := fun v =>
    (univ.filter fun a : β × β => a.2 ≠ (y :: v).getD m y ∧
      ¬ ((y :: v).getD m y = (y :: v).getD (m+1) y ∧ (y :: v).getD (m+1) y = a.1) ∧
      ¬ ((y :: v).getD (m+1) y = a.1 ∧ a.1 = a.2)).image fun a => v ++ [a.1, a.2]
  have h4 : (badWords c y (m+6) 3).card ≤ (A.biUnion next).card := by
    refine card_le_card_of_injOn (List.take (m+3)) (fun u hu => ?_) (by
      have := take_injOn_badWords hc (m+6) y (p := 3) (by omega)
      rwa [show m + 6 + 1 - c 3 = m + 3 by omega] at this)
    obtain ⟨h4, h5, h6⟩ := badWords_facts hu
    obtain ⟨-, h7⟩ := good_take_of_mem (m := m+1) hu (by omega)
    have e4 := h5 (m+3) (by omega) (by omega)
    have e5 := h5 (m+4) (by omega) (by omega)
    have e6 := h5 (m+5) (by omega) (by omega)
    simp only [show m + 3 + 1 - 3 = m + 1 by omega, show m + 4 + 1 - 3 = m + 2 by omega,
      show m + 5 + 1 - 3 = m + 3 by omega] at e4 e5 e6
    have l1 : m + 1 < u.length := by omega
    have l2 : m + 2 < u.length := by omega
    have g2 : (y :: u)[m+2]? = some u[m+1] := by
      rw [List.getElem?_cons_succ, List.getElem?_eq_getElem l1]
    have g3 : (y :: u)[m+3]? = some u[m+2] := by
      rw [List.getElem?_cons_succ, List.getElem?_eq_getElem l2]
    have h9 : ∀ j ≤ m + 1, (y :: u)[j]? = some ((y :: u.take (m+1)).getD j y) := by
      intro j hj
      rw [← cons_take_getElem? hj]
      exact getElem?_eq_some_getD (by rw [List.length_cons, List.length_take]; omega) y
    have ht : u.take (m+3) = u.take (m+1) ++ [u[m+1], u[m+2]] :=
      calc _ = u.take (m+2) ++ [u[m+2]] := (List.take_append_getElem l2).symm
        _ = u.take (m+1) ++ [u[m+1]] ++ [u[m+2]] :=
            congrArg (· ++ [u[m+2]]) (List.take_append_getElem l1).symm
        _ = _ := List.append_assoc _ _ _
    have run : ∀ s ≤ m + 1, (y :: u)[s]? = (y :: u)[s+1]? → (y :: u)[s+1]? ≠ (y :: u)[s+2]? := by
      intro s hs r1 r2
      obtain ⟨i, hi, hne⟩ := h6 s 1 (by omega) (by omega)
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact hne r1
      · exact hne r2
    refine mem_coe.mpr (mem_biUnion.mpr ⟨u.take (m+1), mem_filter.mpr
      ⟨mem_wordsOf.mpr (by rw [List.length_take]; omega), h7⟩, mem_image.mpr
      ⟨(u[m+1], u[m+2]), mem_filter.mpr ⟨mem_univ _, fun h => ?_, ?_, ?_⟩, ht.symm⟩⟩)
    · obtain ⟨i, hi, hne⟩ := h6 m 3 (by omega) (by omega)
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact hne (by rw [Nat.add_zero, Nat.add_zero, h9 m (by omega), g3, ← h])
      · exact hne e4.symm
      · exact hne e5.symm
      · exact hne e6.symm
    · rintro ⟨r1, r2⟩
      exact run m (by omega) (by rw [h9 m (by omega), h9 (m+1) le_rfl, r1])
        (by rw [h9 (m+1) le_rfl, g2, r2])
    · rintro ⟨r1, r2⟩
      exact run (m+1) le_rfl (by rw [h9 (m+1) le_rfl, g2, r1])
        (g2.trans ((congrArg some r2).trans g3.symm))
  have h5 : ∀ v ∈ A, (next v).card + (if (y :: v)[m]? = (y :: v)[m+1]? then 1 else 0) ≤ 5 := by
    intro v hv
    have hl := mem_wordsOf.mp (mem_filter.mp hv).1
    refine le_trans (Nat.add_le_add card_image_le (le_of_eq ?_))
      (card_pairs hq ((y :: v).getD m y) ((y :: v).getD (m+1) y))
    have h5 : m < (y :: v).length := by rw [List.length_cons]; omega
    have h6 : m + 1 < (y :: v).length := by rw [List.length_cons]; omega
    rw [getElem?_eq_some_getD h5 y, getElem?_eq_some_getD h6 y]
    simp only [Option.some.injEq]
  have h6 := sum_le_sum h5
  rw [sum_add_distrib, sum_ends, sum_const, smul_eq_mul] at h6
  have h7 : A.card = W c β (m+1) := F_single y (m+1)
  have h8 := h4.trans card_biUnion_le
  rw [h7] at h6
  omega

/-! ## Growth -/

/-- Up to exponent `5/2`: a square of a letter is allowed, `ababa` is not. -/
structure LowSeq (c : ℕ → ℕ) : Prop where
  one : c 1 = 2
  two : c 2 = 3
  step : ∀ p, 1 ≤ p → c p + 1 ≤ c (p+1)

theorem LowSeq.matchSeq (hs : LowSeq c) : MatchSeq c 1 := ⟨le_rfl, hs.one.ge, hs.step⟩

/-- The recurrence for the counts, with all periods from 2 on in one sum. -/
theorem LowSeq.W_lower (hs : LowSeq c) (hq : Fintype.card β = 3) (k : ℕ) :
    3 * W c β (k+1) ≤ W c β (k+2) + doubled c β k +
      ∑ p ∈ (Icc 2 (k+2)).filter (fun p => p + c p ≤ k+3),
        (badWords c (default : β) (k+1) p).card := by
  have hc := hs.matchSeq
  have h1 := W_lower_of hc (k+1) (default : β) _ fun p _ _ => le_rfl
  rw [hq] at h1
  have h2 : (Icc 1 (k+1+1)).filter (fun p => p + c p ≤ k+1+2) ⊆
      insert 1 ((Icc 2 (k+2)).filter fun p => p + c p ≤ k+3) := by
    intro p hp
    obtain ⟨h3, h4⟩ := mem_filter.mp hp
    have := mem_Icc.mp h3
    rcases Nat.eq_or_lt_of_le this.1 with h5 | h5
    · exact mem_insert.mpr (Or.inl h5.symm)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_Icc.mpr (by omega), h4⟩))
  have h3 := h1.trans (Nat.add_le_add_left (sum_le_sum_of_subset h2) _)
  rw [sum_insert (by simp)] at h3
  have h4 := card_badWords_one_le hc hs.one (default : β) k
  change 3 * W c β (k+1) ≤ W c β (k+2) + _ at h3
  omega

/-- What the induction carries: growth, and the share of the words with a doubled first letter. -/
def GrowthAt (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] (k : ℕ) : Prop :=
  (W c β k : ℝ) ≤ 197/500 * W c β (k+1) ∧
    247/1000 * (W c β (k+1) : ℝ) ≤ doubled c β k ∧
    (1 ≤ k → (doubled c β k : ℝ) ≤ 117/400 * W c β (k+1))

theorem LowSeq.first (hs : LowSeq c) (hq : Fintype.card β = 3) :
    W c β 1 = 3 ∧ doubled c β 0 = 1 := by
  have hc := hs.matchSeq
  constructor
  · have h1 := W_le_pow (β := β) hc 1
    have h2 := PowerFree.W_lower (β := β) hc 0
    rw [filter_false_of_mem, sum_empty, W_zero hc, hq] at h2
    · rw [hq] at h1
      change 3 * 1 ≤ W c β 1 + 0 at h2
      omega
    · intro p hp
      have := hc.lt (mem_Icc.mp hp).1
      have := (mem_Icc.mp hp).1
      omega
  · unfold doubled
    rw [F_zero, ite_eq_left]
    rintro s p ⟨h1, h2, -⟩
    have := hc.lt h1
    simp only [List.length_cons, List.length_nil] at h2
    omega

/-- The powers of period at least 2 at the end of a word. -/
theorem LowSeq.sum_badWords_le (hs : LowSeq c) (hq : Fintype.card β = 3) (k : ℕ)
    (ih : ∀ j ≤ k, GrowthAt c β j) :
    (∑ p ∈ (Icc 2 (k+2)).filter (fun p => p + c p ≤ k+3),
      ((badWords c (default : β) (k+1) p).card : ℝ)) ≤ 1647/10000 * W c β (k+1) := by
  have hc := hs.matchSeq
  have hW : (0:ℝ) ≤ W c β (k+1) := by positivity
  have hr : ∀ i ≤ k + 1, (W c β (k+1-i) : ℝ) ≤ (197/500)^i * W c β (k+1) := fun i hi =>
    ratio_of_step (by norm_num) (fun j hj => (ih j (by omega)).1) hi
  have crude : ∀ p, 1 ≤ p → p + c p ≤ k+3 →
      ((badWords c (default : β) (k+1) p).card : ℝ) ≤ (197/500)^(c p - 1) * W c β (k+1) := by
    intro p h1 h2
    have h3 : ((badWords c (default : β) (k+1) p).card : ℝ) ≤ W c β (k+1+1-c p) := by
      exact_mod_cast card_badWords_le hc (k+1) (default : β) h1 (by omega)
    have := hc.lt h1
    have h4 := hr (c p - 1) (by omega)
    rw [show k + 1 - (c p - 1) = k + 1 + 1 - c p by omega] at h4
    exact h3.trans h4
  have h3 : c 2 + 1 ≤ c 3 := hs.step 2 (by omega)
  have h4 : c 3 + 1 ≤ c 4 := hs.step 3 (by omega)
  have two := hs.two
  let G : ℕ → ℝ := fun p =>
    if p + c p ≤ k+3 then ((badWords c (default : β) (k+1) p).card : ℝ) else 0
  have hG : ∀ p, 0 ≤ G p := fun p => by
    simp only [G]
    split <;> positivity
  let R := (Icc 4 (k+2)).filter fun p => p + c p ≤ k+3
  have hsub : (Icc 2 (k+2)).filter (fun p => p + c p ≤ k+3) ⊆ insert 2 (insert 3 R) := by
    intro p hp
    obtain ⟨h5, h6⟩ := mem_filter.mp hp
    have := mem_Icc.mp h5
    simp only [R, mem_insert, mem_filter, mem_Icc]
    omega
  have h5 : (∑ p ∈ (Icc 2 (k+2)).filter (fun p => p + c p ≤ k+3),
      ((badWords c (default : β) (k+1) p).card : ℝ)) ≤ G 2 + (G 3 + ∑ p ∈ R, G p) := by
    calc _ = ∑ p ∈ (Icc 2 (k+2)).filter (fun p => p + c p ≤ k+3), G p :=
          sum_congr rfl fun p hp => (ite_eq_left (mem_filter.mp hp).2).symm
      _ ≤ ∑ p ∈ insert 2 (insert 3 R), G p :=
          sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hG p
      _ = _ := by
          rw [sum_insert (by simp [R]), sum_insert (by simp [R])]
  refine h5.trans ?_
  have hR : k ≤ 5 → ∑ p ∈ R, G p = 0 := by
    intro hk
    refine sum_eq_zero fun p hp => ?_
    have h6 := mem_filter.mp hp
    have h7 := (mem_Icc.mp h6.1).1
    have := hc.add_sub_le (show 1 ≤ 3 by omega) (show 3 ≤ p by omega)
    omega
  have hR' : ∑ p ∈ R, G p ≤ (197/500)^4/(1 - 197/500) * W c β (k+1) := by
    calc _ ≤ ∑ p ∈ R, (197/500 : ℝ)^(c p - 1) * W c β (k+1) := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨h6, h7⟩ := mem_filter.mp hp
          have := (mem_Icc.mp h6).1
          simp only [G, ite_eq_left h7]
          exact crude p (by omega) h7
      _ = (∑ p ∈ R, (197/500 : ℝ)^(c p - 1)) * W c β (k+1) := by rw [sum_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (sum_pow_le (by norm_num) (by norm_num) R _ 4
            (fun a ha b hb h => ?_) fun p hp => ?_) hW
          · have ha' := (mem_Icc.mp (mem_filter.mp ha).1).1
            have hb' := (mem_Icc.mp (mem_filter.mp hb).1).1
            have := hc.lt (show 1 ≤ a by omega)
            have := hc.lt (show 1 ≤ b by omega)
            rcases Nat.lt_trichotomy a b with h6 | h6 | h6
            · have := hc.add_sub_le (show 1 ≤ a by omega) h6.le
              omega
            · exact h6
            · have := hc.add_sub_le (show 1 ≤ b by omega) h6.le
              omega
          · have := (mem_Icc.mp (mem_filter.mp hp).1).1
            have := hc.lt (show 1 ≤ p by omega)
            omega
  -- the short words
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have g2 : G 2 = 0 := ite_eq_right (by omega)
    have g3 : G 3 = 0 := ite_eq_right (by omega)
    rw [g2, g3, hR (by omega)]
    linarith
  rcases Nat.eq_or_lt_of_le hk with rfl | hk
  · have g2 : G 2 ≤ (197/500)^2 * W c β 3 := by
      have := crude 2 (by omega) (by omega)
      rw [two] at this
      simpa only [G, two, ite_eq_left (show 2 + 3 ≤ 2 + 3 from le_rfl)] using this
    have g3 : G 3 = 0 := ite_eq_right (by omega)
    rw [g3, hR (by omega)]
    norm_num at g2 hW ⊢
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k-3, by omega⟩
  have g2 : G 2 ≤ W c β (m+1) + doubled c β m := by
    simp only [G, two, ite_eq_left (show 2 + 3 ≤ m + 3 + 3 by omega)]
    exact_mod_cast card_badWords_two_le hc hs.one two hq (default : β) m
  have r1 := hr 3 (by omega)
  rw [show m + 3 + 1 - 3 = m + 1 by omega] at r1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have g3 : G 3 = 0 := ite_eq_right (by omega)
    obtain ⟨w1, d0⟩ := hs.first hq
    rw [Nat.zero_add] at g2 r1
    rw [d0, w1] at g2
    rw [w1] at r1
    rw [g3, hR (by omega)]
    push_cast at g2 r1 ⊢
    norm_num at g2 r1 ⊢
    linarith
  have d1 := (ih m (by omega)).2.2 hm
  have g3 : G 3 ≤ (if m = 1 then (197/500)^3 else 4753/1000 * (197/500)^5) * W c β (m+3+1) := by
    by_cases hf : 3 + c 3 ≤ m + 3 + 3
    swap
    · simp only [G, ite_eq_right hf]
      split <;> positivity
    have h6 := crude 3 (by omega) hf
    simp only [G, ite_eq_left hf]
    rcases Nat.eq_or_lt_of_le (show 4 ≤ c 3 by omega) with h7 | h7
    · rw [← h7] at h6 hf
      by_cases hm1 : m = 1
      · rw [ite_eq_left hm1]
        exact h6
      rw [ite_eq_right hm1]
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m-2, by omega⟩
      have h8 : ((badWords c (default : β) (n+6) 3).card : ℝ) + doubled c β n ≤
          5 * W c β (n+1) := by
        exact_mod_cast card_badWords_three_le hc hs.one h7.symm hq (default : β) n
      have h9 := (ih n (by omega)).2.1
      have h10 := hr 5 (by omega)
      rw [show n + 2 + 3 + 1 - 5 = n + 1 by omega] at h10
      change ((badWords c (default : β) (n+6) 3).card : ℝ) ≤ _
      linarith
    · refine h6.trans (mul_le_mul_of_nonneg_right ?_ hW)
      have h8 : (197/500 : ℝ)^(c 3 - 1) ≤ (197/500)^4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      refine h8.trans ?_
      split <;> norm_num
  by_cases hm1 : m = 1
  · rw [ite_eq_left hm1] at g3
    rw [hR (by omega)]
    norm_num at g3 r1 ⊢
    linarith
  · rw [ite_eq_right hm1] at g3
    norm_num at g3 r1 hR' ⊢
    linarith

theorem LowSeq.growth (hs : LowSeq c) (hq : Fintype.card β = 3) (k : ℕ) : GrowthAt c β k := by
  have hc := hs.matchSeq
  obtain ⟨w1, d0⟩ := hs.first hq
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨?_, ?_, fun h => absurd h (by omega)⟩
      · rw [W_zero hc, Nat.zero_add, w1]; norm_num
      · rw [Nat.zero_add, w1, d0]; norm_num
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    have hW : (0:ℝ) ≤ W c β (k+1) := by positivity
    have low : (3:ℝ) * W c β (k+1) ≤
        W c β (k+2) + doubled c β k + 1647/10000 * W c β (k+1) := by
      have h1 : (3:ℝ) * W c β (k+1) ≤ W c β (k+2) + doubled c β k +
          ∑ p ∈ (Icc 2 (k+2)).filter (fun p => p + c p ≤ k+3),
            ((badWords c (default : β) (k+1) p).card : ℝ) := by
        exact_mod_cast hs.W_lower hq k
      linarith [hs.sum_badWords_le hq k fun j hj => ih j (by omega)]
    have up : (W c β (k+2) : ℝ) + doubled c β k ≤ 3 * W c β (k+1) := by
      have := W_succ_add_doubled_le (β := β) hs.one k
      rw [hq] at this
      exact_mod_cast this
    have dup : (doubled c β (k+1) : ℝ) + doubled c β k ≤ W c β (k+1) := by
      exact_mod_cast doubled_succ_le (β := β) hs.one k
    have dlow := le_doubled_succ (β := β) (lam := 197/500) hc (by norm_num) (by norm_num) (k := k)
      (fun j hj => (ih j (by omega)).1) (by rw [hq]; norm_num)
    rw [hq] at dlow
    obtain ⟨i1, i2, i3⟩ := ih k (by omega)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have n1 : W c β 2 = 8 := by
        have h1 := W_succ_add_doubled_le (β := β) hs.one 0
        have h2 := hs.W_lower hq (β := β) 0
        rw [filter_false_of_mem, sum_empty] at h2
        · change W c β 2 + doubled c β 0 ≤ _ * W c β 1 at h1
          change 3 * W c β 1 ≤ W c β 2 + doubled c β 0 + 0 at h2
          rw [w1, d0, hq] at h1
          rw [w1, d0] at h2
          omega
        · intro p hp
          have := (mem_Icc.mp hp).1
          have := hc.lt (show 1 ≤ p by omega)
          omega
      rw [Nat.zero_add] at dup dlow
      rw [w1, d0] at dup dlow
      rw [W_zero hc] at dlow
      have n2 : doubled c β 1 = 2 := by
        have h1 : doubled c β 1 ≤ 2 := by
          have : (doubled c β 1 : ℝ) ≤ (2:ℕ) := by push_cast at dup ⊢; linarith
          exact_mod_cast this
        by_contra hn
        have h2 : (doubled c β 1 : ℝ) ≤ 1 := by exact_mod_cast (show doubled c β 1 ≤ 1 by omega)
        norm_num at dlow
        linarith
      refine ⟨?_, ?_, fun _ => ?_⟩
      · rw [Nat.zero_add, w1, n1]; norm_num
      · rw [Nat.zero_add, n1, n2]; norm_num
      · rw [Nat.zero_add, n1, n2]; norm_num
    have i3 := i3 hk
    norm_num at dlow
    refine ⟨?_, ?_, fun _ => ?_⟩
    · linarith
    · linarith
    · linarith

end PowerFree
