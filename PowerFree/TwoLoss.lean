module

public import PowerFree.TwoWords

@[expose] public section

/-!
# Two letters: a lower bound after a history

`lossBound`: after a good history `h` with last letter `l` at most the share `loss`, and the share
of the periods from `Q` on, of the words after `l` is lost.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (wordsOf mem_wordsOf Forced)

variable {c c₀ : ℕ → ℕ} {K : ℕ}

theorem ext_mono {P n m : ℕ} (hnm : n ≤ m) (h : List (Fin 2)) : ext P n h <+: ext P m h := by
  induction n generalizing m h with
  | zero => exact List.nil_prefix
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m-1, by omega⟩
    rw [ext, ext, List.cons_prefix_cons]
    exact ⟨rfl, ih (by omega) _⟩

theorem ext_succ (P n : ℕ) (h : List (Fin 2)) : ∃ y, ext P (n+1) h = ext P n h ++ [y] := by
  obtain ⟨t, ht⟩ := ext_mono (P := P) (Nat.le_succ n) h
  have h1 := congrArg List.length ht
  rw [List.length_append, ext_length, ext_length] at h1
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (show t.length = 1 by omega)
  exact ⟨y, ht.symm⟩

theorem fin_two_ne : ∀ a y : Fin 2, a ≠ y → a = y + 1 := by decide

/-- If the first period of a power begins with the last two letters `a l` of the history, the next
letter of the period completes a power that begins with `l`. -/
theorem not_good_next {t : List (Fin 2)} {a l : Fin 2} {x : List (Fin 2)} {P : ℕ}
    (hP : P = x.length + 2) :
    ¬ Good c (l :: (x ++ ext P (c P + 1) (t ++ [a] ++ [l] ++ x))) := by
  intro hg
  set E := ext P (c P + 1) (t ++ [a] ++ [l] ++ x) with hE
  have hEl : E.length = c P + 1 := ext_length _ _ _
  refine hg 0 P ⟨by omega, by simp [hEl]; omega, fun i hi => ?_⟩
  have h1 := ext_getElem? (P := P) (n := c P + 1) (h := t ++ [a] ++ [l] ++ x) (by omega)
    (by simp; omega) (i+1) (by omega)
  rw [← hE] at h1
  have e : t ++ [a] ++ [l] ++ x ++ E = (t ++ [a]) ++ l :: (x ++ E) := by simp
  rw [e, List.getElem?_append_right (by simp; omega)] at h1
  have e2 : (l :: (x ++ E))[0+P+i]? = E[i+1]? := by
    rw [show 0 + P + i = (x.length + (i+1)) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega)]
    congr 1; omega
  rw [e2, h1]
  congr 1
  simp only [List.length_append, List.length_singleton]
  omega

/-- A power that a word completes with the history, at its first end. -/
theorem first_power {t : List (Fin 2)} {l : Fin 2} {v : List (Fin 2)}
    (hg : Good c (t ++ [l])) (h1 : Good c (l :: v)) (h2 : ¬ Good c (t ++ [l] ++ v)) :
    ∃ n s P, n ≤ v.length ∧ 1 ≤ n ∧ Power c (t ++ [l] ++ v) s P ∧
      s + P + c P = t.length + 1 + n ∧ s + 1 ≤ t.length ∧
      ∀ i < n, Good c (t ++ [l] ++ v.take i) := by
  have hex : ∃ n, ¬ Good c (t ++ [l] ++ v.take n) := ⟨v.length, by rwa [List.take_length]⟩
  obtain ⟨n, hn, hmin⟩ : ∃ n, ¬ Good c (t ++ [l] ++ v.take n) ∧
      ∀ i < n, Good c (t ++ [l] ++ v.take i) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.mp (Nat.find_min hex hi)⟩
  have hnv : n ≤ v.length := by
    by_contra h
    refine hn ?_
    have h3 := hmin v.length (by omega)
    rwa [List.take_length, ← List.take_of_length_le (show v.length ≤ n by omega)] at h3
  have hn1 : 1 ≤ n := by
    by_contra h
    have h0 : n = 0 := by omega
    exact hn (by simpa [h0] using hg)
  obtain ⟨s, P, hP⟩ := not_good hn
  have hl := hP.2.1
  rw [List.length_append, List.length_append, List.length_singleton, List.length_take,
    min_eq_left hnv] at hl
  have hPv : Power c (t ++ [l] ++ v) s P := by
    refine hP.congr fun i hi => ?_
    have e : t ++ [l] ++ v = (t ++ [l] ++ v.take n) ++ v.drop n := by
      rw [List.append_assoc _ (v.take n), List.take_append_drop]
    rw [e, List.getElem?_append_left]
    simp only [List.length_append, List.length_singleton, List.length_take, min_eq_left hnv]
    omega
  refine ⟨n, s, P, hnv, hn1, hPv, ?_, ?_, hmin⟩
  · by_contra hne
    refine hmin (n-1) (by omega) s P (hP.congr fun i hi => ?_)
    have e : t ++ [l] ++ v.take n = (t ++ [l] ++ v.take (n-1)) ++ (v.take n).drop (n-1) := by
      rw [List.append_assoc _ (v.take (n-1))]
      congr 1
      conv_lhs => rw [← List.take_append_drop (n-1) (v.take n)]
      rw [List.take_take, min_eq_left (by omega)]
    rw [e]
    refine (List.getElem?_append_left ?_).symm
    rw [List.length_append, List.length_append, List.length_singleton, List.length_take,
      min_eq_left (show n - 1 ≤ v.length by omega)]
    omega
  · by_contra hs
    refine h1 (s - t.length) P (hPv.congr fun i hi => ?_)
    rw [show t ++ [l] ++ v = t ++ (l :: v) by simp, List.getElem?_append_right (by omega)]
    congr 1; omega

/-- **The loss after a history.** `R` bounds the share of the powers whose first period contains the
last two letters of the history and has at least `Q` letters. -/
theorem lossBound (hK : Known c c₀ K) {T : Table} {k : ℕ} (hT : T.Valid c k) {Q R : ℕ}
    (hQ : 2 ≤ Q)
    (hR : (10:ℝ)^9 * firstFee c (Fin 2) (Q-2) 1 k ≤ R * W c (Fin 2) k)
    {t : List (Fin 2)} {l : Fin 2} (hg : Good c (t ++ [l])) :
    10^9 * W c (Fin 2) k ≤
      10^9 * F c (t ++ [l]) k + (loss T c₀ K Q (t ++ [l]) l + R) * W c (Fin 2) k := by
  have hc := hK.seq
  obtain ⟨h, hh⟩ : ∃ h, h = t ++ [l] := ⟨_, rfl⟩
  have hhl : h.length = t.length + 1 := by rw [hh]; simp
  rw [← hh]
  set w := W c (Fin 2) k with hw
  let S := (wordsOf (Fin 2) k).filter fun v => Good c (l :: v) ∧ ¬ Good c (h ++ v)
  have hWS : w ≤ F c h k + S.card := by
    rw [hw, ← F_single l k]
    unfold F
    rw [← card_filter_add_card_filter_not (fun v => Good c (h ++ v)), filter_filter,
      filter_filter]
    refine Nat.add_le_add (card_le_card fun v hv => ?_) (card_le_card fun v hv => ?_)
    · obtain ⟨h1, -, h2⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨h1, h2⟩
    · obtain ⟨h1, h2, h3⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨h1, by simpa using h2, h3⟩
  -- the three kinds of powers
  let far := S.filter fun v => ∃ s P, Power c (h ++ v) s P ∧ s + 1 + 1 ≤ h.length ∧
    h.length ≤ s + P ∧ Q ≤ P
  let pv : ℕ → List (Fin 2) := fun i => ext (i+1) (c₀ (i+1) - matches' h (i+1)) h
  let vis : ℕ → Finset (List (Fin 2)) := fun i => S.filter fun v => matches' h (i+1) ≠ 0 ∧
    pv i <+: v ∧ ∀ j < (pv i).length, Good c (h ++ (pv i).take j)
  let pf : ℕ → List (Fin 2) → List (Fin 2) := fun i x =>
    x ++ ext (i+2) (c₀ (i+2)) (h ++ x)
  let fst : ℕ → ℕ → List (Fin 2) → Finset (List (Fin 2)) := fun i m x => S.filter fun v =>
    i + 2 - m ≤ h.length ∧ pf i x <+: v ∧ (∀ j < (pf i x).length, Good c (h ++ (pf i x).take j)) ∧
      ∃ n, c (i+2) + m ≤ n ∧ n ≤ v.length ∧ x ++ ext (i+2) (c (i+2)) (h ++ x) <+: v
  have hcover : S ⊆ far ∪ ((range (h.length-1)).biUnion vis ∪
      (range (Q-2)).biUnion fun i => (range (i+1)).biUnion fun m =>
        (wordsOf (Fin 2) m).biUnion (fst i m)) := by
    intro v hv
    obtain ⟨hv1, hv2, hv3⟩ := mem_filter.mp hv
    have hvk := mem_wordsOf.mp hv1
    rw [hh] at hv3
    obtain ⟨n, s, P, n1, n2, n3, n4, n5, n6⟩ := first_power hg hv2 hv3
    rw [← hh] at n3 n6
    have hP0 := n3.1
    have hcP := hc.lt hP0
    have hlP := hK.le P hP0
    have hlet : ∀ j, s + P + j < h.length + n → s + P ≤ s + P + j → j < c P →
        (h ++ v)[s+P+j]? = (h ++ v)[s+j]? := fun j _ _ hj => (n3.2.2 j hj).symm
    -- prefixes of the shortest spoiled word
    have hpre : ∀ p : List (Fin 2), p <+: v → p.length ≤ n → ∀ j < p.length,
        Good c (h ++ p.take j) := by
      intro p hp hpn j hj
      have : p.take j = v.take j := by
        obtain ⟨r, rfl⟩ := hp
        rw [List.take_append_of_le_length (by omega)]
      rw [this]
      exact n6 j (by omega)
    rcases Nat.lt_or_ge (s+P) h.length with hsP | hsP
    · -- a visible period
      refine mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨P-1, mem_range.mpr (by omega),
        mem_filter.mpr ⟨hv, ?_⟩⟩))
      have hm : h.length - (s+P) ≤ matches' h P := by
        refine le_matches (by omega) fun i hi => ?_
        have h3 := n3.2.2 (h.length - 1 - i - (s+P)) (by omega)
        rw [show s + P + (h.length - 1 - i - (s+P)) = h.length - 1 - i by omega,
          show s + (h.length - 1 - i - (s+P)) = h.length - 1 - i - P by omega,
          List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)] at h3
        exact h3.symm
      have hpvP : pv (P-1) = ext P (c₀ P - matches' h P) h := by
        simp only [pv, show P - 1 + 1 = P by omega]
      have hp : ext P (n) h <+: v := by
        refine ext_prefix hP0 (by omega) n1 fun i hi => ?_
        have h3 := n3.2.2 (h.length + i - (s+P)) (by omega)
        have h4 : (h ++ v)[h.length + i]? = v[i]? := by
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        rw [show s + P + (h.length + i - (s+P)) = h.length + i by omega, h4] at h3
        rw [← h3]
        congr 1; omega
      have hp2 : pv (P-1) <+: v := by
        rw [hpvP]
        exact (ext_mono (by omega) h).trans hp
      refine ⟨by rw [show P - 1 + 1 = P by omega]; omega, hp2, hpre _ hp2 ?_⟩
      rw [hpvP, ext_length]
      omega
    rcases Nat.lt_or_ge P Q with hPQ | hPQ
    swap
    · exact mem_union_left _ (mem_filter.mpr ⟨hv, s, P, n3, by omega, hsP, hPQ⟩)
    -- the first period reaches the end of the history
    refine mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨P-2, mem_range.mpr (by omega),
      mem_biUnion.mpr ⟨s+P-h.length, mem_range.mpr (by omega), mem_biUnion.mpr
        ⟨v.take (s+P-h.length), mem_wordsOf.mpr (by rw [List.length_take]; omega),
          mem_filter.mpr ⟨hv, ?_⟩⟩⟩⟩))
    obtain ⟨m, hm⟩ : ∃ m, m = s + P - h.length := ⟨_, rfl⟩
    have hP2 : P - 2 + 2 = P := by omega
    simp only [pf, hP2]
    rw [← hm]
    have hxl : (v.take m).length = m := by rw [List.length_take]; omega
    have hfull : v.take m ++ ext P (c P) (h ++ v.take m) <+: v := by
      have h3 : ext P (c P) (h ++ v.take m) <+: v.drop m := by
        refine ext_prefix hP0 (by rw [List.length_append, hxl]; omega)
          (by rw [List.length_drop]; omega) fun i hi => ?_
        have h4 := n3.2.2 i hi
        have h5 : (h ++ v)[h.length + (m + i)]? = v[m+i]? := by
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        rw [show s + P + i = h.length + (m + i) by omega, h5] at h4
        rw [List.getElem?_drop, ← h4, List.append_assoc, List.take_append_drop, List.length_append,
          hxl]
        congr 1; omega
      obtain ⟨r, hr⟩ := h3
      exact ⟨r, by rw [List.append_assoc, hr, List.take_append_drop]⟩
    have hpre2 : v.take m ++ ext P (c₀ P) (h ++ v.take m) <+: v := by
      refine List.IsPrefix.trans ?_ hfull
      rw [List.prefix_append_right_inj]
      exact ext_mono hlP _
    refine ⟨by omega, hpre2, hpre _ hpre2 ?_, n, by omega, n1, hfull⟩
    rw [List.length_append, hxl, ext_length]
    omega
  have hfar : (10:ℝ)^9 * far.card ≤ R * w := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hR
    unfold firstFee
    refine count_crossing_filter hc (fun x => Q - 2 ≤ x.1 + x.2) h l far (by rw [hh]; simp)
      fun v hv => ?_
    obtain ⟨h1, s, P, h2, h3, h4, h5⟩ := mem_filter.mp hv
    obtain ⟨h6, h7, -⟩ := mem_filter.mp h1
    exact ⟨mem_wordsOf.mp h6, h7, s, P, h2, h3, h4, by simp only; omega⟩
  have hfar' : 10^9 * far.card ≤ R * w := by exact_mod_cast hfar
  have hSv : ∀ v ∈ S, v.length = k ∧ Good c (l :: v) := fun v hv =>
    ⟨mem_wordsOf.mp (mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
  have hvis : ∀ i ∈ range (h.length - 1), 10^9 * (vis i).card ≤
      (if matches' h (i+1) = 0 then 0 else share T c₀ K h l false (pv i)) * w := by
    intro i _
    split
    · rename_i h0
      have : vis i = ∅ := filter_eq_empty_iff.mpr fun v _ h1 => h1.1 h0
      rw [this]
      simp
    · refine card_share_le hK hT (vis i) (fun v hv => ?_) (by simp)
      obtain ⟨h1, -, h2, h3⟩ := mem_filter.mp hv
      exact ⟨(hSv v h1).1, (hSv v h1).2, h2, h3⟩
  have hfst : ∀ i ∈ range (Q - 2), ∀ m ∈ range (i+1), ∀ x ∈ wordsOf (Fin 2) m,
      10^9 * (fst i m x).card ≤ (if h.length < i + 2 - m then 0 else
        share T c₀ K h l (decide (m = i)) (pf i x)) * w := by
    intro i _ m hm x hx
    have hxm := mem_wordsOf.mp hx
    split
    · rename_i h0
      have : fst i m x = ∅ := filter_eq_empty_iff.mpr fun v _ h1 => by have := h1.1; omega
      rw [this]
      simp
    rename_i hhm
    refine card_share_le hK hT (fst i m x) (fun v hv => ?_) fun hmi => ?_
    · obtain ⟨h1, -, h2, h3, -⟩ := mem_filter.mp hv
      exact ⟨(hSv v h1).1, (hSv v h1).2, h2, h3⟩
    obtain rfl : m = i := of_decide_eq_true hmi
    obtain ⟨y, hy⟩ := ext_succ (m+2) (c₀ (m+2)) (h ++ x)
    have hpy : pf m x ++ [y] = x ++ ext (m+2) (c₀ (m+2) + 1) (h ++ x) := by
      rw [hy]
      simp [pf]
    have hpl : (pf m x).length = m + c₀ (m+2) := by
      simp only [pf, List.length_append, ext_length, hxm]
    have hle := hK.le (m+2) (by omega)
    rcases Nat.eq_or_lt_of_le hle with he | hlt
    · -- the next letter of the period is excluded
      refine ⟨y + 1, fun v hv hvp => ?_⟩
      obtain ⟨h1, -, ⟨r, rfl⟩, -⟩ := mem_filter.mp hv
      cases r with
      | nil => simp at hvp
      | cons a r =>
        have hay : a ≠ y := by
          rintro rfl
          have h2 := (hSv _ h1).2
          have e1 : l :: (pf m x ++ a :: r) = l :: (pf m x ++ [a]) ++ r := by simp
          rw [e1, hpy, he] at h2
          have h3 := h2.left
          obtain ⟨t', a', rfl⟩ : ∃ t' a', t = t' ++ [a'] := by
            rcases List.eq_nil_or_concat t with rfl | ⟨t', a', ht⟩
            · simp at hhl
              omega
            · exact ⟨t', a', by simpa using ht⟩
          rw [hh] at h3
          exact not_good_next (P := m+2) (by omega) h3
        have : a = y + 1 := fin_two_ne a y hay
        exact ⟨r, by simp [this]⟩
    · -- the period goes on
      refine ⟨y, fun v hv _ => ?_⟩
      obtain ⟨-, -, -, -, n, -, -, h2⟩ := mem_filter.mp hv
      rw [hpy]
      refine List.IsPrefix.trans ?_ h2
      rw [List.prefix_append_right_inj]
      exact ext_mono hlt _
  have hsum : 10^9 * S.card ≤ (loss T c₀ K Q h l + R) * w := by
    have h1 := (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_union_le _ _) _))
    have h2 : 10^9 * ((range (h.length-1)).biUnion vis).card ≤
        (∑ i ∈ range (h.length - 1), if matches' h (i+1) = 0 then 0 else
          share T c₀ K h l false (pv i)) * w := by
      rw [sum_mul]
      exact (Nat.mul_le_mul_left _ card_biUnion_le).trans (by
        rw [mul_sum]; exact sum_le_sum hvis)
    have h3 : 10^9 * ((range (Q-2)).biUnion fun i => (range (i+1)).biUnion fun m =>
          (wordsOf (Fin 2) m).biUnion (fst i m)).card ≤
        (∑ i ∈ range (Q - 2), ∑ m ∈ range (i+1), if h.length < i + 2 - m then 0 else
          sumWords m fun x => share T c₀ K h l (decide (m = i)) (pf i x)) * w := by
      rw [sum_mul]
      refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [sum_mul]
      refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun m hm => ?_
      refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
      rw [mul_sum]
      refine (sum_le_sum (hfst i hi m hm)).trans (le_of_eq ?_)
      rw [← sum_mul]
      split
      · simp
      · rw [sum_wordsOf]
    have h4 := Nat.mul_le_mul_left (10^9) h1
    rw [Nat.mul_add, Nat.mul_add] at h4
    refine (h4.trans (Nat.add_le_add hfar' (Nat.add_le_add h2 h3))).trans (le_of_eq ?_)
    exact (Nat.add_comm _ _).trans ((congrArg (· + R * w) (Nat.add_mul _ _ _)).symm.trans
      (Nat.add_mul _ _ _).symm)
  calc _ ≤ 10^9 * (F c h k + S.card) := Nat.mul_le_mul_left _ hWS
    _ = 10^9 * F c h k + 10^9 * S.card := Nat.mul_add _ _ _
    _ ≤ _ := Nat.add_le_add_left hsum _

end PowerFree
