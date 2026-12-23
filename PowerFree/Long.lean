module

public import PowerFree.Exponents

@[expose] public section

/-!
# Gaps for long words

If `|S| + 1` divides `c (|S| + 1)`, the word that repeats `S o` ends where the next letter is `o`,
and there may be no other letter that can follow. Three further gaps help. `gap_return_twice` uses
the word `(o S o)^m`, with period `|S| + 2`. `gap_return_between` uses the words `(x o S o)^m` for
the letters `x` of `S`, with period `|S| + 3`. `gap_return_marked` applies if one of the last two
letters of `S` does not occur earlier.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (get_ne mid_mid mid_right mid_left)

variable {α β : Type} {c : ℕ → ℕ} {μ : ℕ}

/-! ## The word `S o o S o o …` -/

section Twice
variable {S p : List α} {o : α}
  (hp : ∀ i, S.length + 2 ≤ i → i < S.length + 2 + p.length →
    (S ++ o :: o :: p)[i]? = (S ++ o :: o :: p)[i-(S.length+2)]?)
include hp

omit hp in
theorem mid_second (S p : List α) (o : α) : (S ++ o :: o :: p)[S.length+1]? = some o := by
  simp

theorem letter_iff_twice (ho : o ∉ S) {i : ℕ} (hi : i < S.length + 2 + p.length) :
    (S ++ o :: o :: p)[i]? = some o ↔ (S.length + 2) ∣ i + 1 ∨ (S.length + 2) ∣ i + 2 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.lt_or_ge i S.length with h | h
    · rw [mid_left h]
      refine iff_of_false (get_ne ho _) fun hd => ?_
      rcases hd with hd | hd
      · have := Nat.le_of_dvd (by omega) hd
        omega
      · have := Nat.le_of_dvd (by omega) hd
        omega
    rcases Nat.lt_or_ge i (S.length+2) with h1 | h1
    · obtain rfl | rfl : i = S.length ∨ i = S.length + 1 := by omega
      · exact iff_of_true (mid_mid S _ o) (Or.inr (dvd_refl _))
      · exact iff_of_true (mid_second S p o) (Or.inl (dvd_refl _))
    · rw [hp i h1 hi, ih _ (by omega) (by omega)]
      conv_rhs => rw [show i + 1 = i - (S.length+2) + 1 + (S.length+2) by omega,
        show i + 2 = i - (S.length+2) + 2 + (S.length+2) by omega]
      rw [Nat.dvd_add_self_right, Nat.dvd_add_self_right]

theorem good_twice (hc : MatchSeq c μ) (hS : Good c S) (ho : o ∉ S) (hL : 1 ≤ S.length)
    (hpl : p.length + 2 = c (S.length+2)) : Good c (S ++ o :: o :: p) := by
  have hwl : (S ++ o :: o :: p).length = S.length + 2 + p.length := by simp; omega
  have hcQ := hc.lt (show 1 ≤ S.length + 2 by omega)
  have h0 : (S ++ o :: o :: p)[S.length+2]? ≠ some o := by
    rw [hp _ le_rfl (by omega), Nat.sub_self, mid_left (by omega)]
    exact get_ne ho _
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro P hP
    have hl := hP.2.1
    have hP0 := hP.1
    have hcP := hc.lt hP0
    rw [hwl] at hl
    rcases Nat.lt_or_ge s (S.length+2) with h1 | h1
    swap
    · refine ih (s-(S.length+2)) (by omega) P (hP.congr fun i hi => ?_)
      rw [hp (s+i) (by omega) (by omega)]
      congr 1; omega
    by_cases h2 : s + P + c P ≤ S.length
    · exact hS s P (hP.congr fun i hi => (mid_left (by omega)).symm)
    -- the period is shorter than `|S| + 2`
    have hshort : S.length ≤ s + P → P < S.length + 2 := by
      intro h
      by_contra hn
      have := hc.add_sub_le (show 1 ≤ S.length + 2 by omega) (Nat.le_of_not_lt hn)
      omega
    rcases Nat.lt_or_ge S.length s with h3 | h3
    · -- the power starts at the second `o`
      obtain rfl : s = S.length + 1 := by omega
      have h4 := hshort (by omega)
      have h5 := hP.2.2 0 (by omega)
      rw [Nat.add_zero, Nat.add_zero, mid_second] at h5
      have h6 := (letter_iff_twice hp ho (by omega)).mp h5.symm
      have h7 : P = S.length + 1 := by
        rcases h6 with h6 | h6
        · rw [show S.length + 1 + P + 1 = S.length + 2 + P by omega] at h6
          have := Nat.le_of_dvd hP0 ((Nat.dvd_add_right (dvd_refl _)).mp h6)
          omega
        · rw [show S.length + 1 + P + 2 = S.length + 2 + (P + 1) by omega] at h6
          have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_refl _)).mp h6)
          omega
      have h8 := hP.2.2 1 (by omega)
      rw [h7, hp (S.length + 1 + (S.length + 1) + 1) (by omega) (by omega),
        show S.length + 1 + (S.length + 1) + 1 - (S.length + 2) = S.length + 1 by omega,
        mid_second] at h8
      exact h0 h8
    · rcases hP.partner hcP.le (i := S.length) h3 (by omega) with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · have h6 := hshort (by omega)
        rw [mid_mid] at h5
        have h7 := (letter_iff_twice hp ho (by omega)).mp h5.symm
        have h8 : P = 1 := by
          rcases h7 with h7 | h7
          · rw [show S.length + P + 1 = S.length + 2 + (P - 1) by omega] at h7
            have := Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right (dvd_refl _)).mp h7) (by omega)
            omega
          · rw [show S.length + P + 2 = S.length + 2 + P by omega] at h7
            have := Nat.le_of_dvd hP0 ((Nat.dvd_add_right (dvd_refl _)).mp h7)
            omega
        subst h8
        obtain rfl : s = S.length := by omega
        have h9 := hP.2.2 1 (by omega)
        rw [mid_second] at h9
        exact h0 h9.symm
      · rw [mid_mid, mid_left (by omega)] at h5
        exact get_ne ho _ h5

theorem not_good_twice (ho : o ∉ S) (hpl : p.length + 2 = c (S.length+2))
    (hd : (S.length+2) ∣ c (S.length+2)) :
    ¬ Good c ([o] ++ (S ++ [o]) ++ (o :: p ++ [o])) := by
  intro hg
  have e : [o] ++ (S ++ [o]) ++ (o :: p ++ [o]) = o :: (S ++ o :: o :: p ++ [o]) := by simp
  rw [e] at hg
  have hwl : (S ++ o :: o :: p).length = S.length + 2 + p.length := by simp; omega
  refine hg 0 (S.length+2) ⟨by omega, ?_, fun i hi => ?_⟩
  · rw [List.length_cons, List.length_append, hwl, List.length_singleton]
    omega
  rw [show 0 + (S.length+2) + i = S.length + 1 + i + 1 by omega, List.getElem?_cons_succ]
  rcases i with _ | i
  · rw [Nat.add_zero, getElem?_concat_of_lt (by omega), mid_second]
    rfl
  · rw [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_append_left (i := i) (by omega)]
    rcases Nat.lt_or_ge (S.length + 1 + (i+1)) (S ++ o :: o :: p).length with h | h
    · rw [List.getElem?_append_left h, hp (S.length+1+(i+1)) (by omega) (by omega)]
      congr 1; omega
    · rw [show S.length + 1 + (i+1) = (S ++ o :: o :: p).length by omega,
        List.getElem?_concat_length, letter_iff_twice hp ho (by omega)]
      right
      rw [show i + 2 = c (S.length+2) by omega]
      exact hd

end Twice

/-! ## The word `S o x o S o x o …` -/

section Between
variable {S p : List α} {o x : α}
  (hp : ∀ i, S.length + 3 ≤ i → i < S.length + 3 + p.length →
    (S ++ o :: x :: o :: p)[i]? = (S ++ o :: x :: o :: p)[i-(S.length+3)]?)
include hp

theorem letter_iff_between (ho : o ∉ S) (hx : x ∈ S) {i : ℕ} (hi : i < S.length + 3 + p.length) :
    (S ++ o :: x :: o :: p)[i]? = some o ↔ (S.length + 3) ∣ i + 1 ∨ (S.length + 3) ∣ i + 3 := by
  have hxo : x ≠ o := by rintro rfl; exact ho hx
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.lt_or_ge i S.length with h | h
    · rw [mid_left h]
      refine iff_of_false (get_ne ho _) fun hd => ?_
      rcases hd with hd | hd
      · have := Nat.le_of_dvd (by omega) hd
        omega
      · have := Nat.le_of_dvd (by omega) hd
        omega
    rcases Nat.lt_or_ge i (S.length+3) with h1 | h1
    · obtain rfl | rfl | rfl : i = S.length ∨ i = S.length + 1 ∨ i = S.length + 2 := by omega
      · exact iff_of_true (mid_mid S _ o) (Or.inr (dvd_refl _))
      · refine iff_of_false (by simpa using hxo) fun hd => ?_
        rcases hd with hd | hd
        · have := Nat.le_of_dvd (by omega) hd
          omega
        · rw [show S.length + 1 + 3 = S.length + 3 + 1 by omega] at hd
          have := Nat.le_of_dvd one_pos ((Nat.dvd_add_right (dvd_refl _)).mp hd)
          omega
      · exact iff_of_true (by simp) (Or.inl (dvd_refl _))
    · rw [hp i h1 hi]
      refine (ih (i - (S.length+3)) (by omega) (by omega)).trans ?_
      conv_rhs => rw [show i + 1 = i - (S.length+3) + 1 + (S.length+3) by omega,
        show i + 3 = i - (S.length+3) + 3 + (S.length+3) by omega]
      rw [Nat.dvd_add_self_right, Nat.dvd_add_self_right]

theorem good_between (hc : MatchSeq c μ) (hS : Good c S) (ho : o ∉ S) (hx : x ∈ S)
    (hL : 2 ≤ S.length) (h4 : 4 ≤ c 2) (hpl : p.length + 2 = c (S.length+3)) :
    Good c (S ++ o :: x :: o :: p) := by
  have hwl : (S ++ o :: x :: o :: p).length = S.length + 3 + p.length := by simp; omega
  have hoi := fun {i : ℕ} (hi : i < S.length + 3 + p.length) => letter_iff_between hp ho hx hi
  -- the second letter of the second `S`
  have h0 : S.length + 4 < S.length + 3 + p.length →
      (S ++ o :: x :: o :: p)[S.length+4]? ≠ some o := by
    intro h
    rw [hp _ (by omega) h, show S.length + 4 - (S.length + 3) = 1 by omega, mid_left (by omega)]
    exact get_ne ho _
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro P hP
    have hl := hP.2.1
    have hP0 := hP.1
    have hcP := hc.lt hP0
    rw [hwl] at hl
    rcases Nat.lt_or_ge s (S.length+3) with h1 | h1
    swap
    · refine ih (s-(S.length+3)) (by omega) P (hP.congr fun i hi => ?_)
      rw [hp (s+i) (by omega) (by omega)]
      congr 1; omega
    by_cases h2 : s + P + c P ≤ S.length
    · exact hS s P (hP.congr fun i hi => (mid_left (by omega)).symm)
    have hshort : P < S.length + 3 := by
      by_contra hn
      have := hc.add_sub_le (show 1 ≤ S.length + 3 by omega) (Nat.le_of_not_lt hn)
      omega
    rcases Nat.lt_or_ge S.length s with h3 | h3
    · -- the power starts after the first `o`, and its period is `|S| + 1`
      have h5 : P = S.length + 1 := by
        rcases hP.partner hcP.le (i := S.length + 2) (by omega) (by omega) with
          ⟨h5, h6⟩ | ⟨h5, h6⟩
        · rw [(hoi (by omega)).mpr (Or.inl (dvd_refl _))] at h6
          rcases (hoi (by omega)).mp h6.symm with h7 | h7
          · rw [show S.length + 2 + P + 1 = S.length + 3 + P by omega] at h7
            have := Nat.le_of_dvd hP0 ((Nat.dvd_add_right (dvd_refl _)).mp h7)
            omega
          · rw [show S.length + 2 + P + 3 = S.length + 3 + (P + 2) by omega] at h7
            obtain ⟨t, ht⟩ := (Nat.dvd_add_right (dvd_refl _)).mp h7
            obtain rfl | rfl | h8 : t = 0 ∨ t = 1 ∨ 2 ≤ t := by omega
            · omega
            · omega
            · have := Nat.mul_le_mul_left (S.length+3) h8
              omega
        · obtain rfl : P = 1 := by omega
          rw [(hoi (by omega)).mpr (Or.inl (dvd_refl _))] at h6
          have h7 : (S ++ o :: x :: o :: p)[S.length + 2 - 1]? = some x := by simp
          rw [h7] at h6
          exact absurd (Option.some.inj h6) (by rintro rfl; exact ho hx)
      have h6 := hc.add_sub_le (show 1 ≤ 2 by omega) (show 2 ≤ S.length + 1 by omega)
      have h7 := hP.2.2 (S.length + 4 - s) (by rw [h5]; omega)
      rw [h5, show s + (S.length + 4 - s) = S.length + 4 by omega] at h7
      refine h0 (by omega) (h7.trans ((hoi (by rw [h5] at hl; omega)).mpr (Or.inl ?_)))
      rw [show s + (S.length + 1) + (S.length + 4 - s) + 1 = S.length + 3 + (S.length + 3) by omega]
      exact Nat.dvd_add (dvd_refl _) (dvd_refl _)
    · rcases hP.partner hcP.le (i := S.length) h3 (by omega) with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · rw [mid_mid] at h6
        have h7 : P = 2 := by
          rcases (hoi (by omega)).mp h6.symm with h7 | h7
          · obtain h8 | h8 : P = 1 ∨ 2 ≤ P := by omega
            · have := Nat.le_of_dvd (by omega) h7
              omega
            · rw [show S.length + P + 1 = S.length + 3 + (P - 2) by omega] at h7
              have := Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right (dvd_refl _)).mp h7) (by omega)
              omega
          · rw [show S.length + P + 3 = S.length + 3 + P by omega] at h7
            have := Nat.le_of_dvd hP0 ((Nat.dvd_add_right (dvd_refl _)).mp h7)
            omega
        subst h7
        rcases Nat.lt_or_ge (s+1) S.length with h8 | h8
        · have h9 := hP.2.2 (S.length - 2 - s) (by omega)
          rw [show s + 2 + (S.length - 2 - s) = S.length by omega, mid_mid,
            mid_left (by omega)] at h9
          exact get_ne ho _ h9
        · have h9 := hP.2.2 (S.length + 2 - s) (by omega)
          rw [show s + (S.length + 2 - s) = S.length + 2 by omega,
            show s + 2 + (S.length + 2 - s) = S.length + 4 by omega,
            (hoi (by omega)).mpr (Or.inl (dvd_refl _))] at h9
          exact h0 (by omega) h9.symm
      · rw [mid_mid, mid_left (by omega)] at h6
        exact get_ne ho _ h6

theorem not_good_between (ho : o ∉ S) (hx : x ∈ S) (hpl : p.length + 2 = c (S.length+3))
    (hd : (S.length+3) ∣ c (S.length+3) + 1) :
    ¬ Good c ([o] ++ (S ++ [o] ++ [x]) ++ (o :: p ++ [o])) := by
  intro hg
  have e : [o] ++ (S ++ [o] ++ [x]) ++ (o :: p ++ [o]) = o :: (S ++ o :: x :: o :: p ++ [o]) := by
    simp
  rw [e] at hg
  have hwl : (S ++ o :: x :: o :: p).length = S.length + 3 + p.length := by simp; omega
  refine hg 0 (S.length+3) ⟨by omega, ?_, fun i hi => ?_⟩
  · rw [List.length_cons, List.length_append, hwl, List.length_singleton]
    omega
  rw [show 0 + (S.length+3) + i = S.length + 2 + i + 1 by omega, List.getElem?_cons_succ]
  rcases i with _ | i
  · rw [Nat.add_zero, getElem?_concat_of_lt (by omega),
      (letter_iff_between hp ho hx (by omega)).mpr (Or.inl (dvd_refl _))]
    rfl
  · rw [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_append_left (i := i) (by omega)]
    rcases Nat.lt_or_ge (S.length + 2 + (i+1)) (S ++ o :: x :: o :: p).length with h | h
    · rw [List.getElem?_append_left h, hp (S.length+2+(i+1)) (by omega) (by omega)]
      congr 1; omega
    · rw [show S.length + 2 + (i+1) = (S ++ o :: x :: o :: p).length by omega,
        List.getElem?_concat_length, letter_iff_between hp ho hx (by omega)]
      right
      rw [show i + 3 = c (S.length+3) + 1 by omega]
      exact hd

end Between

variable [Fintype β] [Inhabited β] {lam φ κ ω : ℝ}

section Large
variable (hc : MatchSeq c μ) (hl : Rates c β μ lam φ κ ω)
include hc hl

/-- The letter `o` returns, and `|S| + 2` divides `c (|S| + 2)`. Period `|S| + 2` costs `lam`, and
every other visible period `P` at most `lam ^ l P`. -/
theorem gap_return_twice {S : List β} {o : β} (hS : Good c S) (ho : o ∉ S) (hL : 1 ≤ S.length)
    (hd : (S.length+2) ∣ c (S.length+2)) (l : ℕ → ℕ)
    (hlP : ∀ P, S.length + 1 ≤ P → P ≠ S.length + 2 → 1 ≤ l P ∧ l P + 1 ≤ c P ∧
      (2*(S.length+2) ≤ P → l P + c (S.length+2) + (S.length + 1) ≤ c P + P)) {K : ℝ}
    (hK : ∀ M : Finset ℕ, (∀ P ∈ M, S.length + 1 ≤ P) → ∑ P ∈ M, lam^(l P) ≤ K) {k : ℕ}
    (hk : c (S.length+2) ≤ k) :
    (F c (o :: S ++ [o]) k : ℝ) + (1 - κ - (lam + K)) * W c β (k - c (S.length+2)) ≤
      F c (S ++ [o]) k := by
  have hcQ := hc.lt (show 1 ≤ S.length + 2 by omega)
  obtain ⟨p, hpl, hp⟩ := exists_periodic (S ++ [o, o]) (Q := S.length+2) (by omega)
    (by simp) (c (S.length+2) - 2)
  have e : S ++ [o, o] ++ p = S ++ o :: o :: p := by simp
  rw [e, List.length_append, show [o, o].length = 2 from rfl, ← hpl] at hp
  have hpl : p.length + 2 = c (S.length+2) := by omega
  have h1 := F_drop (not_good_twice hp ho hpl hd) (k := k) (by simp; omega)
  rw [show (o :: p ++ [o]).length = c (S.length+2) by simpa using hpl,
    show S ++ [o] ++ (o :: p ++ [o]) = S ++ o :: o :: p ++ [o] by simp] at h1
  have h2 : (F c (o :: S ++ [o]) k : ℝ) + F c (S ++ o :: o :: p ++ [o]) (k - c (S.length+2)) ≤
      F c (S ++ [o]) k := by exact_mod_cast h1
  suffices h3 : (1 - κ - (lam + K)) * W c β (k - c (S.length+2)) ≤
      F c (S ++ o :: o :: p ++ [o]) (k - c (S.length+2)) by linarith
  have hw := good_twice hp hc hS ho hL hpl
  have hwl : (S ++ o :: o :: p).length = S.length + 2 + p.length := by simp; omega
  have hoi := fun {i : ℕ} (hi : i < S.length + 2 + p.length) => letter_iff_twice hp ho hi
  have hd' : (S.length+2) ∣ S.length + 2 + p.length + 2 := by
    rw [show S.length + 2 + p.length + 2 = S.length + 2 + (p.length + 2) by omega, hpl]
    exact Nat.dvd_add (dvd_refl _) hd
  -- the letter before the last `o` is a letter of `S`
  have hlast : (S ++ o :: o :: p)[S.length + 2 + p.length - 1]? ≠ some o := by
    rw [Ne, hoi (by omega)]
    rintro (h | h)
    · rw [show S.length + 2 + p.length + 2 = S.length + 2 + p.length - 1 + 1 + 2 by omega] at hd'
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right h).mp hd')
      omega
    · rw [show S.length + 2 + p.length + 2 = S.length + 2 + p.length - 1 + 2 + 1 by omega] at hd'
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right h).mp hd')
      omega
  let M := (range (S.length + 3 + p.length)).filter fun P =>
    S.length + 1 ≤ P ∧ P ≠ S.length + 2
  have hQM : S.length + 2 ∉ M := fun h => (mem_filter.mp h).2.2 rfl
  refine lower_snoc hc hl.toGrowthRate hw (insert (S.length+2) M)
    (fun P => if P = S.length + 2 then 1 else l P)
    (fun P d h1 h2 h3 h4 => ?_) ?_ _
  · rw [hwl] at h3 h4
    have a1 := h4 0 (by omega)
    rw [Nat.sub_zero, ← hwl, List.getElem?_concat_length, getElem?_concat_of_lt (by omega),
      hwl] at a1
    have a2 := (hoi (by omega)).mp a1.symm
    by_cases hPQ : P = S.length + 2
    · subst hPQ
      simp only [ite_true]
      exact ⟨mem_insert_self _ _, le_rfl, by omega⟩
    have a3 : S.length + 1 ≤ P ∧ (d ≤ 1 ∨ 2*(S.length+2) ≤ P) := by
      rcases a2 with a2 | a2
      · -- the partner is the second letter of some `o o`
        rw [show S.length + 2 + p.length + 2 = S.length + 2 + p.length - P + 1 + (P + 1) by omega]
          at hd'
        have a4 := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right a2).mp hd')
        have a5 : d ≤ 1 := by
          by_contra hn
          have b4 := h4 1 (by omega)
          rw [getElem?_concat_of_lt (by omega), getElem?_concat_of_lt (by omega)] at b4
          refine hlast (b4.trans ((hoi (by omega)).mpr (Or.inr ?_)))
          rwa [show S.length + 2 + p.length - 1 - P + 2 = S.length + 2 + p.length - P + 1 by omega]
        omega
      · rw [show S.length + 2 + p.length + 2 = S.length + 2 + p.length - P + 2 + P by omega]
          at hd'
        obtain ⟨t, ht⟩ := (Nat.dvd_add_right a2).mp hd'
        have a4 : 2 ≤ t := by
          by_contra hn
          obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
          · omega
          · omega
        have a5 := Nat.mul_le_mul_left (S.length+2) a4
        omega
    obtain ⟨b1, b2, b3⟩ := hlP P a3.1 hPQ
    rw [ite_eq_right hPQ]
    exact ⟨mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), a3.1, hPQ⟩), b1, by omega⟩
  · rw [sum_insert hQM, ite_eq_left rfl, pow_one,
      sum_congr rfl fun P hP => by rw [ite_eq_right (mem_filter.mp hP).2.2]]
    exact add_le_add le_rfl (hK M fun P hP => (mem_filter.mp hP).2.1)

/-- The count after `S o x o S o x o … S o`, where `|S| + 3` divides `c (|S| + 3) + 1`. -/
theorem lower_between {S p : List β} {o x : β} (hS : Good c S) (ho : o ∉ S) (hx : x ∈ S)
    (hL : 2 ≤ S.length) (h4 : 4 ≤ c 2) (hpl : p.length + 2 = c (S.length+3))
    (hp : ∀ i, S.length + 3 ≤ i → i < S.length + 3 + p.length →
      (S ++ o :: x :: o :: p)[i]? = (S ++ o :: x :: o :: p)[i-(S.length+3)]?)
    (hd : (S.length+3) ∣ c (S.length+3) + 1) (l : ℕ → ℕ)
    (hlP : ∀ P, S.length + 1 ≤ P → P ≠ S.length + 3 → 1 ≤ l P ∧ l P + 2 ≤ c P ∧
      (2*(S.length+3) ≤ P → l P + c (S.length+3) + (S.length + 2) ≤ c P + P)) {K : ℝ}
    (hK : ∀ M : Finset ℕ, (∀ P ∈ M, S.length + 1 ≤ P) → ∑ P ∈ M, lam^(l P) ≤ K) (k : ℕ) :
    (1 - κ - (lam + K)) * W c β k ≤ F c (S ++ o :: x :: o :: p ++ [o]) k := by
  have hw := good_between hp hc hS ho hx hL h4 hpl
  have hwl : (S ++ o :: x :: o :: p).length = S.length + 3 + p.length := by simp; omega
  have hoi := fun {i : ℕ} (hi : i < S.length + 3 + p.length) => letter_iff_between hp ho hx hi
  have hd' : (S.length+3) ∣ S.length + 3 + p.length + 3 := by
    rw [show S.length + 3 + p.length + 3 = S.length + 3 + (p.length + 2 + 1) by omega, hpl]
    exact Nat.dvd_add (dvd_refl _) hd
  -- the last letter but one of `S`
  have hlast : (S ++ o :: x :: o :: p)[S.length + 3 + p.length - 2]? ≠ some o := by
    rw [Ne, hoi (by omega)]
    rintro (h | h)
    · rw [show S.length + 3 + p.length + 3 = S.length + 3 + p.length - 2 + 1 + 4 by omega] at hd'
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right h).mp hd')
      omega
    · rw [show S.length + 3 + p.length + 3 = S.length + 3 + p.length - 2 + 3 + 2 by omega] at hd'
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right h).mp hd')
      omega
  let M := (range (S.length + 4 + p.length)).filter fun P =>
    S.length + 1 ≤ P ∧ P ≠ S.length + 3
  have hQM : S.length + 3 ∉ M := fun h => (mem_filter.mp h).2.2 rfl
  refine lower_snoc hc hl.toGrowthRate hw (insert (S.length+3) M)
    (fun P => if P = S.length + 3 then 1 else l P)
    (fun P d h1 h2 h3 h4 => ?_) ?_ _
  · rw [hwl] at h3 h4
    have a1 := h4 0 (by omega)
    rw [Nat.sub_zero, ← hwl, List.getElem?_concat_length, getElem?_concat_of_lt (by omega),
      hwl] at a1
    have a2 := (hoi (by omega)).mp a1.symm
    by_cases hPQ : P = S.length + 3
    · subst hPQ
      simp only [ite_true]
      exact ⟨mem_insert_self _ _, le_rfl, by omega⟩
    have a3 : S.length + 1 ≤ P ∧ (d ≤ 2 ∨ 2*(S.length+3) ≤ P) := by
      rcases a2 with a2 | a2
      · -- the partner is the second `o` of some `o x o`
        rw [show S.length + 3 + p.length + 3 = S.length + 3 + p.length - P + 1 + (P + 2) by omega]
          at hd'
        have a4 := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right a2).mp hd')
        have a5 : d ≤ 2 := by
          by_contra hn
          have b4 := h4 2 (by omega)
          rw [getElem?_concat_of_lt (by omega), getElem?_concat_of_lt (by omega)] at b4
          refine hlast (b4.trans ((hoi (by omega)).mpr (Or.inr ?_)))
          rwa [show S.length + 3 + p.length - 2 - P + 3 = S.length + 3 + p.length - P + 1 by omega]
        omega
      · rw [show S.length + 3 + p.length + 3 = S.length + 3 + p.length - P + 3 + P by omega]
          at hd'
        obtain ⟨t, ht⟩ := (Nat.dvd_add_right a2).mp hd'
        have a4 : 2 ≤ t := by
          by_contra hn
          obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
          · omega
          · omega
        have a5 := Nat.mul_le_mul_left (S.length+3) a4
        omega
    obtain ⟨b1, b2, b3⟩ := hlP P a3.1 hPQ
    rw [ite_eq_right hPQ]
    exact ⟨mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), a3.1, hPQ⟩), b1, by omega⟩
  · rw [sum_insert hQM, ite_eq_left rfl, pow_one,
      sum_congr rfl fun P hP => by rw [ite_eq_right (mem_filter.mp hP).2.2]]
    exact add_le_add le_rfl (hK M fun P hP => (mem_filter.mp hP).2.1)

/-- The letter `o` returns, and `|S| + 3` divides `c (|S| + 3) + 1`. Every letter `x` of `S` can
follow `S o`, and then `o S o x o S o …`. Period `|S| + 3` costs `lam`, and every other visible
period `P` at most `lam ^ l P`. -/
theorem gap_return_between {S : List β} {o : β} (hS : Good c S) (ho : o ∉ S) (hL : 2 ≤ S.length)
    (h4 : 4 ≤ c 2) (hd : (S.length+3) ∣ c (S.length+3) + 1) (l : ℕ → ℕ)
    (hlP : ∀ P, S.length + 1 ≤ P → P ≠ S.length + 3 → 1 ≤ l P ∧ l P + 2 ≤ c P ∧
      (2*(S.length+3) ≤ P → l P + c (S.length+3) + (S.length + 2) ≤ c P + P)) {K : ℝ}
    (hK : ∀ M : Finset ℕ, (∀ P ∈ M, S.length + 1 ≤ P) → ∑ P ∈ M, lam^(l P) ≤ K) {k : ℕ}
    (hk : c (S.length+3) + 1 ≤ k) :
    (F c (o :: S ++ [o]) k : ℝ) +
        S.toFinset.card * (1 - κ - (lam + K)) * W c β (k - (c (S.length+3) + 1)) ≤
      F c (S ++ [o]) k := by
  have hcQ := hc.lt (show 1 ≤ S.length + 3 by omega)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  rw [show k + 1 - (c (S.length+3) + 1) = k - c (S.length+3) by omega, F_succ, F_succ]
  obtain ⟨G, hG⟩ : ∃ G, G = (1 - κ - (lam + K)) * (W c β (k - c (S.length+3)) : ℝ) := ⟨_, rfl⟩
  have key : ∀ x : β, (F c (o :: S ++ [o] ++ [x]) k : ℝ) + (if x ∈ S.toFinset then G else 0) ≤
      F c (S ++ [o] ++ [x]) k := by
    intro x
    split_ifs with hx
    swap
    · rw [add_zero]
      exact_mod_cast F_append [o] (S ++ [o] ++ [x]) k
    rw [List.mem_toFinset] at hx
    obtain ⟨p, hpl, hp⟩ := exists_periodic (S ++ [o, x, o]) (Q := S.length+3) (by omega)
      (by simp) (c (S.length+3) - 2)
    have e : S ++ [o, x, o] ++ p = S ++ o :: x :: o :: p := by simp
    rw [e, List.length_append, show [o, x, o].length = 3 from rfl, ← hpl] at hp
    have hpl : p.length + 2 = c (S.length+3) := by omega
    have h1 := F_drop (not_good_between hp ho hx hpl hd) (k := k) (by simp; omega)
    rw [show (o :: p ++ [o]).length = c (S.length+3) by simpa using hpl,
      show S ++ [o] ++ [x] ++ (o :: p ++ [o]) = S ++ o :: x :: o :: p ++ [o] by simp] at h1
    have h2 : (F c (o :: S ++ [o] ++ [x]) k : ℝ) +
        F c (S ++ o :: x :: o :: p ++ [o]) (k - c (S.length+3)) ≤ F c (S ++ [o] ++ [x]) k := by
      exact_mod_cast h1
    have h3 := lower_between hc hl hS ho hx hL h4 hpl hp hd l hlP hK (k - c (S.length+3))
    linarith
  have h1 := sum_le_sum fun x (_ : x ∈ univ) => key x
  rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, hG, ← mul_assoc] at h1
  push_cast
  exact h1

/-- The letter `o` returns, and `S = T z E` with `z ∉ T` and `|E| ≤ 1`. Here `a` is a letter of
`T` that is not in `z E`. -/
theorem gap_return_marked (hr : ω + κ + (lam/(1-lam^2) + lam^3/(1-lam)) ≤ 1)
    {S T E : List β} {o z a : β} (hS : Good c S) (ho : o ∉ S)
    (hd : (S.length+1) ∣ c (S.length+1)) (hSz : S = T ++ z :: E) (hz : z ∉ T)
    (hE : E.length ≤ 1) (haT : a ∈ S) (haz : a ≠ z) (haE : a ∉ E) {k : ℕ}
    (hk : c (S.length+1) ≤ k) {f : ℝ} (hf : FeeLe c β ω (S.length+1) k f) :
    (F c (o :: S ++ [o]) k : ℝ) + f ≤ F c (S ++ [o]) k := by
  have hL : S.length = T.length + 1 + E.length := by simp [hSz]; omega
  have hao : o ≠ a := by rintro rfl; exact ho haT
  obtain ⟨p, hpl, hp, hw, hn⟩ := exists_return hc hS ho
  have hwl : (S ++ o :: p).length = S.length + 1 + p.length := by simp; omega
  rw [← hpl] at hd
  -- the last letters are those of `S`
  have hend : ∀ i, i < S.length + 1 + p.length → ∀ j, 1 ≤ j → j ≤ S.length →
      (S.length+1) ∣ i + 1 + j → (S ++ o :: p)[i]? = S[S.length - j]? := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro h1 j hj1 hj2 h2
      rcases Nat.lt_or_ge S.length i with h | h
      · rw [hp i (by omega) h1]
        refine ih _ (by omega) (by omega) j hj1 hj2 ?_
        rw [show i + 1 + j = i - (S.length+1) + 1 + j + (S.length+1) by omega] at h2
        exact Nat.dvd_add_self_right.mp h2
      · have h3 := Nat.le_of_dvd (by omega) h2
        rw [show i + 1 + j = S.length + 1 + (i + j - S.length) by omega] at h2
        have h4 := Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right (dvd_refl _)).mp h2) (by omega)
        rw [mid_left (by omega)]
        congr 1; omega
  have hend' : ∀ j, 1 ≤ j → j ≤ S.length →
      (S ++ o :: p)[S.length + 1 + p.length - j]? = S[S.length - j]? := by
    intro j h1 h2
    refine hend _ (by omega) j h1 h2 ?_
    rw [show S.length + 1 + p.length - j + 1 + j = S.length + 1 + (p.length + 1) by omega]
    exact Nat.dvd_add (dvd_refl _) hd
  -- `z E` has no letter `a`
  have hza : ∀ j, 1 ≤ j → j ≤ E.length + 1 → S[S.length - j]? ≠ some a := by
    intro j h1 h2
    rcases Nat.lt_or_ge E.length j with h | h
    · rw [show S.length - j = T.length by omega, hSz, mid_mid]
      exact fun h => haz (Option.some.inj h).symm
    · rw [show S.length - j = T.length + 1 + (E.length - j) by omega]
      conv_lhs => rw [hSz]
      rw [mid_right]
      exact get_ne haE _
  -- before an `a` there is never a copy of `z E`
  have hbefore : ∀ i, E.length + 1 ≤ i → i < S.length + 1 + p.length →
      (S ++ o :: p)[i]? = some a →
      ∃ j, 1 ≤ j ∧ j ≤ E.length + 1 ∧ (S ++ o :: p)[i-j]? ≠ S[S.length - j]? := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro h1 h2 h3
      rcases Nat.lt_trichotomy i S.length with h | h | h
      · have h4 : i < T.length := by
          by_contra hn
          refine hza (S.length - i) (by omega) (by omega) ?_
          rw [show S.length - (S.length - i) = i by omega, ← mid_left (R := o :: p) h]
          exact h3
        refine ⟨E.length + 1, by omega, le_rfl, ?_⟩
        rw [show S.length - (E.length+1) = T.length by omega, mid_left (by omega)]
        conv_lhs => rw [hSz]
        conv_rhs => rw [hSz]
        rw [mid_mid, mid_left (by omega)]
        exact get_ne hz _
      · rw [h, mid_mid] at h3
        exact absurd (Option.some.inj h3) hao
      · rcases Nat.lt_or_ge (S.length + 1 + E.length) i with h5 | h5
        · rw [hp i (by omega) h2] at h3
          obtain ⟨j, b1, b2, b3⟩ := ih _ (by omega) (by omega) (by omega) h3
          refine ⟨j, b1, b2, ?_⟩
          rwa [hp (i-j) (by omega) (by omega),
            show i - j - (S.length+1) = i - (S.length+1) - j by omega]
        · refine ⟨i - S.length, by omega, by omega, ?_⟩
          rw [show i - (i - S.length) = S.length by omega, mid_mid]
          exact (get_ne ho _).symm
  refine gap_of_visible hc hl hpl hw (hn a)
    ((range (S.length + 2 + p.length)).filter fun P => E.length + 2 ≤ P)
    (fun P => P - E.length) (fun P d ⟨h1, h2, h3, h4⟩ => ?_) _ (fun _ _ => Or.inl le_rfl) ?_
    hr hk hf
  · rw [hwl] at h3 h4
    have a1 := h4 0 (by omega)
    rw [Nat.sub_zero, ← hwl, List.getElem?_concat_length, getElem?_concat_of_lt (by omega),
      hwl] at a1
    have a2 : E.length + 2 ≤ P := by
      by_contra hn
      have := hend' P h1 (by omega)
      rw [← a1] at this
      exact hza P h1 (by omega) this.symm
    have a3 : d ≤ E.length + 1 := by
      by_contra hn
      obtain ⟨j, b1, b2, b3⟩ := hbefore (S.length + 1 + p.length - P) (by omega) (by omega)
        a1.symm
      have b4 := h4 j (by omega)
      rw [getElem?_concat_of_lt (by omega), getElem?_concat_of_lt (by omega),
        hend' j b1 (by omega),
        show S.length + 1 + p.length - j - P = S.length + 1 + p.length - P - j by omega] at b4
      exact b3 b4.symm
    have := hc.lt h1
    exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), a2⟩, by omega, by omega⟩
  · have h0 := hl.pos
    have h1 := hl.lt_one
    have h2 : lam^2 < 1 := pow_lt_one₀ h0.le h1 two_ne_zero
    have h3 : lam ≤ lam/(1-lam^2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_pos h0 3]
    have h4 : lam^2/(1-lam) = lam^2 + lam^3/(1-lam) := by
      have : 1 - lam ≠ 0 := by linarith
      field_simp
      ring
    refine (sum_pow_le h0.le h1 _ _ 2 (fun a ha b hb h => ?_) fun a ha => ?_).trans ?_
    · have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      omega
    · have := (mem_filter.mp ha).2
      omega
    · rw [h4]
      nlinarith

end Large

end PowerFree
