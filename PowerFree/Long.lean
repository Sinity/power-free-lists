module

public import PowerFree.Exponents

@[expose] public section

/-!
# Gaps for long words

If `|S| + 1` divides `c (|S| + 1)`, the word that repeats `S o` ends where the next letter is `o`,
and there may be no other letter that can follow. Two further gaps help. `gap_return_twice` uses
the word `(o S o)^m`, with period `|S| + 2`. `gap_return_marked` applies if one of the last two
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

variable [Fintype β] [Inhabited β] {lam : ℝ}

section Large
variable (hc : MatchSeq c μ) (hl : Constants (Fintype.card β) μ lam)
include hc hl

/-- The letter `o` returns, and `|S| + 2` divides `c (|S| + 2)`. -/
theorem gap_return_twice {S : List β} {o : β} (hS : Good c S) (ho : o ∉ S) (hL : 2 ≤ S.length)
    (hd : (S.length+2) ∣ c (S.length+2)) {k : ℕ} (hk : c (S.length+2) ≤ k) :
    (F c (o :: S ++ [o]) k : ℝ) +
      (1 - lam^2 * feeRate (Fintype.card β) μ lam - (lam/(1-lam^2) + lam^3/(1-lam))) *
        W c β (k - c (S.length+2)) ≤ F c (S ++ [o]) k := by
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
  suffices h3 : (1 - lam^2 * feeRate (Fintype.card β) μ lam -
      (lam/(1-lam^2) + lam^3/(1-lam))) * W c β (k - c (S.length+2)) ≤
      F c (S ++ o :: o :: p ++ [o]) (k - c (S.length+2)) by linarith
  have hw := good_twice hp hc hS ho (by omega) hpl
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
  let M := (range (S.length + 3 + p.length)).filter fun P => 3 ≤ P ∧ P ≠ S.length + 2
  have hQM : S.length + 2 ∉ M := fun h => (mem_filter.mp h).2.2 rfl
  refine lower_snoc hc hl hw (insert (S.length+2) M) (fun P => if P = S.length + 2 then 1 else P)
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
    have hcP := hc.lt h1
    have a3 : 3 ≤ P ∧ P + d ≤ c P := by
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
        have a6 := hc.add_sub_le (show 1 ≤ S.length + 2 by omega) (show S.length + 2 ≤ P by omega)
        omega
    rw [ite_eq_right hPQ]
    exact ⟨mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), a3.1, hPQ⟩), h1, a3.2⟩
  · have h0 := hl.pos
    have h1 := hl.lt_one
    have h2 : lam^2 < 1 := pow_lt_one₀ h0.le h1 two_ne_zero
    have h3 : lam ≤ lam/(1-lam^2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_pos h0 3]
    rw [sum_insert hQM, ite_eq_left rfl, pow_one,
      sum_congr rfl fun P hP => by rw [ite_eq_right (mem_filter.mp hP).2.2]]
    exact add_le_add h3 (sum_pow_le h0.le h1 M (fun P => P) 3 (fun _ _ _ _ h => h)
      fun a ha => (mem_filter.mp ha).2.1)

/-- The letter `o` returns, and `S = T z E` with `z ∉ T` and `|E| ≤ 1`. Here `a` is a letter of
`T` that is not in `z E`. -/
theorem gap_return_marked {S T E : List β} {o z a : β} (hS : Good c S) (ho : o ∉ S)
    (hd : (S.length+1) ∣ c (S.length+1)) (hSz : S = T ++ z :: E) (hz : z ∉ T)
    (hE : E.length ≤ 1) (haT : a ∈ S) (haz : a ≠ z) (haE : a ∉ E) {k : ℕ}
    (hk : c (S.length+1) ≤ k) {f : ℝ} (hf : FeeLe c β μ lam (S.length+1) k f) :
    (F c (o :: S ++ [o]) k : ℝ) + f ≤ F c (S ++ [o]) k := by
  have hL : S.length = T.length + 1 + E.length := by simp [hSz]; omega
  have hao : o ≠ a := by rintro rfl; exact ho haT
  have hcQ := hc.lt (show 1 ≤ S.length + 1 by omega)
  obtain ⟨p, hpl, hp⟩ := exists_periodic (S ++ [o]) (Q := S.length+1) (by omega)
    (by simp) (c (S.length+1) - 1)
  have e : S ++ [o] ++ p = S ++ o :: p := by simp
  rw [e, List.length_append, List.length_singleton, ← hpl] at hp
  have hpl : p.length + 1 = c (S.length+1) := by omega
  refine gap_of_lower hl hp hpl hk hf (a := a) ?_
  have hw := good_periodic hp hc hS ho (by omega) le_rfl (by omega)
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
  refine lower_snoc hc hl hw
    ((range (S.length + 2 + p.length)).filter fun P => E.length + 2 ≤ P)
    (fun P => P - E.length) (fun P d h1 h2 h3 h4 => ?_) ?_ _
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
