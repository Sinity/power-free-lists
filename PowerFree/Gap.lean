module

public import PowerFree.Growth

@[expose] public section

/-!
# Gaps: how much better a new letter is than an old one

`S` is a good word that does not contain `o`. After renaming, `F c (S ++ [o])` counts the
continuations after a new letter, and `F c (S ++ [y])` with `y ∈ S` or `F c (o :: S ++ [o])` those
after an old one. The gaps come from words `p` that may follow `S o` but complete a power after
the old letter. Such a `p` repeats the letters `Q` places earlier, for some `Q`, and its last letter
is changed. All facts about it are proved by going back `Q` places.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (wordsOf mem_wordsOf get_ne mid_mid mid_right mid_left suf suf_split)

variable {α β : Type} {c : ℕ → ℕ} {μ : ℕ}

/-! ## Periodic continuations -/

theorem getElem?_concat_of_lt {w : List α} {a : α} {i : ℕ} (hi : i < w.length) :
    (w ++ [a])[i]? = w[i]? :=
  List.getElem?_append_left hi

/-- A word can be continued by `n` letters with period `Q`. -/
theorem exists_periodic (h : List α) {Q : ℕ} (hQ : 0 < Q) (hQh : Q ≤ h.length) (n : ℕ) :
    ∃ p : List α, p.length = n ∧
      ∀ i, h.length ≤ i → i < h.length + n → (h ++ p)[i]? = (h ++ p)[i-Q]? := by
  induction n with
  | zero => exact ⟨[], rfl, fun i h1 h2 => by omega⟩
  | succ n ih =>
    obtain ⟨p, hp, h1⟩ := ih
    have hlen : (h ++ p).length = h.length + n := by rw [List.length_append, hp]
    have hlt : h.length + n - Q < (h ++ p).length := by omega
    refine ⟨p ++ [(h ++ p)[h.length + n - Q]], by simp [hp], fun i h2 h3 => ?_⟩
    rw [← List.append_assoc, List.getElem?_append_left (i := i - Q) (by omega)]
    rcases Nat.lt_or_ge i (h.length + n) with h4 | h4
    · rw [List.getElem?_append_left (by omega)]
      exact h1 i h2 h4
    · obtain rfl : i = h.length + n := by omega
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self,
        List.getElem?_eq_getElem hlt]
      rfl

section Periodic
variable {S p : List α} {o : α} {Q : ℕ}
  (hp : ∀ i, S.length + 1 ≤ i → i < S.length + 1 + p.length →
    (S ++ o :: p)[i]? = (S ++ o :: p)[i-Q]?)
include hp

/-- Fewer than `c Q` letters of period `Q` after `S o` complete no power. -/
theorem good_periodic (hc : MatchSeq c μ) (hS : Good c S) (ho : o ∉ S) (hQ : 1 ≤ Q)
    (hQS : Q ≤ S.length + 1) (hpl : p.length < c Q) : Good c (S ++ o :: p) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro P hP
    have hl := hP.2.1
    have hP0 := hP.1
    have hcP := hc.lt hP0
    rw [List.length_append, List.length_cons] at hl
    rcases Nat.lt_or_ge S.length s with h1 | h1
    · refine ih (s-Q) (by omega) P (hP.congr fun i hi => ?_)
      rw [hp (s+i) (by omega) (by omega)]
      congr 1; omega
    by_cases h2 : s + P + c P ≤ S.length
    · exact hS s P (hP.congr fun i hi => (mid_left (by omega)).symm)
    rcases hP.partner hcP.le (i := S.length) h1 (by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rcases Nat.lt_or_ge P Q with h5 | h5
      · rw [mid_mid, hp _ (by omega) (by omega), mid_left (by omega)] at h4
        exact get_ne ho _ h4.symm
      · have := hc.add_sub_le hQ h5
        omega
    · rw [mid_mid, mid_left (by omega)] at h4
      exact get_ne ho _ h4

/-- Among `Q` consecutive letters from the first `o` on there is an `o`. -/
theorem exists_letter (hQ : 1 ≤ Q) {t : ℕ} (h1 : S.length ≤ t)
    (h2 : t + Q ≤ S.length + 1 + p.length) :
    ∃ i, t ≤ i ∧ i < t + Q ∧ (S ++ o :: p)[i]? = some o := by
  induction t, h1 using Nat.le_induction with
  | base => exact ⟨S.length, le_rfl, by omega, mid_mid S p o⟩
  | succ t h1 ih =>
    obtain ⟨i, h3, h4, h5⟩ := ih (by omega)
    rcases Nat.lt_or_ge t i with h6 | h6
    · exact ⟨i, h6, by omega, h5⟩
    · obtain rfl : i = t := by omega
      refine ⟨i + Q, by omega, by omega, ?_⟩
      rw [hp _ (by omega) (by omega), Nat.add_sub_cancel]
      exact h5

/-- With period `|S| + 1` the letter `o` stands exactly at the places divisible by `|S| + 1`. -/
theorem letter_iff (ho : o ∉ S) (hQ : Q = S.length + 1) {i : ℕ}
    (hi : i < S.length + 1 + p.length) :
    (S ++ o :: p)[i]? = some o ↔ (S.length + 1) ∣ i + 1 := by
  subst hQ
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.lt_trichotomy i S.length with h | h | h
    · rw [mid_left h]
      refine iff_of_false (get_ne ho _) fun hd => ?_
      have := Nat.le_of_dvd (by omega) hd
      omega
    · subst h
      exact iff_of_true (mid_mid S p o) (dvd_refl _)
    · rw [hp i (by omega) hi, ih _ (by omega) (by omega)]
      conv_rhs => rw [show i + 1 = i - (S.length+1) + 1 + (S.length+1) by omega]
      exact Nat.dvd_add_self_right.symm

/-- After `o S o` the same letters complete a power of period `|S| + 1`. -/
theorem not_good_return_self (hQ : Q = S.length + 1) (hpl : p.length + 1 = c Q) :
    ¬ Good c (o :: (S ++ o :: p)) := by
  subst hQ
  intro hg
  refine hg 0 (S.length+1) ⟨by omega, ?_, fun i hi => ?_⟩
  · simp only [List.length_cons, List.length_append]
    omega
  · rcases i with _ | i
    · rw [show 0 + (S.length+1) + 0 = S.length + 1 by omega, List.getElem?_cons_succ, mid_mid]
      rfl
    · rw [show 0 + (S.length+1) + (i+1) = S.length + 1 + i + 1 by omega, Nat.zero_add,
        List.getElem?_cons_succ, List.getElem?_cons_succ,
        hp (S.length+1+i) (by omega) (by omega)]
      congr 1; omega

theorem not_good_return (hQ : Q = S.length + 1) (hpl : p.length + 1 = c Q) (a : α) :
    ¬ Good c ([o] ++ (S ++ [o]) ++ (p ++ [a])) := fun hg =>
  not_good_return_self hp hQ hpl (Good.left (y := [a]) (by simpa using hg))

end Periodic

/-- The word `p` that continues `S o` with period `|S| + 1`, one letter short of a power. After
`S o p` every letter may follow, but after `o S o p` none. -/
theorem exists_return (hc : MatchSeq c μ) {S : List α} {o : α} (hS : Good c S) (ho : o ∉ S) :
    ∃ p : List α, p.length + 1 = c (S.length+1) ∧
      (∀ i, S.length + 1 ≤ i → i < S.length + 1 + p.length →
        (S ++ o :: p)[i]? = (S ++ o :: p)[i-(S.length+1)]?) ∧
      Good c (S ++ o :: p) ∧ ∀ a, ¬ Good c ([o] ++ (S ++ [o]) ++ (p ++ [a])) := by
  have hcQ := hc.lt (show 1 ≤ S.length + 1 by omega)
  obtain ⟨p, hpl, hp⟩ := exists_periodic (S ++ [o]) (Q := S.length+1) (by omega)
    (by simp) (c (S.length+1) - 1)
  have e : S ++ [o] ++ p = S ++ o :: p := by simp
  rw [e, List.length_append, List.length_singleton, ← hpl] at hp
  exact ⟨p, by omega, hp, good_periodic hp hc hS ho (by omega) le_rfl (by omega),
    not_good_return hp rfl (by omega)⟩

/-- `d` letters at the end of `w a` repeat those `P` places earlier. -/
def Visible (w : List α) (a : α) (P d : ℕ) : Prop :=
  1 ≤ P ∧ 1 ≤ d ∧ P + d ≤ w.length + 1 ∧
    ∀ i < d, (w ++ [a])[w.length-i]? = (w ++ [a])[w.length-i-P]?

/-- If `|S| + 1` does not divide `c (|S| + 1)`, let `g` be the distance from the end of `S o p` to
its last `o`. After one more `o` the visible periods are `g`, and some `P ≥ g + |S| + 1`. -/
theorem visible_of_not_dvd {S p : List α} {o : α} (ho : o ∉ S)
    (hp : ∀ i, S.length + 1 ≤ i → i < S.length + 1 + p.length →
      (S ++ o :: p)[i]? = (S ++ o :: p)[i-(S.length+1)]?)
    (hpS : S.length ≤ p.length) (hd : ¬ (S.length+1) ∣ p.length + 1) :
    ∃ g, 1 ≤ g ∧ g ≤ S.length ∧ (S.length+1) ∣ p.length + 1 - g ∧
      ∀ P d, Visible (S ++ o :: p) o P d →
      d ≤ g ∧ (P = g ∨ g + S.length + 1 ≤ P) := by
  have hwl : (S ++ o :: p).length = S.length + 1 + p.length := by simp; omega
  have hoi := fun {i : ℕ} (hi : i < S.length + 1 + p.length) => letter_iff hp ho rfl hi
  obtain ⟨i, b1, b2, b3⟩ := exists_letter hp (t := p.length) (by omega) hpS (by omega)
  rw [hoi (by omega)] at b3
  have hne : i ≠ p.length := by
    rintro rfl
    exact hd b3
  obtain ⟨g, hg⟩ : ∃ g, g = S.length + 1 + p.length - i := ⟨_, rfl⟩
  have hgd : (S.length+1) ∣ p.length + 1 - g :=
    (Nat.dvd_add_right (dvd_refl (S.length+1))).mp
      (by rwa [show S.length + 1 + (p.length + 1 - g) = i + 1 by omega])
  refine ⟨g, by omega, by omega, hgd, fun P d ⟨h1, h2, h3, h4⟩ => ?_⟩
  rw [hwl] at h3 h4
  have a1 := h4 0 (by omega)
  rw [Nat.sub_zero, ← hwl, List.getElem?_concat_length, getElem?_concat_of_lt (by omega),
    hwl] at a1
  have a2 := (hoi (by omega)).mp a1.symm
  have a3 : d ≤ g := by
    by_contra hn
    have b4 := h4 g (by omega)
    rw [show S.length + 1 + p.length - g = i by omega, getElem?_concat_of_lt (by omega),
      getElem?_concat_of_lt (by omega), (hoi (by omega)).mpr b3] at b4
    have b5 := (hoi (by omega)).mp b4.symm
    rw [show S.length + 1 + p.length - P + 1 = i - P + 1 + g by omega] at a2
    have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right b5).mp a2)
    omega
  refine ⟨a3, ?_⟩
  by_cases hPg : P = g
  · exact Or.inl hPg
  right
  rcases Nat.lt_or_ge P g with h | h
  · rw [show S.length + 1 + p.length - P + 1 = i + 1 + (g - P) by omega] at a2
    have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right b3).mp a2)
    omega
  · rw [show i + 1 = S.length + 1 + p.length - P + 1 + (P - g) by omega] at b3
    have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right a2).mp b3)
    omega

/-- If `|S| + 1` divides `c (|S| + 1)` and `S = D b S'` with `b ∉ S'`, then after `S o p b` the
visible periods lie in the last copy of `S`, or reach beyond it by more than `|S'|`. -/
theorem visible_of_dvd {S D S' p : List α} {o b : α} (ho : o ∉ S)
    (hp : ∀ i, S.length + 1 ≤ i → i < S.length + 1 + p.length →
      (S ++ o :: p)[i]? = (S ++ o :: p)[i-(S.length+1)]?)
    (hd : (S.length+1) ∣ p.length + 1) (hSb : S = D ++ b :: S') (hb : b ∉ S') {P d : ℕ}
    (hv : Visible (S ++ o :: p) b P d) :
    (S'.length + 1 ≤ P ∧ P ≤ S.length ∧ d + P ≤ S.length + 1) ∨
      (S.length + 1 + (S'.length + 1) ≤ P ∧ d ≤ S.length) := by
  have hL : S.length = D.length + (S'.length + 1) := by simp [hSb]
  have hbo : o ≠ b := by rintro rfl; exact ho (by simp [hSb])
  have hwl : (S ++ o :: p).length = S.length + 1 + p.length := by simp; omega
  have hoi := fun {i : ℕ} (hi : i < S.length + 1 + p.length) => letter_iff hp ho rfl hi
  have hLp := Nat.le_of_dvd (by omega) hd
  obtain ⟨N, hN⟩ : ∃ N, N = S'.length + 1 := ⟨_, rfl⟩
  rw [← hN] at hL ⊢
  -- fewer than `N` places before an `o` there is no `b`
  have hnb : ∀ i, i < S.length + 1 + p.length → ∀ x < N, (S.length+1) ∣ i + 1 + x →
      (S ++ o :: p)[i]? ≠ some b := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro h1 x hx h2
      rcases Nat.lt_or_ge S.length i with h | h
      · rw [hp i (by omega) h1]
        refine ih _ (by omega) (by omega) x hx ?_
        rw [show i + 1 + x = i - (S.length+1) + 1 + x + (S.length+1) by omega] at h2
        exact Nat.dvd_add_self_right.mp h2
      · have h3 := Nat.le_of_dvd (by omega) h2
        rw [show i + 1 + x = S.length + 1 + (i + x - S.length) by omega] at h2
        have h4 := Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right (dvd_refl _)).mp h2) (by omega)
        rcases Nat.eq_or_lt_of_le h with h5 | h5
        · rw [h5, mid_mid]
          exact fun h => hbo (Option.some.inj h)
        · rw [mid_left h5, hSb, show i = D.length + 1 + (i - D.length - 1) by omega, mid_right]
          exact get_ne hb _
  have hT : (S ++ o :: p)[p.length]? = some o := (hoi (by omega)).mpr hd
  obtain ⟨h1, h2, h3, h4⟩ := hv
  rw [hwl] at h3 h4
  have a1 := h4 0 (by omega)
  rw [Nat.sub_zero, ← hwl, List.getElem?_concat_length, getElem?_concat_of_lt (by omega),
    hwl] at a1
  have a2 : N ≤ P := by
    by_contra hn
    refine hnb _ (by omega) P (by omega) ?_ a1.symm
    rw [show S.length + 1 + p.length - P + 1 + P = S.length + 1 + (p.length + 1) by omega]
    exact Nat.dvd_add (dvd_refl _) hd
  rcases Nat.lt_or_ge S.length P with hP | hP
  · right
    constructor
    · by_contra hn
      refine hnb _ (by omega) (P - (S.length+1)) (by omega) ?_ a1.symm
      rw [show S.length + 1 + p.length - P + 1 + (P - (S.length+1)) = p.length + 1 by omega]
      exact hd
    · by_contra hn
      -- one of the partners of the last `|S| + 1` letters is an `o`
      obtain ⟨r, hr⟩ : ∃ r, r = (S.length + 1 + p.length - P + 1) % (S.length+1) := ⟨_, rfl⟩
      have b1 : r < S.length + 1 := by rw [hr]; exact Nat.mod_lt _ (by omega)
      have b2 : (S.length+1) ∣ S.length + 1 + p.length - P + 1 -
          (S.length + 1 + p.length - P + 1) % (S.length+1) := Nat.dvd_sub_mod _
      rw [← hr, show S.length + 1 + p.length - P + 1 - r = S.length + 1 + p.length - r - P + 1
        by omega, ← hoi (by omega)] at b2
      have b4 := h4 r (by omega)
      rw [getElem?_concat_of_lt (i := S.length + 1 + p.length - r - P) (by omega), b2] at b4
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · rw [Nat.sub_zero, ← hwl, List.getElem?_concat_length] at b4
        exact hbo (Option.some.inj b4).symm
      · rw [getElem?_concat_of_lt (by omega), hoi (by omega)] at b4
        have b5 := Nat.dvd_add (dvd_refl (S.length+1)) hd
        rw [show S.length + 1 + (p.length + 1) = S.length + 1 + p.length - r + 1 + r by omega] at b5
        have := Nat.le_of_dvd hr0 ((Nat.dvd_add_right b4).mp b5)
        omega
  · refine Or.inl ⟨a2, hP, ?_⟩
    by_contra hn
    have b4 := h4 (S.length + 1 - P) (by omega)
    rw [show S.length + 1 + p.length - (S.length + 1 - P) = p.length + P by omega,
      Nat.add_sub_cancel, getElem?_concat_of_lt (by omega),
      getElem?_concat_of_lt (by omega), hT, hoi (by omega),
      show p.length + P + 1 = p.length + 1 + P by omega] at b4
    have := Nat.le_of_dvd h1 ((Nat.dvd_add_right hd).mp b4)
    omega

/-! ## A letter of `S` -/

variable [Fintype β] [Inhabited β] {lam φ κ ω : ℝ}

/-- The count after `S o p y`, where `S = B y R` and `p` continues with period `|R| + 1`. -/
theorem lower_exchange (hc : MatchSeq c μ) (hl : Rates c β μ lam φ κ ω)
    {B R p : List β} {y o : β} (hS : Good c (B ++ y :: R)) (hy : y ∉ R) (ho : o ∉ B ++ y :: R)
    (hpl : p.length + 1 = c (R.length+1))
    (hp : ∀ i, (B ++ y :: R).length + 1 ≤ i → i < (B ++ y :: R).length + 1 + p.length →
      ((B ++ y :: R) ++ o :: p)[i]? = ((B ++ y :: R) ++ o :: p)[i-(R.length+1)]?) (k : ℕ) :
    (1 - κ - lam^3/(1-lam)) * W c β k ≤
      F c ((B ++ y :: R) ++ o :: p ++ [y]) k := by
  set S := B ++ y :: R with hSdef
  have hL : S.length = B.length + 1 + R.length := by simp [hSdef]; omega
  have hcQ := hc.lt (show 1 ≤ R.length + 1 by omega)
  have hyo : o ≠ y := by rintro rfl; exact ho (by simp [hSdef])
  have hw := good_periodic hp hc hS ho (by omega) (by omega) (by omega)
  have hwl : (S ++ o :: p).length = S.length + 1 + p.length := by simp; omega
  -- the last `y` before the new one stands in `S`
  have hno : ∀ i, B.length < i → i < S.length + 1 + p.length → (S ++ o :: p)[i]? ≠ some y := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro h1 h2
      rcases Nat.lt_trichotomy i S.length with h | h | h
      · rw [mid_left h, hSdef, show i = B.length + 1 + (i - B.length - 1) by omega, mid_right]
        exact get_ne hy _
      · rw [h, mid_mid]
        exact fun h => hyo (Option.some.inj h)
      · rw [hp i (by omega) h2]
        exact ih _ (by omega) (by omega) (by omega)
  refine lower_snoc hc hl.toGrowthRate hw
    ((range (S.length + 2 + p.length)).filter fun P => R.length + 3 ≤ P)
    (fun P => P - R.length) (fun P d h1 h2 h3 h4 => ?_) ?_ k
  · rw [hwl] at h3 h4
    have a1 := h4 0 (by omega)
    rw [Nat.sub_zero, ← hwl, List.getElem?_concat_length, getElem?_concat_of_lt (by omega),
      hwl] at a1
    have a2 : S.length + 1 + p.length - P ≤ B.length := by
      by_contra hn
      exact hno _ (by omega) (by omega) a1.symm
    have a3 : d ≤ R.length + 1 := by
      by_contra hn
      obtain ⟨i, b1, b2, b3⟩ := exists_letter hp (t := S.length + 1 + p.length - (R.length+1))
        (by omega) (by omega) (by omega)
      have b4 := h4 (S.length + 1 + p.length - i) (by omega)
      rw [show S.length + 1 + p.length - (S.length + 1 + p.length - i) = i by omega,
        getElem?_concat_of_lt (by omega), getElem?_concat_of_lt (by omega), b3,
        mid_left (by omega)] at b4
      exact get_ne ho _ b4.symm
    have := hc.lt h1
    exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega, by omega⟩
  · refine sum_pow_le hl.pos.le hl.lt_one _ _ 3 (fun a ha b hb h => ?_) fun a ha => ?_
    · have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      omega
    · have := (mem_filter.mp ha).2
      omega

/-- Exchange `o` and `y` in the continuation: the words that begin with `p` are gained, and what is
lost costs together with the largest fee at `S` at most `crossing c β (|R| + 1) k`. -/
theorem exchange (hc : MatchSeq c μ) {B R p : List β} {y o : β} (hS : Good c (B ++ y :: R))
    (hy : y ∉ R) (ho : o ∉ B ++ y :: R) (hpl : p.length + 1 = c (R.length+1))
    (hp : ∀ i, (B ++ y :: R).length + 1 ≤ i → i < (B ++ y :: R).length + 1 + p.length →
      ((B ++ y :: R) ++ o :: p)[i]? = ((B ++ y :: R) ++ o :: p)[i-(R.length+1)]?) (k : ℕ) :
    (F c ((B ++ y :: R) ++ [y]) k : ℝ) +
      (if c (R.length+1) ≤ k then
        (F c ((B ++ y :: R) ++ o :: p) (k - c (R.length+1) + 1) : ℝ) else 0) +
      crossing c β ((B ++ y :: R).length+1) k ≤
      F c ((B ++ y :: R) ++ [o]) k + crossing c β (R.length+1) k := by
  set S := B ++ y :: R with hSdef
  have hL : S.length = B.length + 1 + R.length := by simp [hSdef]; omega
  have hcQ := hc.lt (show 1 ≤ R.length + 1 by omega)
  let σ : β ≃ β := Equiv.swap o y
  have hσo : σ o = y := Equiv.swap_apply_left _ _
  have hσy : σ y = o := Equiv.swap_apply_right _ _
  have hσR : R.map σ = R := by
    conv_rhs => rw [← List.map_id R]
    apply List.map_congr_left
    intro a ha
    exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact ho (by simp [hSdef, ha]))
      (by rintro rfl; exact hy ha)
  -- on places after the last `y` of `S` the two words correspond under the exchange
  have hcor : ∀ (u : List β) (i : ℕ), B.length < i →
      (S ++ o :: u.map σ)[i]? = ((S ++ y :: u)[i]?).map σ := by
    intro u i hi
    rcases Nat.lt_trichotomy i S.length with h | h | h
    · rw [mid_left h, mid_left h, hSdef, show i = B.length + 1 + (i - B.length - 1) by omega,
        mid_right]
      conv_lhs => rw [← hσR]
      rw [List.getElem?_map]
    · rw [h, mid_mid, mid_mid]
      simp [hσy]
    · rw [show i = S.length + 1 + (i - S.length - 1) by omega, mid_right, mid_right,
        List.getElem?_map]
  let P1 := ((wordsOf β k).filter fun v => Good c (S ++ [y] ++ v)).image (List.map σ)
  let P2 := (wordsOf β k).filter fun v => Good c (S ++ [o] ++ v)
  let G := if c (R.length+1) ≤ k then ((wordsOf β (k - c (R.length+1) + 1)).filter fun v =>
    Good c (S ++ o :: p ++ v)).image (fun v => p ++ v) else ∅
  let C := (wordsOf β k).filter fun v => Good c (o :: v) ∧
    ∃ s P, Power c ((S ++ [o]) ++ v) s P ∧ s + (R.length+1) + 1 ≤ (S ++ [o]).length ∧
      (S ++ [o]).length ≤ s + P
  have hP1 : P1.card = F c (S ++ [y]) k :=
    card_image_of_injective _ (List.map_injective_iff.mpr σ.injective)
  have hG : (G.card : ℝ) = if c (R.length+1) ≤ k then
      (F c (S ++ o :: p) (k - c (R.length+1) + 1) : ℝ) else 0 := by
    simp only [G]
    split
    · rw [card_image_of_injective _ (List.append_right_injective _)]; rfl
    · simp
  have hdis : Disjoint P1 G := by
    rw [disjoint_left]
    intro v hv hv'
    simp only [G] at hv'
    split at hv'
    swap
    · simp at hv'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    obtain ⟨u', -, he⟩ := mem_image.mp hv'
    have hgu := (mem_filter.mp hu).2
    have hul := mem_wordsOf.mp (mem_filter.mp hu).1
    have hSy : S ++ [y] ++ u = S ++ y :: u := by simp
    rw [hSy] at hgu
    have hv1 : ∀ i, i < S.length + 1 + p.length →
        (S ++ o :: u.map σ)[i]? = (S ++ o :: p)[i]? := by
      intro i hi
      have e : S ++ o :: u.map σ = (S ++ o :: p) ++ u' := by rw [← he]; simp
      rw [e]
      exact List.getElem?_append_left (by simp; omega)
    refine hgu B.length (R.length+1) ⟨by omega, ?_, fun i hi => ?_⟩
    · rw [List.length_append, List.length_cons, hul]
      omega
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [show B.length + (R.length+1) + 0 = S.length by omega, mid_mid, Nat.add_zero,
          mid_left (by omega), hSdef, mid_mid]
      · apply Option.map_injective σ.injective
        rw [← hcor u _ (by omega), ← hcor u _ (by omega), hv1 _ (by omega), hv1 _ (by omega),
          hp (B.length + (R.length+1) + i) (by omega) (by omega)]
        congr 1; omega
  have hsub : P1 ∪ G ⊆ P2 ∪ C := by
    intro v hv
    rw [mem_union] at hv ⊢
    rcases hv with hv | hv
    swap
    · left
      simp only [G] at hv
      split at hv
      swap
      · simp at hv
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      have h1 := mem_filter.mp hu
      have h2 := mem_wordsOf.mp h1.1
      refine mem_filter.mpr ⟨?_, by simpa using h1.2⟩
      rw [mem_wordsOf, List.length_append]
      omega
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    have hu1 := mem_filter.mp hu
    have hul := mem_wordsOf.mp hu1.1
    have hvl : (u.map σ).length = k := by simp [hul]
    by_cases hgv : Good c (S ++ [o] ++ u.map σ)
    · left; exact mem_filter.mpr ⟨mem_wordsOf.mpr hvl, hgv⟩
    right
    obtain ⟨s, P, hP⟩ := not_good hgv
    have hSo : S ++ [o] ++ u.map σ = S ++ o :: u.map σ := by simp
    have hSy : S ++ [y] ++ u = S ++ y :: u := by simp
    refine mem_filter.mpr ⟨mem_wordsOf.mpr hvl, ?_, s, P, hP, ?_⟩
    · have h1 : Good c (y :: u) := by
        have := hu1.2
        rw [hSy] at this
        exact this.right
      have h2 : o :: u.map σ = (y :: u).map σ := by simp [hσy]
      rw [h2, good_map (fun a _ b _ h => σ.injective h)]
      exact h1
    rw [hSo] at hP
    rw [hSy] at hu1
    have hl := hP.2.1
    have hP0 := hP.1
    have hcP := hc.lt hP0
    rw [List.length_append, List.length_cons, hvl] at hl
    rw [List.length_append, List.length_singleton]
    have hsB : s ≤ B.length := by
      by_contra hn
      refine hu1.2 s P ⟨hP0, by rw [List.length_append, List.length_cons, hul]; exact hl,
        fun i hi => ?_⟩
      apply Option.map_injective σ.injective
      rw [← hcor u _ (by omega), ← hcor u _ (by omega)]
      exact hP.2.2 i hi
    refine ⟨by omega, ?_⟩
    by_contra hn
    by_cases h1 : s + P + c P ≤ S.length
    · exact hS s P (hP.congr fun i hi => (mid_left (by omega)).symm)
    rcases hP.partner hcP.le (i := S.length) (by omega) (by omega) with ⟨h3, -⟩ | ⟨h3, h4⟩
    · omega
    · rw [mid_mid, mid_left (by omega)] at h4
      exact get_ne ho _ h4
  have hC := count_crossing_filter hc (fun x => x.1 + (R.length+1) + 1 ≤ S.length + 1)
    (S ++ [o]) o C (e := R.length+1) (k := k) (by simp) fun v hv => by
      obtain ⟨h1, h2, s, P, h3, h4, h5⟩ := mem_filter.mp hv
      rw [List.length_append, List.length_singleton] at h4
      exact ⟨mem_wordsOf.mp h1, h2, s, P, h3, by simpa using h4, h5, by
        simp only [List.length_append, List.length_singleton]
        omega⟩
  have hsplit := crossing_split (β := β) hc (show R.length + 1 ≤ S.length + 1 by omega) k
  have hN : P1.card + G.card ≤ P2.card + C.card := by
    rw [← card_union_of_disjoint hdis]
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hN' : (P1.card : ℝ) + G.card ≤ P2.card + C.card := by exact_mod_cast hN
  rw [hG, hP1] at hN'
  have hP2 : P2.card = F c (S ++ [o]) k := rfl
  rw [hP2] at hN'
  linarith

section Large
variable (hc : MatchSeq c μ) (hl : Rates c β μ lam φ κ ω)
include hc hl

/-- A new letter `o` is better than a letter `y` that stands `|R| + 1` places before it. -/
theorem gap_split {B R : List β} {y o : β} (hS : Good c (B ++ y :: R)) (hyR : y ∉ R)
    (ho : o ∉ B ++ y :: R) {k : ℕ} {f : ℝ} (hf : FeeLe c β (lam^μ * ω) (R.length+1) k f) :
    (F c ((B ++ y :: R) ++ [y]) k : ℝ) + f ≤ F c ((B ++ y :: R) ++ [o]) k := by
  have hL : (B ++ y :: R).length = B.length + 1 + R.length := by simp; omega
  have hcQ := hc.lt (show 1 ≤ R.length + 1 by omega)
  obtain ⟨p, hpl, hp⟩ := exists_periodic ((B ++ y :: R) ++ [o]) (Q := R.length+1) (by omega)
    (by rw [List.length_append, List.length_singleton]; omega) (c (R.length+1) - 1)
  have e : (B ++ y :: R) ++ [o] ++ p = (B ++ y :: R) ++ o :: p := by simp
  rw [e, List.length_append, List.length_singleton, ← hpl] at hp
  have h1 := exchange hc hS hyR ho (by omega) hp k
  have h9 := crossing_nonneg (c := c) (β := β) ((B ++ y :: R).length+1) k
  rcases Nat.lt_or_ge k (c (R.length+1)) with hk | hk
  · rw [ite_eq_right (by omega), crossing_eq_zero hc (by omega) hk.le] at h1
    have := hf.1 hk
    linarith
  · rw [ite_eq_left hk] at h1
    have h2 := lower_exchange hc hl hS hyR ho (by omega) hp (k - c (R.length+1))
    have h8 : (F c ((B ++ y :: R) ++ o :: p ++ [y]) (k - c (R.length+1)) : ℝ) ≤
        F c ((B ++ y :: R) ++ o :: p) (k - c (R.length+1) + 1) := by
      rw [F_succ]
      exact_mod_cast single_le_sum
        (f := fun a => F c ((B ++ y :: R) ++ o :: p ++ [a]) (k - c (R.length+1)))
        (fun _ _ => Nat.zero_le _) (mem_univ y)
    have h3 := hl.crossing_le _ _ (show 1 ≤ R.length+1 by omega) hk
    have h4 := hf.2 hk
    have h7 := mul_le_mul_of_nonneg_right hl.old_letter
      (Nat.cast_nonneg (α := ℝ) (W c β (k - c (R.length+1))))
    linarith

/-- A new letter `o` is better than a letter `y` of `S`, by more than any fee. -/
theorem gap_old {S : List β} {y o : β} (hS : Good c S) (ho : o ∉ S) (hy : y ∈ S) {k : ℕ} {f : ℝ}
    (hf : FeeLe c β ω (S.length+1) k f) :
    (F c (S ++ [y]) k : ℝ) + f ≤ F c (S ++ [o]) k := by
  obtain ⟨B, R, rfl, hyR⟩ := LargeLists.last_split hy
  have hL : (B ++ y :: R).length = B.length + 1 + R.length := by simp; omega
  have hstep := hc.step (R.length+1) (by omega)
  have hmono := hc.add_sub_le (show 1 ≤ R.length+1+1 by omega)
    (show R.length+1+1 ≤ (B ++ y :: R).length + 1 by omega)
  have h0 := hl.pos
  have hφ := hl.nonneg.trans hl.le
  refine gap_split hc hl hS hyR ho ⟨fun hk => hf.1 (by omega), fun hk => ?_⟩
  have hW : (0:ℝ) ≤ W c β (k - c (R.length+1)) := by positivity
  rcases Nat.lt_or_ge k (c ((B ++ y :: R).length+1)) with hk' | hk'
  · exact (hf.1 hk').trans (by positivity)
  · have h5 := hl.ratio (k := k - c (R.length+1))
      (i := c ((B ++ y :: R).length+1) - c (R.length+1)) (by omega)
    rw [show k - c (R.length+1) - (c ((B ++ y :: R).length+1) - c (R.length+1)) =
      k - c ((B ++ y :: R).length+1) by omega] at h5
    have h6 : lam^(c ((B ++ y :: R).length+1) - c (R.length+1)) ≤ lam^μ :=
      pow_le_pow_of_le_one h0.le hl.lt_one.le (by omega)
    calc _ ≤ _ := hf.2 hk'
      _ ≤ ω * (lam^μ * W c β (k - c (R.length+1))) :=
          mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_right h6 hW)) hφ
      _ = _ := by ring

theorem oldLe_of_rates : OldLe c β := by
  intro S y o hS ho hy k
  have h := gap_old hc hl hS ho hy (feeLe_zero (k := k) hl)
  rw [add_zero] at h
  exact_mod_cast h

/-- After a double letter there are at most as many words as after any other two letters. -/
theorem pairLe_inv : PairLe c β (1/Fintype.card β) := by
  intro k
  have h1 : ∀ a : β, F c [(default : β), default] k ≤ F c [default, a] k := by
    intro a
    by_cases ha : a = default
    · rw [ha]
    · have h := gap_old hc hl (S := [(default : β)]) (y := default) (o := a)
        (good_of_length hc (by simp)) (by simpa using ha) (by simp) (feeLe_zero (k := k) hl)
      simpa using h
  have h2 : W c β (k+1) = ∑ a : β, F c [default, a] k := by
    unfold W; rw [F_succ]; rfl
  have h3 : Fintype.card β * F c [(default : β), default] k ≤ W c β (k+1) := by
    rw [h2, ← card_univ, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun a _ => h1 a
  have h4 : (Fintype.card β : ℝ) * F c [(default : β), default] k ≤ W c β (k+1) := by
    exact_mod_cast h3
  have h5 : (0:ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h5]
  linarith

omit hc hl in
/-- **The common gap.** If `S o p` is good and `o S o p` is not, the good words that begin with `p`
are lost when `o` returns. A share of `1 - κ - K` of the words after `S o p` covers the fee. -/
theorem gap_of_lower {S p : List β} {o : β} (hp : ¬ Good c ([o] ++ (S ++ [o]) ++ p)) {k : ℕ}
    (hk : p.length ≤ k) {f K : ℝ} (hf : f ≤ ω * W c β (k - p.length)) (hK : ω + κ + K ≤ 1)
    (h : (1 - κ - K) * W c β (k - p.length) ≤ F c (S ++ [o] ++ p) (k - p.length)) :
    (F c (o :: S ++ [o]) k : ℝ) + f ≤ F c (S ++ [o]) k := by
  have h1 : (F c (o :: S ++ [o]) k : ℝ) + F c (S ++ [o] ++ p) (k - p.length) ≤
      F c (S ++ [o]) k := by exact_mod_cast F_drop hp hk
  have h2 := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) (W c β (k - p.length)))
  linarith

/-- The common gap with the bound of `lower_snoc_of`: every visible period `P` after `S o p a` costs
at most `x P`. -/
theorem gap_of_visible {S p : List β} {o a : β} (hpl : p.length + 1 = c (S.length+1))
    (hw : Good c (S ++ o :: p)) (hn : ¬ Good c ([o] ++ (S ++ [o]) ++ (p ++ [a])))
    (M : Finset ℕ) (l : ℕ → ℕ)
    (hM : ∀ P d, Visible (S ++ o :: p) a P d → P ∈ M ∧ 1 ≤ l P ∧ l P + d ≤ c P) (x : ℕ → ℝ)
    {k : ℕ} (hx : ∀ P ∈ M, lam^(l P) ≤ x P ∨
      l P = 1 ∧ LetterLe c (S ++ o :: p ++ [a]) P (x P) (k - c (S.length+1)))
    {K : ℝ} (hK : ∑ P ∈ M, x P ≤ K) (hr : ω + κ + K ≤ 1) (hk : c (S.length+1) ≤ k) {f : ℝ}
    (hf : FeeLe c β ω (S.length+1) k f) :
    (F c (o :: S ++ [o]) k : ℝ) + f ≤ F c (S ++ [o]) k := by
  have hpa : (p ++ [a]).length = c (S.length+1) := by simpa using hpl
  refine gap_of_lower hn (hpa.trans_le hk) (by rw [hpa]; exact hf.2 hk) hr ?_
  rw [hpa, show S ++ [o] ++ (p ++ [a]) = S ++ o :: p ++ [a] by simp]
  exact lower_snoc_of hc hl.toGrowthRate hw M l
    (fun P d h1 h2 h3 h4 => hM P d ⟨h1, h2, h3, h4⟩) x _ hx hK

/-- The letter `o` returns, and `|S| + 1` does not divide `c (|S| + 1)`. -/
theorem gap_return_of_not_dvd (hr : ω + κ + (lam/(1-lam^2) + lam^3/(1-lam)) ≤ 1)
    {S : List β} {o : β} (hS : Good c S) (ho : o ∉ S)
    (hL : 2 ≤ S.length) (hd : ¬ (S.length+1) ∣ c (S.length+1)) {k : ℕ}
    (hk : c (S.length+1) ≤ k) {f : ℝ} (hf : FeeLe c β ω (S.length+1) k f) :
    (F c (o :: S ++ [o]) k : ℝ) + f ≤ F c (S ++ [o]) k := by
  obtain ⟨p, hpl, hp, hw, hn⟩ := exists_return hc hS ho
  obtain ⟨g, hg1, hg2, -, hg⟩ := visible_of_not_dvd ho hp
    (by have := hc.lt (show 1 ≤ S.length + 1 by omega); omega) (by rwa [hpl])
  let M := (range (S.length + 2 + p.length)).filter fun P => g + S.length + 1 ≤ P
  have hgM : g ∉ M := fun h => by have := (mem_filter.mp h).2; omega
  refine gap_of_visible hc hl hpl hw (hn o) (insert g M) (fun P => if P = g then 1 else P + 1 - g)
    (fun P d hv => ?_) _ (fun _ _ => Or.inl le_rfl) ?_ hr hk hf
  · obtain ⟨a1, a2⟩ := hg P d hv
    obtain ⟨h1, h2, h3, -⟩ := hv
    simp only [List.length_append, List.length_cons] at h3
    have := hc.lt h1
    by_cases hPg : P = g
    · rw [ite_eq_left hPg]
      exact ⟨by rw [hPg]; exact mem_insert_self _ _, le_rfl, by omega⟩
    · rw [ite_eq_right hPg]
      exact ⟨mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩), by omega,
        by omega⟩
  · have h0 := hl.pos
    have h1 := hl.lt_one
    have h2 : lam^2 < 1 := pow_lt_one₀ h0.le h1 two_ne_zero
    have h3 : lam ≤ lam/(1-lam^2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_pos h0 3]
    have h4 : ∀ P ∈ M, P ≠ g := fun P hP h => hgM (h ▸ hP)
    rw [sum_insert hgM, ite_eq_left rfl, pow_one,
      sum_congr rfl fun P hP => by rw [ite_eq_right (h4 P hP)]]
    refine add_le_add h3 (sum_pow_le h0.le h1 M (fun P => P + 1 - g) 3 (fun a ha b hb h => ?_)
      fun a ha => ?_)
    · have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      omega
    · have := (mem_filter.mp ha).2
      omega

/-- The letter `o` returns, and `|S| + 1` divides `c (|S| + 1)`. Here `b` is the letter of `S`
whose last occurrence is oldest, and `D` is not too long. -/
theorem gap_return_of_dvd (hr : ω + κ + (lam/(1-lam^2) + lam^3/(1-lam)) ≤ 1)
    {S D S' : List β} {o b : β} (hS : Good c S) (ho : o ∉ S)
    (hd : (S.length+1) ∣ c (S.length+1)) (hSb : S = D ++ b :: S') (hb : b ∉ S')
    (hS' : 1 ≤ S'.length) (hD : D.length + 2 ≤ c (S'.length+1)) {k : ℕ}
    (hk : c (S.length+1) ≤ k) {f : ℝ} (hf : FeeLe c β ω (S.length+1) k f) :
    (F c (o :: S ++ [o]) k : ℝ) + f ≤ F c (S ++ [o]) k := by
  have hL : S.length = D.length + (S'.length + 1) := by simp [hSb]
  obtain ⟨p, hpl, hp, hw, hn⟩ := exists_return hc hS ho
  obtain ⟨N, hN⟩ : ∃ N, N = S'.length + 1 := ⟨_, rfl⟩
  let M := (range (S.length + 2 + p.length)).filter fun P => S.length + 1 + N ≤ P
  have hdis : Disjoint (Icc N S.length) M := by
    rw [disjoint_left]
    intro P h1 h2
    have := (mem_Icc.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  refine gap_of_visible hc hl hpl hw (hn b) (Icc N S.length ∪ M)
    (fun P => if P ≤ S.length then 1 + 2*(P-N) else P - S.length)
    (fun P d hv => ?_) _ (fun _ _ => Or.inl le_rfl) ?_ hr hk hf
  · have a1 := visible_of_dvd ho hp (by rwa [hpl]) hSb hb hv
    obtain ⟨h1, h2, h3, -⟩ := hv
    simp only [List.length_append, List.length_cons] at h3
    rw [← hN] at a1 hD
    rcases a1 with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
    · have := hc.add_sub_le (show 1 ≤ N by omega) a1
      rw [ite_eq_left a2]
      exact ⟨mem_union_left _ (mem_Icc.mpr ⟨a1, a2⟩), by omega, by omega⟩
    · have := hc.lt h1
      rw [ite_eq_right (by omega)]
      exact ⟨mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega), a1⟩), by omega,
        by omega⟩
  · have h0 := hl.pos
    have h1 := hl.lt_one
    have h2 : lam^2 < 1 := pow_lt_one₀ h0.le h1 two_ne_zero
    rw [sum_union hdis]
    refine add_le_add ?_ ?_
    · calc _ = ∑ P ∈ Icc N S.length, lam * (lam^2)^(P-N) := by
            refine sum_congr rfl fun P hP => ?_
            rw [ite_eq_left (mem_Icc.mp hP).2, pow_add, pow_one, pow_mul]
        _ = lam * ∑ P ∈ Icc N S.length, (lam^2)^(P-N) := by rw [mul_sum]
        _ ≤ lam * ((lam^2)^0/(1-lam^2)) := by
            apply mul_le_mul_of_nonneg_left _ h0.le
            refine sum_pow_le (by positivity) h2 _ (fun P => P-N) 0 (fun a ha b hb h => ?_)
              (by simp)
            have := (mem_Icc.mp ha).1
            have := (mem_Icc.mp hb).1
            omega
        _ = _ := by rw [pow_zero]; ring
    · calc _ = ∑ P ∈ M, lam^(P - S.length) := by
            refine sum_congr rfl fun P hP => ?_
            have := (mem_filter.mp hP).2
            rw [ite_eq_right (by omega)]
        _ ≤ _ := by
            refine sum_pow_le h0.le h1 M (fun P => P - S.length) 3 (fun a ha b hb h => ?_)
              fun a ha => ?_
            · have := (mem_filter.mp ha).2
              have := (mem_filter.mp hb).2
              omega
            · have := (mem_filter.mp ha).2
              omega

omit [Inhabited β] hc hl in
/-- The fee `f` is covered for every letter `b`, if it is covered for the letters of `S` and for the
letter `o` that returns. -/
theorem gap_all {G S : List β} {o : β} (ho : o ∉ S)
    (hcard : S.toFinset.card = Fintype.card β - 1) {k : ℕ} {f : ℝ}
    (hold : ∀ y ∈ S, (F c (S ++ [y]) k : ℝ) + f ≤ F c (S ++ [o]) k)
    (hret : (F c (o :: S ++ [o]) k : ℝ) + f ≤ F c (S ++ [o]) k) (b : β) :
    (F c (G ++ o :: S ++ [b]) k : ℝ) + f ≤ F c (S ++ [o]) k := by
  by_cases hbo : b = o
  · subst hbo
    have h1 : (F c (G ++ b :: S ++ [b]) k : ℝ) ≤ F c (b :: S ++ [b]) k := by
      rw [List.append_assoc]
      exact_mod_cast F_append G (b :: S ++ [b]) k
    linarith
  · have hbS : b ∈ S := by
      by_contra hbS
      have h1 : (insert b (insert o S.toFinset)).card = S.toFinset.card + 1 + 1 := by
        rw [card_insert_of_notMem (by simp [hbo, hbS]), card_insert_of_notMem (by simpa using ho)]
      have h2 := card_le_univ (insert b (insert o S.toFinset))
      omega
    have h1 : (F c (G ++ o :: S ++ [b]) k : ℝ) ≤ F c (S ++ [b]) k := by
      rw [show G ++ o :: S ++ [b] = (G ++ [o]) ++ (S ++ [b]) by simp]
      exact_mod_cast F_append (G ++ [o]) (S ++ [b]) k
    have h2 := hold b hbS
    linarith

end Large

end PowerFree
