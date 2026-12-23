module

public import PowerFree.ThreeOld

@[expose] public section

/-!
# The letter that returns, for three letters and exponents up to `5/2`

Let `N = |S| + 1` and `c N = N + 1 + i`. The case `i = 0` is in `ThreeGap`. For `i ≥ 2` the gap
comes from the words after `S o p o`, where the last `o` has only two partners
(`LowSeq.gap_return_two`). For `i = 1` the word `S o p` is `S o S o a` with the first letter `a` of
`S`, and two of the three letters after it are allowed (`LowSeq.gap_return_one`). Then a single
letter is given up at once, and the periods that force it cost nothing more (`LowSeq.lower_cover`).

`LowSeq.fee_le` bounds the fee of the first payer if the shortest periods belong to a second one.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (Forced wordsOf mem_wordsOf get_ne mid_mid mid_left)

variable {β : Type} [Fintype β] [Inhabited β] {c : ℕ → ℕ}

/-! ## Fees -/

/-- The fee for the pairs with `a + i ≥ m`, if `c` grows by `j` more than the number of steps for
all pairs with `a + i ≥ s`. The sets `D` and `E` stand for the pairs with `a + i < m` and with
`m ≤ a + i < s`. -/
theorem LowSeq.fee_le (hs : LowSeq c) (hq : Fintype.card β = 3) {e k m s j : ℕ} (he : 1 ≤ e)
    (hk : c e ≤ k) (hj : ∀ n, s ≤ n → c e + (1 + n) + j ≤ c (e+1+n)) (D E : Finset (ℕ × ℕ))
    (hD : ∀ x ∈ D, x.1 + x.2 < m) (hE : ∀ x : ℕ × ℕ, m ≤ x.1 + x.2 → x.1 + x.2 < s → x ∈ E)
    {a b : ℝ} (ha : a ≤ ∑ x ∈ D, pairWeight c β x) (hb : ∑ x ∈ E, pairWeight c β x ≤ b) :
    ∑ x ∈ (crossingPairs c e k).filter (fun x => m ≤ x.1 + x.2),
        (W c β x.2 : ℝ) * W c β (k - (x.2 + c (e+1+x.1+x.2))) ≤
      197/500 * ((197/500)^j * (29744/10000 - a) + (1 - (197/500)^j) * b) * W c β (k - c e) := by
  set M := (crossingPairs c e k).filter fun x => m ≤ x.1 + x.2 with hM
  have hW : (0:ℝ) ≤ W c β (k - c e) := by positivity
  have hz : (0:ℝ) ≤ 1 - (197/500)^j := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have h1 : ∑ x ∈ M, pairWeight c β x ≤ 29744/10000 - a := by
    have h := hs.sum_pairs_le (β := β) hq (M ∪ D)
    rw [sum_union (disjoint_left.mpr fun x hx hx' => by
      have := (mem_filter.mp hx).2
      have := hD x hx'
      omega)] at h
    linarith
  have h2 : ∑ x ∈ M.filter (fun x => x.1 + x.2 < s), pairWeight c β x ≤ b :=
    (sum_le_sum_of_subset_of_nonneg (fun x hx => hE x (mem_filter.mp (mem_filter.mp hx).1).2
      (mem_filter.mp hx).2) fun x _ _ => pairWeight_nonneg x).trans hb
  have h3 : ∀ x ∈ M, (W c β x.2 : ℝ) * W c β (k - (x.2 + c (e+1+x.1+x.2))) ≤
      197/500 * ((197/500)^j * pairWeight c β x +
        (if x.1 + x.2 < s then (1 - (197/500)^j) * pairWeight c β x else 0)) *
          W c β (k - c e) := by
    intro x hx
    have hx' := (mem_filter.mp hx).1
    split_ifs with h
    · refine (hs.term_le hq hk hx' (s := 0) ?_).trans_eq (by rw [pow_zero]; ring)
      have := hs.matchSeq.add_sub_le he (show e ≤ e + 1 + x.1 + x.2 by omega)
      omega
    · refine (hs.term_le hq hk hx' (s := j) ?_).trans_eq (by ring)
      have := hj (x.1 + x.2) (by omega)
      rw [show e + 1 + (x.1 + x.2) = e + 1 + x.1 + x.2 by omega] at this
      omega
  calc _ ≤ _ := sum_le_sum h3
    _ = 197/500 * ((197/500)^j * ∑ x ∈ M, pairWeight c β x + (1 - (197/500)^j) *
          ∑ x ∈ M.filter (fun x => x.1 + x.2 < s), pairWeight c β x) * W c β (k - c e) := by
        rw [← sum_mul, ← mul_sum, sum_add_distrib, ← mul_sum, ← sum_filter, ← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 hz)) (by norm_num)) hW

/-! ## Lower bounds that give up one letter -/

/-- Give up the words that begin with the letter `x`, which stands before the last letter of the
history. Then powers of period 2 need not be counted, nor any other visible period that forces
`x`. -/
theorem LowSeq.lower_cover (hs : LowSeq c) (hq : Fintype.card β = 3) {u : ℕ}
    (hu : ∀ p, 4 ≤ p → p + 1 + u ≤ c p) {t : List β} {y x : β} (hg : Good c (t ++ [y]))
    (hx : t[t.length-1]? = some x) {k : ℕ} {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ n, k = n + 1 → (F c [y, x] n : ℝ) ≤ a * W c β k) (M : Finset ℕ) (l : ℕ → ℕ)
    (hM : ∀ P d, 1 ≤ P → 1 ≤ d → P + d ≤ t.length + 1 →
      (∀ i < d, (t ++ [y])[t.length-i]? = (t ++ [y])[t.length-i-P]?) →
      (t ++ [y])[t.length+1-P]? ≠ some x → P ∈ M ∧ l P + d ≤ c P)
    {K : ℝ} (hK : ∑ P ∈ M, (197/500)^(l P) ≤ K) :
    (1 - a - longRate 0 u u - K) * W c β k ≤ F c (t ++ [y]) k := by
  have hc := hs.matchSeq
  have ht : t.length - 1 < t.length := (List.getElem?_eq_some_iff.mp hx).1
  have hl : (t ++ [y]).length = t.length + 1 := by simp
  obtain ⟨A, hA⟩ : ∃ A : List β → Prop, ∀ v, A v ↔ v[0]? = some x := ⟨_, fun _ => Iff.rfl⟩
  refine F_lower_of hc (hs.growthRate hq) hg A M l
    (fun P d h1 h2 h3 h4 h5 => ?_) (fun P => (197/500)^(l P)) (fun _ _ => Or.inl le_rfl) ?_
    (fun S hS => ?_) hK
  · rw [hl] at h3
    simp only [hl, Nat.add_sub_cancel] at h4
    by_cases h6 : (t ++ [y])[t.length+1-P]? = some x
    · refine Or.inr fun v hv => ?_
      have h7 := hv 0 le_rfl (by omega)
      rw [hl, Nat.add_zero, List.getElem?_append_left (by omega), h6] at h7
      exact (hA v).mpr h7
    · exact Or.inl (hM P d h1 h2 h3 h4 h6)
  · rcases k with _ | n
    · rw [filter_false_of_mem, card_empty, Nat.cast_zero]
      · positivity
      · rintro v hv ⟨-, h⟩
        rw [hA, List.length_eq_zero_iff.mp (mem_wordsOf.mp hv)] at h
        simp at h
    · have form : ∀ v : List β, v[0]? = some x → v = x :: v.tail := by
        rintro (_ | ⟨b, v⟩) h
        · simp at h
        · rw [← Option.some.inj h]
          rfl
      refine le_trans (Nat.cast_le.mpr ?_) (ha n rfl)
      refine card_le_card_of_injOn List.tail (fun v hv => ?_) fun v hv w hw he => ?_
      · obtain ⟨h1, h2, h3⟩ := mem_filter.mp hv
        rw [form v ((hA v).mp h3)] at h2
        exact mem_filter.mpr
          ⟨mem_wordsOf.mpr (by rw [List.length_tail, mem_wordsOf.mp h1]; rfl), h2⟩
      · exact ((form v ((hA v).mp (mem_filter.mp hv).2.2)).trans (congrArg (x :: ·) he)).trans
          (form w ((hA w).mp (mem_filter.mp hw).2.2)).symm
  · have h3 := hc.add_sub_le le_rfl (show 1 ≤ 3 by omega)
    rw [hs.one] at h3
    refine hs.card_long_le hq (Nat.zero_le u) le_rfl (by omega) hu (fun p hp => hu p (by omega))
      (t := t) (y := y) fun v hv => ?_
    obtain ⟨g1, g2, g3, g4⟩ := hS v hv
    refine ⟨g1, g2, fun ⟨hP, _⟩ => g3 ((hA v).mpr ?_), g4⟩
    have h4 := hP.2.2 0 (by rw [hs.two]; omega)
    rw [show t.length - 1 + 2 + 0 = (t ++ [y]).length + 0 by omega, getElem?_append_length_add,
      Nat.add_zero, List.append_assoc, List.getElem?_append_left ht, hx] at h4
    exact h4.symm

/-- The visible periods from `n` on, with at most two matches each. -/
theorem sum_visible_le (hc : MatchSeq c 1) {n u : ℕ} (hn : 1 ≤ n) (M : Finset ℕ)
    (hM : ∀ P ∈ M, n ≤ P) (hu : ∀ p, n ≤ p → p + 1 + u ≤ c p) :
    ∑ P ∈ M, (197/500 : ℝ)^(c P - 2) ≤ (197/500)^(n+u-1)/(1 - 197/500) := by
  refine sum_pow_le (by norm_num) (by norm_num) M (fun P => c P - 2) _ (fun a ha b hb h => ?_)
    fun a ha => ?_
  · have h1 := hM a ha
    have h2 := hM b hb
    have h3 := hu a h1
    have h4 := hu b h2
    rcases Nat.lt_trichotomy a b with h' | h' | h'
    · have := hc.add_sub_le (show 1 ≤ a by omega) h'.le
      omega
    · exact h'
    · have := hc.add_sub_le (show 1 ≤ b by omega) h'.le
      omega
  · have h1 := hM a ha
    have h2 := hu a h1
    omega

/-! ## The gap if `c N ≥ N + 3` -/

theorem LowSeq.gap_return_two (hs : LowSeq c) (hq : Fintype.card β = 3) {S : List β} {o : β}
    (hS : Good c S) (ho : o ∉ S) {i : ℕ} (hN : c (S.length+1) = S.length + 2 + i) (hi : 2 ≤ i)
    (hiS : i + 1 ≤ S.length) (hL : 4 ≤ S.length) {k : ℕ} (hk : c (S.length+1) ≤ k) {K : ℝ}
    (hK : K = 753/2000 ∨ K = (197/500)^2 ∧ ∀ p, 3 ≤ p → p + 2 ≤ c p) :
    (F c (o :: S ++ [o]) k : ℝ) + (83/100 - K) * W c β (k - c (S.length+1)) ≤
      F c (S ++ [o]) k := by
  have hc := hs.matchSeq
  obtain ⟨p, hpl, hp, hw, -⟩ := exists_return hc hS ho
  have hnd : ∀ m, 1 ≤ m → m < S.length + 1 → ¬ (S.length+1) ∣ S.length + 1 + m := by
    intro m h1 h2 h
    have := Nat.le_of_dvd h1 ((Nat.dvd_add_right (dvd_refl (S.length+1))).mp h)
    omega
  obtain ⟨g, hg1, hg2, hg3, hg⟩ := visible_of_not_dvd ho hp (by omega) (by
    rw [show p.length + 1 = S.length + 1 + (i+1) by omega]
    exact hnd _ (by omega) (by omega))
  obtain rfl : g = i + 1 := by
    rcases Nat.lt_trichotomy g (i+1) with h | h | h
    · rw [show p.length + 1 - g = S.length + 1 + (i+1-g) by omega] at hg3
      exact absurd hg3 (hnd _ (by omega) (by omega))
    · exact h
    · have := Nat.le_of_dvd (by omega) hg3
      omega
  let M := (range (S.length + 2 + p.length)).filter fun P => i + 1 + S.length + 1 ≤ P
  have hgM : i + 1 ∉ M := fun h => by have := (mem_filter.mp h).2; omega
  have hcg := hc.lt (show 1 ≤ i + 1 by omega)
  have h1 := lower_snoc_of hc (hs.growthRate hq) hw (a := o) (insert (i+1) M)
    (fun P => if P = i + 1 then c P - P else P - i) (fun P d h1 h2 h3 h4 => ?_)
    (fun P => if P = i + 1 then K else (197/500)^(P - i)) (k - c (S.length+1)) (fun P _ => ?_)
    (K := K + (197/500)^6/(1 - 197/500)) ?_
  · have h2 : (F c (o :: S ++ [o]) k : ℝ) + F c (S ++ o :: p) (k - c (S.length+1) + 1) ≤
        F c (S ++ [o]) k := by exact_mod_cast F_return hpl hp hk
    have h3 : (F c (S ++ o :: p ++ [o]) (k - c (S.length+1)) : ℝ) ≤
        F c (S ++ o :: p) (k - c (S.length+1) + 1) := by
      rw [F_succ]
      exact_mod_cast single_le_sum
        (f := fun a => F c (S ++ o :: p ++ [a]) (k - c (S.length+1)))
        (fun _ _ => Nat.zero_le _) (mem_univ o)
    have h4 : (0:ℝ) ≤ W c β (k - c (S.length+1)) := by positivity
    have h5 : (83/100 - K) * W c β (k - c (S.length+1)) ≤ (1 - 1603/10000 -
        (K + (197/500)^6/(1 - 197/500))) * W c β (k - c (S.length+1)) :=
      mul_le_mul_of_nonneg_right (by norm_num; linarith) h4
    linarith
  · obtain ⟨a1, a2⟩ := hg P d ⟨h1, h2, h3, h4⟩
    simp only [List.length_append, List.length_cons] at h3
    have h5 := hc.lt h1
    by_cases hP : P = i + 1
    · rw [ite_eq_left hP]
      exact ⟨by rw [hP]; exact mem_insert_self _ _, by omega, by omega⟩
    · rw [ite_eq_right hP]
      exact ⟨mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩), by omega,
        by omega⟩
  · by_cases hP : P = i + 1
    · simp only [ite_eq_left hP]
      rcases hK with rfl | ⟨rfl, h6⟩
      · rcases Nat.lt_or_ge (c P - P) 2 with h7 | h7
        · exact Or.inr ⟨by rw [hP] at h7 ⊢; omega, hs.letterLe hq⟩
        · refine Or.inl ((pow_le_pow_of_le_one (by norm_num) (by norm_num) h7).trans ?_)
          norm_num
      · have := h6 P (by omega)
        exact Or.inl (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    · simp only [ite_eq_right hP]
      exact Or.inl le_rfl
  · have h4 : ∀ P ∈ M, P ≠ i + 1 := fun P hP h => hgM (h ▸ hP)
    rw [sum_insert hgM, ite_eq_left rfl,
      sum_congr rfl fun P hP => by rw [ite_eq_right (h4 P hP)]]
    refine add_le_add le_rfl (sum_pow_le (by norm_num) (by norm_num) M (fun P => P - i) 6
      (fun a ha b hb h => ?_) fun a ha => ?_)
    · have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      omega
    · have := (mem_filter.mp ha).2
      omega

/-! ## The gap if `c N = N + 2` -/

omit [Fintype β] [Inhabited β] in
/-- The letters of `S o p` if `p` has two letters more than `S`. -/
theorem letters_return_one {S p : List β} {o a b : β} (ho : o ∉ S) (hL : 2 ≤ S.length)
    (hpl : p.length = S.length + 2)
    (hp : ∀ i, S.length + 1 ≤ i → i < S.length + 1 + p.length →
      (S ++ o :: p)[i]? = (S ++ o :: p)[i-(S.length+1)]?)
    (ha : S[0]? = some a) (hb : S[1]? = some b) :
    (S ++ o :: p)[2*S.length+2]? = some a ∧ (S ++ o :: p)[2*S.length+1]? = some o ∧
      (S ++ o :: p)[2*S.length]? = S[S.length-1]? ∧
      (S ++ o :: p)[2*S.length-1]? = S[S.length-2]? ∧
      (S ++ o :: p)[S.length+1]? = some a ∧ (S ++ o :: p)[S.length+2]? = some b ∧
      ∀ i < 2*S.length+3, (S ++ o :: p)[i]? = some o → i = S.length ∨ i = 2*S.length+1 := by
  have g : ∀ j ≤ S.length + 1, (S ++ o :: p)[S.length+1+j]? = (S ++ o :: p)[j]? := fun j hj => by
    rw [hp _ (by omega) (by omega), Nat.add_sub_cancel_left]
  have g1 : (S ++ o :: p)[S.length+1]? = some a := by
    rw [← ha]
    exact (g 0 (by omega)).trans (mid_left (by omega))
  refine ⟨?_, ?_, ?_, ?_, g1, ?_, fun i hi h => ?_⟩
  · rw [show 2*S.length+2 = S.length+1+(S.length+1) by omega, g _ le_rfl, g1]
  · rw [show 2*S.length+1 = S.length+1+S.length by omega, g _ (by omega), mid_mid]
  · rw [show 2*S.length = S.length+1+(S.length-1) by omega, g _ (by omega), mid_left (by omega)]
  · rw [show 2*S.length-1 = S.length+1+(S.length-2) by omega, g _ (by omega), mid_left (by omega)]
  · rw [show S.length+2 = S.length+1+1 by omega, g _ (by omega), mid_left (by omega), hb]
  · rcases Nat.lt_trichotomy i S.length with h1 | h1 | h1
    · rw [mid_left h1] at h
      exact absurd h (get_ne ho _)
    · exact Or.inl h1
    · right
      rw [show i = S.length+1+(i-(S.length+1)) by omega, g _ (by omega)] at h
      rcases Nat.lt_trichotomy (i-(S.length+1)) S.length with h2 | h2 | h2
      · rw [mid_left h2] at h
        exact absurd h (get_ne ho _)
      · omega
      · rw [show i-(S.length+1) = S.length+1 by omega, g1, ← ha] at h
        exact absurd h (get_ne ho _)

/-- The words after `S o S o a o`. Every visible period forces the letter `a`. -/
theorem LowSeq.lower_return_o (hs : LowSeq c) (hq : Fintype.card β = 3) {u : ℕ}
    (hu : ∀ p, 4 ≤ p → p + 1 + u ≤ c p) {S p : List β} {o a b : β} (hw : Good c (S ++ o :: p))
    (ho : o ∉ S) (hL : 2 ≤ S.length) (hpl : p.length = S.length + 2)
    (hp : ∀ i, S.length + 1 ≤ i → i < S.length + 1 + p.length →
      (S ++ o :: p)[i]? = (S ++ o :: p)[i-(S.length+1)]?)
    (ha : S[0]? = some a) (hb : S[1]? = some b) (k : ℕ) :
    (6235/10000 - longRate 0 u u) * W c β k ≤ F c (S ++ o :: p ++ [o]) k := by
  have hc := hs.matchSeq
  obtain ⟨g1, g2, -, -, g5, -, g7⟩ := letters_return_one ho hL hpl hp ha hb
  have hwl : (S ++ o :: p).length = 2*S.length+3 := by simp; omega
  have hl : ∀ i < 2*S.length+3, (S ++ o :: p ++ [o])[i]? = (S ++ o :: p)[i]? := fun i hi =>
    getElem?_concat_of_lt (by omega)
  have hlast : (S ++ o :: p ++ [o])[2*S.length+3]? = some o := by
    rw [← hwl, List.getElem?_concat_length]
  have key : ∀ P d, 1 ≤ P → 1 ≤ d → P + d ≤ 2*S.length+3+1 →
      (∀ i < d, (S ++ o :: p ++ [o])[2*S.length+3-i]? =
        (S ++ o :: p ++ [o])[2*S.length+3-i-P]?) → P = 2 ∧ d ≤ 2 ∨ P = S.length + 3 := by
    intro P d h1 h2 h3 h4
    have h5 := h4 0 h2
    rw [Nat.sub_zero, hlast, hl _ (by omega)] at h5
    rcases g7 _ (by omega) h5.symm with h6 | h6
    · exact Or.inr (by omega)
    · obtain rfl : P = 2 := by omega
      refine Or.inl ⟨rfl, ?_⟩
      by_contra hn
      have h7 := h4 2 (by omega)
      rw [show 2*S.length+3-2 = 2*S.length+1 by omega, hl _ (by omega), hl _ (by omega), g2] at h7
      have := g7 _ (by omega) h7.symm
      omega
  have hg : Good c (S ++ o :: p ++ [o]) := good_snoc hw fun P h1 h2 h3 => by
    have h4 := hc.lt h1
    rw [hwl] at h2 h3
    rcases key P (c P) h1 (by omega) h2 h3 with ⟨rfl, h5⟩ | h5
    · rw [hs.two] at h5
      omega
    · omega
  have h1 := hs.lower_cover hq hu hg (x := a) (by rw [hwl]; exact g1) (k := k)
    (show (0:ℝ) ≤ 753/2000 by norm_num) (fun n hn => by rw [hn]; exact hs.F_pair_le hq o a n) ∅
    (fun _ => 0) (fun P d h1 h2 h3 h4 h5 => ?_) (K := 0) (by simp)
  · refine le_of_eq_of_le ?_ h1
    ring
  · rw [hwl] at h3 h4 h5
    refine absurd ?_ h5
    rcases key P d h1 h2 h3 h4 with ⟨rfl, -⟩ | rfl
    · rw [show 2*S.length+3+1-2 = 2*S.length+2 by omega, hl _ (by omega), g1]
    · rw [show 2*S.length+3+1-(S.length+3) = S.length+1 by omega, hl _ (by omega), g5]

omit [Fintype β] [Inhabited β] in
/-- A letter other than `o` and `b` after `S o S o a`: every visible period has at most two
matches. -/
theorem matches_le_two {S p : List β} {o a b y : β} (ho : o ∉ S) (hL : 2 ≤ S.length)
    (hpl : p.length = S.length + 2)
    (hp : ∀ i, S.length + 1 ≤ i → i < S.length + 1 + p.length →
      (S ++ o :: p)[i]? = (S ++ o :: p)[i-(S.length+1)]?)
    (ha : S[0]? = some a) (hb : S[1]? = some b) (hyb : y ≠ b) {P d : ℕ} (h1 : 1 ≤ P)
    (h3 : P + d ≤ 2*S.length+3+1)
    (h4 : ∀ i < d, (S ++ o :: p ++ [y])[2*S.length+3-i]? =
      (S ++ o :: p ++ [y])[2*S.length+3-i-P]?) : d ≤ 2 := by
  obtain ⟨-, g2, -, -, -, g6, g7⟩ := letters_return_one ho hL hpl hp ha hb
  have hwl : (S ++ o :: p).length = 2*S.length+3 := by simp; omega
  have hl : ∀ i < 2*S.length+3, (S ++ o :: p ++ [y])[i]? = (S ++ o :: p)[i]? := fun i hi =>
    getElem?_concat_of_lt (by omega)
  by_contra hn
  have h5 := h4 2 (by omega)
  rw [show 2*S.length+3-2 = 2*S.length+1 by omega, hl _ (by omega), hl _ (by omega), g2] at h5
  have h6 := g7 _ (by omega) h5.symm
  have h7 := h4 0 (by omega)
  rw [Nat.sub_zero, ← hwl, List.getElem?_concat_length, hwl, hl _ (by omega),
    show 2*S.length+3-P = S.length+2 by omega, g6] at h7
  exact hyb (Option.some.inj h7)

/-- The words after `S o S o a a`, if the second letter `b` of `S` is not `a`. The letter `a` is
given up. -/
theorem LowSeq.lower_return_double (hs : LowSeq c) (hq : Fintype.card β = 3) {u l3 : ℕ}
    (hu : ∀ p, 4 ≤ p → p + 1 + u ≤ c p) {S p : List β} {o a b : β} (hw : Good c (S ++ o :: p))
    (ho : o ∉ S) (hL : 2 ≤ S.length) (hpl : p.length = S.length + 2)
    (hp : ∀ i, S.length + 1 ≤ i → i < S.length + 1 + p.length →
      (S ++ o :: p)[i]? = (S ++ o :: p)[i-(S.length+1)]?)
    (ha : S[0]? = some a) (hb : S[1]? = some b) (hab : a ≠ b)
    (hl3 : l3 + 2 ≤ c 3 ∨ S.length = 3 ∧ l3 + 1 ≤ c 3) {K : ℝ}
    (hK3 : (197/500)^l3 + (197/500)^(4+u)/(1 - 197/500) ≤ K)
    (hK4 : (197/500)^(3+u)/(1 - 197/500) ≤ K) {k : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ n, k = n + 1 → (doubled c β n : ℝ) ≤ r * W c β k) :
    (1 - r - longRate 0 u u - K) * W c β k ≤ F c (S ++ o :: p ++ [a]) k := by
  have hc := hs.matchSeq
  obtain ⟨g1, g2, g3, g4, -, -, g7⟩ := letters_return_one ho hL hpl hp ha hb
  have hoa : o ≠ a := by
    rintro rfl
    exact get_ne ho _ ha
  have hwl : (S ++ o :: p).length = 2*S.length+3 := by simp; omega
  have hl : ∀ i < 2*S.length+3, (S ++ o :: p ++ [a])[i]? = (S ++ o :: p)[i]? := fun i hi =>
    getElem?_concat_of_lt (by omega)
  have hlast : (S ++ o :: p ++ [a])[2*S.length+3]? = some a := by
    rw [← hwl, List.getElem?_concat_length]
  have key : ∀ P d, 1 ≤ P → 1 ≤ d → P + d ≤ 2*S.length+3+1 →
      (∀ i < d, (S ++ o :: p ++ [a])[2*S.length+3-i]? =
        (S ++ o :: p ++ [a])[2*S.length+3-i-P]?) → d ≤ 2 ∧ (P = 1 → d = 1) ∧ P ≠ 2 ∧
        (P = 3 → S[S.length-1]? = some a ∧ l3 + d ≤ c 3) := by
    intro P d h1 h2 h3 h4
    have hd := matches_le_two ho hL hpl hp ha hb hab h1 h3 h4
    have h5 := h4 0 h2
    rw [Nat.sub_zero, hlast, hl _ (by omega)] at h5
    refine ⟨hd, ?_, ?_, ?_⟩
    · rintro rfl
      by_contra hn
      have h6 := h4 1 (by omega)
      rw [show 2*S.length+3-1 = 2*S.length+2 by omega, hl _ (by omega), hl _ (by omega), g1,
        show 2*S.length+2-1 = 2*S.length+1 by omega, g2] at h6
      exact hoa (Option.some.inj h6).symm
    · rintro rfl
      rw [show 2*S.length+3-2 = 2*S.length+1 by omega, g2] at h5
      exact hoa (Option.some.inj h5).symm
    · rintro rfl
      rw [Nat.add_sub_cancel, g3] at h5
      refine ⟨h5.symm, ?_⟩
      rcases hl3 with h6 | ⟨h6, h7⟩
      · omega
      · have : d ≠ 2 := by
          rintro rfl
          have h8 := h4 1 (by omega)
          rw [show 2*S.length+3-1 = 2*S.length+2 by omega, hl _ (by omega), hl _ (by omega), g1,
            show 2*S.length+2-3 = 2*S.length-1 by omega, g4, h6, hb] at h8
          exact hab (Option.some.inj h8)
        omega
  have hg : Good c (S ++ o :: p ++ [a]) := good_snoc hw fun P h1 h2 h3 => by
    have h4 := hc.lt h1
    rw [hwl] at h2 h3
    obtain ⟨h5, h6, h7, -⟩ := key P (c P) h1 (by omega) h2 h3
    have h8 : P = 1 := by omega
    have := h6 h8
    omega
  -- period 3 is visible only if `S` ends with `a`, and then period 4 forces `a`
  let M := (range (2*S.length+5)).filter fun P => 4 ≤ P ∧ (S[S.length-1]? = some a → 5 ≤ P)
  have h3M : 3 ∉ M := fun h => absurd (mem_filter.mp h).2.1 (by omega)
  have hMc : ∀ P ∈ M, P ≠ 3 := fun P hP h => h3M (h ▸ hP)
  have hsum : ∑ P ∈ M, (197/500 : ℝ)^(if P = 3 then l3 else c P - 2) =
      ∑ P ∈ M, (197/500 : ℝ)^(c P - 2) :=
    sum_congr rfl fun P hP => by rw [ite_eq_right (hMc P hP)]
  refine hs.lower_cover hq hu hg (x := a) (by rw [hwl]; exact g1) hr0
    (fun n hn => by rw [F_pair]; exact hr n hn)
    (if S[S.length-1]? = some a then insert 3 M else M) (fun P => if P = 3 then l3 else c P - 2)
    (fun P d h1 h2 h3 h4 h5 => ?_) ?_
  · rw [hwl] at h3 h4 h5
    obtain ⟨a1, -, a3, a4⟩ := key P d h1 h2 h3 h4
    have a5 : P ≠ 1 := by
      rintro rfl
      rw [Nat.add_sub_cancel, hlast] at h5
      exact h5 rfl
    by_cases hP3 : P = 3
    · obtain ⟨a6, a7⟩ := a4 hP3
      rw [ite_eq_left a6, ite_eq_left hP3, hP3]
      exact ⟨mem_insert_self _ _, a7⟩
    · have hPM : P ∈ M := by
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, fun h6 => ?_⟩
        by_contra hn
        obtain rfl : P = 4 := by omega
        rw [show 2*S.length+3+1-4 = 2*S.length by omega, hl _ (by omega), g3] at h5
        exact h5 h6
      have := hc.lt h1
      rw [ite_eq_right hP3]
      refine ⟨?_, by omega⟩
      split
      · exact mem_insert_of_mem hPM
      · exact hPM
  · by_cases he : S[S.length-1]? = some a
    · rw [ite_eq_left he, sum_insert h3M, ite_eq_left rfl, hsum]
      refine le_trans (add_le_add le_rfl ?_) hK3
      have h1 := sum_visible_le hc (n := 5) (by omega) M (fun P hP => (mem_filter.mp hP).2.2 he)
        (fun p hp => hu p (by omega))
      rwa [show 5 + u - 1 = 4 + u by omega] at h1
    · rw [ite_eq_right he, hsum]
      refine le_trans ?_ hK4
      have h1 := sum_visible_le hc (n := 4) (by omega) M (fun P hP => (mem_filter.mp hP).2.1) hu
      rwa [show 4 + u - 1 = 3 + u by omega] at h1

/-- The words after `S o S o a y`, if `S` begins with `a a` and `y` is the third letter. -/
theorem LowSeq.lower_return_third (hs : LowSeq c) (hq : Fintype.card β = 3)
    {S p : List β} {o a y : β} (hw : Good c (S ++ o :: p))
    (ho : o ∉ S) (hL : 2 ≤ S.length) (hpl : p.length = S.length + 2)
    (hp : ∀ i, S.length + 1 ≤ i → i < S.length + 1 + p.length →
      (S ++ o :: p)[i]? = (S ++ o :: p)[i-(S.length+1)]?)
    (ha : S[0]? = some a) (hb : S[1]? = some a) (hya : y ≠ a) (hyo : y ≠ o) (k : ℕ) :
    (1 - 1603/10000 - (197/500)^2/(1 - 197/500)) * (W c β k : ℝ) ≤
      F c (S ++ o :: p ++ [y]) k := by
  have hc := hs.matchSeq
  have hlow : ∀ p, 3 ≤ p → p + 1 + 0 ≤ c p := fun p hp => by
    have := hc.add_sub_le le_rfl (show 1 ≤ p by omega)
    rw [hs.one] at this
    omega
  obtain ⟨g1, g2, -, -, -, -, -⟩ := letters_return_one ho hL hpl hp ha hb
  have hwl : (S ++ o :: p).length = 2*S.length+3 := by simp; omega
  have hl : ∀ i < 2*S.length+3, (S ++ o :: p ++ [y])[i]? = (S ++ o :: p)[i]? := fun i hi =>
    getElem?_concat_of_lt (by omega)
  let M := (range (2*S.length+5)).filter fun P => 3 ≤ P
  refine lower_snoc hc (hs.growthRate hq) hw M (fun P => c P - 2) (fun P d h1 h2 h3 h4 => ?_)
    (sum_visible_le hc (n := 3) (by omega) M (fun P hP => (mem_filter.mp hP).2) hlow) k
  rw [hwl] at h3 h4
  have hd := matches_le_two ho hL hpl hp ha hb hya h1 h3 h4
  have h5 := h4 0 h2
  rw [Nat.sub_zero, ← hwl, List.getElem?_concat_length, hwl, hl _ (by omega)] at h5
  have hP1 : P ≠ 1 := by
    rintro rfl
    rw [show 2*S.length+3-1 = 2*S.length+2 by omega, g1] at h5
    exact hya (Option.some.inj h5)
  have hP2 : P ≠ 2 := by
    rintro rfl
    rw [show 2*S.length+3-2 = 2*S.length+1 by omega, g2] at h5
    exact hyo (Option.some.inj h5)
  have := hlow P (by omega)
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega, by omega⟩

/-- `H` is a lower bound for the second of the two letters. The share `r` for a doubled letter
depends on the number of letters left. -/
theorem LowSeq.gap_return_one (hs : LowSeq c) (hq : Fintype.card β = 3) {u l3 : ℕ}
    (hu : ∀ p, 4 ≤ p → p + 1 + u ≤ c p) {S : List β} {o : β} (hS : Good c S) (ho : o ∉ S)
    (hL : 2 ≤ S.length) (hN : c (S.length+1) = S.length + 3)
    (hl3 : l3 + 2 ≤ c 3 ∨ S.length = 3 ∧ l3 + 1 ≤ c 3) {K : ℝ}
    (hK3 : (197/500)^l3 + (197/500)^(4+u)/(1 - 197/500) ≤ K)
    (hK4 : (197/500)^(3+u)/(1 - 197/500) ≤ K) {k : ℕ} (hk : c (S.length+1) ≤ k) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : ∀ n, k - c (S.length+1) = n + 1 →
      (doubled c β n : ℝ) ≤ r * W c β (k - c (S.length+1))) {H : ℝ}
    (hH1 : H ≤ 1 - r - longRate 0 u u - K)
    (hH2 : H ≤ 1 - 1603/10000 - (197/500)^2/(1 - 197/500)) :
    (F c (o :: S ++ [o]) k : ℝ) +
        (6235/10000 - longRate 0 u u + H) * W c β (k - c (S.length+1)) ≤ F c (S ++ [o]) k := by
  have hc := hs.matchSeq
  obtain ⟨p, hpl, hp, hw, -⟩ := exists_return hc hS ho
  have hpl' : p.length = S.length + 2 := by omega
  obtain ⟨a, ha⟩ : ∃ a, S[0]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨b, hb⟩ : ∃ b, S[1]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hoa : o ≠ a := by
    rintro rfl
    exact get_ne ho _ ha
  set j := k - c (S.length+1) with hj
  have hW : (0:ℝ) ≤ W c β j := by positivity
  have h1 := hs.lower_return_o hq hu hw ho hL hpl' hp ha hb j
  have h2 : ∃ y, o ≠ y ∧ H * W c β j ≤ F c (S ++ o :: p ++ [y]) j := by
    by_cases hab : a = b
    · subst hab
      obtain ⟨y, hy⟩ : ∃ y, y ∉ ({a, o} : Finset β) := by
        by_contra hn
        push Not at hn
        have h3 := card_le_card (show (univ : Finset β) ⊆ {a, o} from fun x _ => hn x)
        have h4 := card_le_two (a := a) (b := o)
        rw [card_univ, hq] at h3
        omega
      simp only [mem_insert, mem_singleton, not_or] at hy
      exact ⟨y, Ne.symm hy.2, (mul_le_mul_of_nonneg_right hH2 hW).trans
        (hs.lower_return_third hq hw ho hL hpl' hp ha hb hy.1 hy.2 j)⟩
    · exact ⟨a, hoa, (mul_le_mul_of_nonneg_right hH1 hW).trans
        (hs.lower_return_double hq hu hw ho hL hpl' hp ha hb hab hl3 hK3 hK4 hr0 hr)⟩
  obtain ⟨y, hoy, h2⟩ := h2
  have h3 : (F c (o :: S ++ [o]) k : ℝ) + F c (S ++ o :: p) (j + 1) ≤ F c (S ++ [o]) k := by
    exact_mod_cast F_return hpl hp hk
  have h4 : F c (S ++ o :: p ++ [o]) j + F c (S ++ o :: p ++ [y]) j ≤
      F c (S ++ o :: p) (j + 1) := by
    rw [F_succ, ← sum_pair (f := fun x => F c (S ++ o :: p ++ [x]) j) hoy]
    exact sum_le_sum_of_subset (subset_univ _)
  have h5 : (F c (S ++ o :: p ++ [o]) j : ℝ) + F c (S ++ o :: p ++ [y]) j ≤
      F c (S ++ o :: p) (j + 1) := by exact_mod_cast h4
  rw [add_mul]
  linarith

end PowerFree
