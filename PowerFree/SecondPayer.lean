module

public import PowerFree.Long

@[expose] public section

/-!
# The second payer

If `S` is long, the shortest powers are too expensive for the first payer. They are paid for at the
first edge of the second period that writes a letter outside `S z` (`Dec.second`). The accounting
with both payers is `treeBound_of_pays`, and with uniform bounds `treeBound_of_payers`. For three or
more letters the current word at such an edge is `T z E` with `|E| ≤ 1`, and at most two words are
paid for there, each at a cost of at most `lam ^ 4`. This gives `TreeBound` for all match sequences
in which `N ∣ c N` implies `LongStep c μ N` for large `N`, and so for all exponents above 2 if `q ≥
4`, and from 3 on if `q = 3`.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (Forced suf suf_suffix suf_card suf_max suf_split suf_suf suf_run Fresh card_snoc
  card_mono run_letters run_unique first_out get_ne mid_left Path)

variable {α β : Type} {c : ℕ → ℕ} {μ : ℕ}

/-- The word `S` of `q - 1` letters after `u` is long, for `q ≥ 3`. -/
def LongWord (c : ℕ → ℕ) (q : ℕ) (u : List α) : Prop :=
  ((suf (q-1) u).length + 1) ∣ c ((suf (q-1) u).length + 1) ∧
    c ((suf (q-2) u).length + 1) + (suf (q-2) u).length ≤ (suf (q-1) u).length

/-- `v t` is the prefix of `w` that ends with the first letter `t` of the second period which is
not in `S z`. -/
structure Second (c : ℕ → ℕ) (q : ℕ) (w v : List α) (t : α) (u : List α) (z : α)
    (Y Z : List α) (P : ℕ) : Prop where
  pre : v = u ++ z :: (Y ++ Z)
  old : ∀ a ∈ Z, a ∈ suf (q-1) u ++ [z]
  new : t ∉ suf (q-1) u ++ [z]
  len : (suf (q-1) u).length + 2 + Y.length + Z.length ≤ P
  eq : ∃ R, w = v ++ [t] ++ R ∧ R ≠ []

theorem Dec.second (hc : MatchSeq c μ) {q P : ℕ} (hq : 1 ≤ q) {w u : List α} {z : α} {Y : List α}
    (h : Dec c q w u z Y P) : ∃ v t Z, Second c q w v t u z Y Z P := by
  obtain ⟨R, h1, h2, h3⟩ := h.eq
  obtain ⟨G, o, k1, k2, -, -, k5⟩ := h.fresh.split hq
  have hlen := h.len
  have hcP := hc.lt (show 1 ≤ P by omega)
  obtain ⟨X, hX⟩ := suf_suffix q u
  have hu : u = (X ++ G) ++ o :: suf (q-1) u := by rw [List.append_assoc, ← k1, hX]
  have hul := congrArg List.length hu
  rw [List.length_append, List.length_cons] at hul
  -- the letter number `δ + 1` of the period is `o`
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = P - ((suf (q-1) u).length + 2 + Y.length) := ⟨_, rfl⟩
  have hhl : (u ++ z :: Y).length = u.length + 1 + Y.length := by simp; omega
  have ho : R[δ]? = some o := by
    rw [h3 δ (Nat.zero_le _) (by omega), hhl,
      show u.length + 1 + Y.length + δ - P = (X ++ G).length by omega,
      show u ++ z :: Y ++ R = (X ++ G) ++ o :: (suf (q-1) u ++ z :: Y ++ R) by
        conv_lhs => rw [hu]
        simp,
      LargeLists.mid_mid]
  have hR : R = R.take δ ++ o :: R.drop (δ+1) := by
    obtain ⟨hlt, h4⟩ := List.getElem?_eq_some_iff.mp ho
    rw [← h4, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  obtain ⟨Z, t, R', e1, e2, e3, e4⟩ := first_out (suf (q-1) u ++ [z]) (R.take δ) (R.drop (δ+1)) o
    (by simp [k2, k5.symm])
  rw [← hR] at e1
  rw [List.length_take] at e4
  refine ⟨u ++ z :: (Y ++ Z), t, Z, rfl, e2, e3, by omega, R', by rw [h1, e1]; simp, ?_⟩
  rintro rfl
  have := congrArg List.length e1
  rw [List.length_append, List.length_singleton, h2] at this
  omega

theorem Second.fresh {q P : ℕ} (hq : 1 ≤ q) {w v u : List α} {t z : α} {Y Z : List α}
    (h : Second c q w v t u z Y Z P) (hd : Dec c q w u z Y P) : Fresh q v t := by
  rw [h.pre]
  refine run_letters hq hd.fresh _ (fun y hy => ?_) h.new
  rcases List.mem_append.mp hy with hy | hy
  · exact hd.old y hy
  · exact h.old y hy

/-- The second payer determines the first payer and `Y Z`. -/
theorem Second.unique {q P P' : ℕ} (hq : 1 ≤ q) {w w' v u u' : List α} {t z z' : α}
    {Y Y' Z Z' : List α} (h : Second c q w v t u z Y Z P) (hd : Dec c q w u z Y P)
    (h' : Second c q w' v t u' z' Y' Z' P') (hd' : Dec c q w' u' z' Y' P') :
    u = u' ∧ z = z' ∧ Y ++ Z = Y' ++ Z' := by
  have e1 := h.pre.symm.trans h'.pre
  have l1 := run_unique hq hd.fresh
    (fun y hy => (List.mem_append.mp hy).elim (hd.old y) (h.old y)) hd'.fresh e1
  have l2 := run_unique hq hd'.fresh
    (fun y hy => (List.mem_append.mp hy).elim (hd'.old y) (h'.old y)) hd.fresh e1.symm
  obtain ⟨e2, e3⟩ := List.append_inj' e1 (by simp only [List.length_cons]; omega)
  obtain ⟨e4, e5⟩ := List.cons.inj e3
  exact ⟨e2, e4, e5⟩

/-- Before the second payer the current word consists of a part of the last `q - 2` letters of `S`,
of `z`, and of `Y Z`. -/
theorem Second.length_suf_le {q P : ℕ} (hq : 3 ≤ q) {w v u : List α} {t z : α} {Y Z : List α}
    (h : Second c q w v t u z Y Z P) (hd : Dec c q w u z Y P) :
    (suf (q-1) v).length ≤ (suf (q-2) u).length + 1 + (Y ++ Z).length := by
  obtain ⟨-, -, -, -, h3, h4, -⟩ := hd.fresh.split (by omega)
  obtain ⟨G', o', k1, -, k3, -, -⟩ := (h.fresh (by omega) hd).split (by omega)
  have hrun : suf q v = suf (q-1) u ++ z :: (Y ++ Z) := by
    rw [h.pre]
    refine suf_run (by omega) hd.fresh _ fun y hy => ?_
    exact (List.mem_append.mp hy).elim (hd.old y) (h.old y)
  have hsub : suf (q-1) v <:+ suf (q-1) u ++ z :: (Y ++ Z) := by
    rw [← hrun]; exact ⟨G' ++ [o'], by rw [k1]; simp⟩
  obtain ⟨D, b, m1, m2, m3⟩ := suf_split (m := q-2) (u := suf (q-1) u) (by omega)
  rw [suf_suf (by omega)] at m1 m2 m3
  -- the oldest letter of `S` is no longer needed after `z`
  by_contra hn
  have h8 : b :: suf (q-2) u ++ z :: (Y ++ Z) <:+ suf (q-1) v := by
    apply List.suffix_of_suffix_length_le _ hsub
    · simp at hn ⊢; omega
    · refine ⟨D, ?_⟩
      conv_rhs => rw [m1]
      simp
  have h9 := card_mono h8
  have h10 : z ∉ b :: suf (q-2) u := fun hz => h4 (by
    rw [m1]; exact List.mem_append_right _ hz)
  have h11 : (b :: suf (q-2) u ++ [z]).toFinset.card ≤
      (b :: suf (q-2) u ++ z :: (Y ++ Z)).toFinset.card := by
    apply card_le_card
    intro a ha
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at ha ⊢
    tauto
  rw [card_snoc h10, List.toFinset_cons, card_insert_of_notMem (by simpa using m2), m3] at h11
  omega

/-- **Three letters: what a second payer takes over.** All its words come from the same first payer,
whose current word has `N - 1` letters. With `r = |Y Z|`, the words differ in `|Y| ≤ r` or in the
period. The current word of the second payer has at most `r + 3` letters. -/
theorem second_family (h1 : c 1 = 2) {m : ℕ → ℕ} {v : List α} {t : α}
    {Ω : Finset (List α)} {u : List α → List α} {z : List α → α} {Y Z : List α → List α}
    {P : List α → ℕ} (hv : Good c v) (hne : Ω.Nonempty)
    (h : ∀ w ∈ Ω, Dec c 3 w (u w) (z w) (Y w) (P w) ∧
      Second c 3 w v t (u w) (z w) (Y w) (Z w) (P w) ∧
      P w ≤ (suf 2 (u w)).length + 1 + m ((suf 2 (u w)).length + 1)) :
    ∃ N r, 3 ≤ N ∧ r < m N ∧ (suf 2 v).length ≤ r + 3 ∧
      (∀ w ∈ Ω, (Y w).length ≤ r ∧ N + 1 + r ≤ P w ∧ P w ≤ N + m N ∧
        v.length + 1 + c (P w) + (Y w).length = w.length + r + 1) ∧
      Set.InjOn (fun w => ((Y w).length, P w)) (Ω : Set (List α)) := by
  obtain ⟨w₀, hw₀⟩ := hne
  obtain ⟨d₀, s₀, p₀⟩ := h w₀ hw₀
  obtain ⟨N, hN⟩ : ∃ N, N = (suf 2 (u w₀)).length + 1 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (Y w₀ ++ Z w₀).length := ⟨_, rfl⟩
  have hl₀ := s₀.len
  have hr' := hr
  rw [List.length_append] at hr'
  simp only [Nat.reduceSub] at hl₀
  rw [← hN] at p₀
  have key : ∀ w ∈ Ω, u w = u w₀ ∧ z w = z w₀ ∧ Y w ++ Z w = Y w₀ ++ Z w₀ := fun w hw =>
    (h w hw).2.1.unique (by omega) (h w hw).1 s₀ d₀
  have hN3 : 3 ≤ N := by
    obtain ⟨-, -, -, -, h3, -, -⟩ := d₀.fresh.split (by omega)
    have := List.toFinset_card_le (suf 2 (u w₀))
    simp only [Nat.reduceSub] at h3
    omega
  -- the last run of `S` has at most two letters
  have hrun : (suf 1 (u w₀)).length ≤ 2 := by
    have hg : Good c (suf 1 (u w₀)) := by
      obtain ⟨T, hT⟩ := suf_suffix 1 (u w₀)
      have h2 := hv
      rw [s₀.pre] at h2
      have h3 := h2.left
      rw [← hT] at h3
      exact h3.right
    rcases (suf 1 (u w₀)).eq_nil_or_concat with h2 | ⟨T, x, h2⟩
    · rw [h2]
      simp
    · rw [← h1]
      refine hg.length_le (a := x) fun y hy => ?_
      exact card_le_one.mp (suf_card 1 (u w₀)) y (List.mem_toFinset.mpr hy) x
        (List.mem_toFinset.mpr (by rw [h2]; simp))
  have hv2 := s₀.length_suf_le le_rfl d₀
  simp only [Nat.reduceSub] at hv2
  have hvl : v.length = (u w₀).length + 1 + r := by
    rw [s₀.pre, hr]
    simp
    omega
  refine ⟨N, r, hN3, by omega, by omega, fun w hw => ?_, fun w hw w' hw' hg => ?_⟩
  · obtain ⟨h2, h3, h4⟩ := h w hw
    obtain ⟨k1, -, k3⟩ := key w hw
    have h5 := h3.len
    have h6 := congrArg List.length k3
    rw [← hr, List.length_append] at h6
    simp only [Nat.reduceSub] at h5
    rw [k1] at h4 h5
    rw [← hN] at h4
    have h7 := h2.length
    rw [k1] at h7
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · obtain ⟨k1, k2, k3⟩ := key w hw
    obtain ⟨k1', k2', k3'⟩ := key w' hw'
    obtain ⟨hY', hP⟩ := Prod.mk.inj hg
    have hY : Y w = Y w' := (List.append_inj (k3.trans k3'.symm) hY').1
    have h2 := (h w' hw').1
    rw [k1', k2', ← hY, ← hP, ← k1, ← k2] at h2
    exact (h w hw).1.unique h2

/-- `v t` is the second payer of `w`: the word `S` after `u` is long, and the period `P` is at most
`|S| + 1 + m`. -/
structure Late (c : ℕ → ℕ) (q : ℕ) (long : List α → Prop) (m : ℕ) (w v : List α) (t : α)
    (u : List α) (z : α) (Y Z : List α) (P : ℕ) : Prop where
  dec : Dec c q w u z Y P
  second : Second c q w v t u z Y Z P
  isLong : long u
  le : P ≤ (suf (q-1) u).length + 1 + m

section Late
variable {q m : ℕ} {long : List α → Prop}

theorem Late.old {w v u : List α} {t z : α} {Y Z : List α} {P : ℕ}
    (h : Late c q long m w v t u z Y Z P) : ∀ y ∈ Y ++ Z, y ∈ suf (q-1) u ++ [z] := fun y hy =>
  (List.mem_append.mp hy).elim (h.dec.old y) (h.second.old y)

/-- The edge determines `u`, `z` and `Y Z`, and then `|Y|` and `P` determine the word. -/
theorem Late.card_le (hq : 1 ≤ q) {v : List α} {t : α} (Ω : Finset (List α))
    (u : List α → List α) (z : List α → α) (Y Z : List α → List α) (P : List α → ℕ)
    (h : ∀ w ∈ Ω, Late c q long m w v t (u w) (z w) (Y w) (Z w) (P w)) :
    Ω.card ≤ (m+1)^2/4 := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · simp
  obtain ⟨E, hE⟩ : ∃ E, E = (Y w₀ ++ Z w₀).length := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (suf (q-1) (u w₀)).length + 2 + E := ⟨_, rfl⟩
  have key : ∀ w ∈ Ω, u w = u w₀ ∧ z w = z w₀ ∧ Y w ++ Z w = Y w₀ ++ Z w₀ := by
    intro w hw
    have g := h w hw
    have g' := h w₀ hw₀
    exact g.second.unique hq g.dec g'.second g'.dec
  have hb : ∀ w ∈ Ω, (Y w).length ≤ E ∧ N ≤ P w ∧ P w + E + 1 ≤ N + m := by
    intro w hw
    obtain ⟨e1, -, e2⟩ := key w hw
    have a1 := (h w hw).second.len
    have a2 := (h w hw).le
    have a3 := congrArg List.length e2
    rw [← hE, List.length_append] at a3
    rw [e1] at a1 a2
    omega
  have hEm : Ω.card ≤ (E+1) * (m-E) := by
    rw [← card_range (E+1), ← card_range (m-E), ← card_product]
    refine card_le_card_of_injOn (fun w => ((Y w).length, P w - N)) (fun w hw => ?_)
      fun w hw w' hw' heq => ?_
    · have := hb w hw
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      omega
    · simp only [Prod.mk.injEq] at heq
      have b := hb w hw
      have b' := hb w' hw'
      obtain ⟨k1, k2, k3⟩ := key w hw
      obtain ⟨k1', k2', k3'⟩ := key w' hw'
      have hY : Y w = Y w' := (List.append_inj (k3.trans k3'.symm) heq.1).1
      have hP : P w = P w' := by omega
      have h1 := (h w' hw').dec
      rw [k1', k2', ← hY, ← hP, ← k1, ← k2] at h1
      exact (h w hw).dec.unique h1
  obtain ⟨d, hd⟩ : ∃ d, m = E + d := ⟨m - E, by have := hb w₀ hw₀; omega⟩
  rw [hd, Nat.add_sub_cancel_left] at hEm
  rw [Nat.le_div_iff_mul_le (by norm_num), hd]
  refine (Nat.mul_le_mul_right 4 hEm).trans ?_
  zify
  nlinarith [sq_nonneg ((E:ℤ) + 1 - d)]

/-- **The fee of the second payer**, if at least `s` letters are left after a short power. -/
theorem Late.sum_le [Fintype β] [Inhabited β] {lam φ κ ω : ℝ} (hl : Rates c β μ lam φ κ ω)
    (hq : 1 ≤ q) {n s : ℕ} {v : List α} {t : α} (Ω : Finset (List α))
    (u : List α → List α) (z : List α → α) (Y Z : List α → List α) (P : List α → ℕ)
    (h : ∀ w ∈ Ω, w.length ≤ n ∧ Late c q long m w v t (u w) (z w) (Y w) (Z w) (P w))
    (hs : ∀ w ∈ Ω, v.length + 1 + (c ((suf (q-1) v).length + 1) + s) ≤ w.length) :
    ∑ w ∈ Ω, cost c β n w ≤
      ((m+1)^2/4 : ℕ) * lam^s * W c β (n - (v.length+1) - c ((suf (q-1) v).length + 1)) := by
  obtain ⟨N, hN⟩ : ∃ N, N = c ((suf (q-1) v).length + 1) := ⟨_, rfl⟩
  rw [← hN] at hs ⊢
  have h0 := hl.pos
  have hcost : ∀ w ∈ Ω, cost c β n w ≤ lam^s * W c β (n - (v.length+1) - N) := by
    intro w hw
    have h1 := (h w hw).1
    have h2 := hs w hw
    have h3 := hl.ratio (k := n - (v.length+1) - N) (i := w.length - (v.length+1) - N) (by omega)
    rw [show n - (v.length+1) - N - (w.length - (v.length+1) - N) = n - w.length by omega] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one h0.le hl.lt_one.le (by omega)) (by positivity))
  have hcard := Late.card_le hq Ω u z Y Z P fun w hw => (h w hw).2
  calc _ ≤ ∑ _w ∈ Ω, lam^s * (W c β (n - (v.length+1) - N) : ℝ) := sum_le_sum hcost
    _ = Ω.card * (lam^s * W c β (n - (v.length+1) - N)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((m+1)^2/4 : ℕ) * (lam^s * W c β (n - (v.length+1) - N)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

end Late

/-- The history at the second edge, and the letters left after a short power. -/
theorem Late.facts (hc : MatchSeq c μ) {q P : ℕ} (hq : 3 ≤ q)
    (h6 : ∀ N, c (q-1) + (q-1) ≤ N → N ∣ c N → 6 ≤ μ * c (q-1)) {w v u : List α} {t z : α}
    {Y Z : List α} (hw : Late c q (LongWord c q) 2 w v t u z Y Z P) :
    (∃ T, suf (q-1) v = T ++ z :: (Y ++ Z) ∧ z ∉ T) ∧
      v.length + 1 + (c ((suf (q-1) v).length + 1) + 4) ≤ w.length := by
  obtain ⟨hd, h, ⟨s1, s2⟩, s3⟩ := hw
  have hlen := h.len
  obtain ⟨G, o, h1, h2, h3, h4, h5⟩ := hd.fresh.split (by omega)
  have hf := h.fresh (by omega) hd
  obtain ⟨G', o', k1, k2, k3, k4, k5⟩ := hf.split (by omega)
  have hE : (Y ++ Z).length ≤ 1 := by
    rw [List.length_append]; omega
  have hrun : suf q v = suf (q-1) u ++ z :: (Y ++ Z) := by
    rw [h.pre]
    refine suf_run (by omega) hd.fresh _ fun y hy => ?_
    rcases List.mem_append.mp hy with hy | hy
    · exact hd.old y hy
    · exact h.old y hy
  have hsub : suf (q-1) v <:+ suf (q-1) u ++ z :: (Y ++ Z) := by
    rw [← hrun]; exact ⟨G' ++ [o'], by rw [k1]; simp⟩
  constructor
  · have h7 : z :: (Y ++ Z) <:+ suf (q-1) v := by
      apply suf_max
      · rw [h.pre]; exact List.suffix_append _ _
      · have := List.toFinset_card_le (z :: (Y ++ Z))
        rw [List.length_cons] at this
        omega
    obtain ⟨T, hT⟩ := h7
    refine ⟨T, hT.symm, ?_⟩
    obtain ⟨A, hA⟩ := hsub
    rw [← hT, ← List.append_assoc] at hA
    have := List.append_cancel_right hA
    intro hz
    exact h4 (by rw [← this]; simp [hz])
  · obtain ⟨D, b, m1, m2, m3⟩ := suf_split (m := q-2) (u := suf (q-1) u) (by omega)
    rw [suf_suf (by omega)] at m1 m2 m3
    have m4 := List.toFinset_card_le (suf (q-2) u)
    have h7 := h.length_suf_le hq hd
    rw [List.length_append] at h7
    have a1 := hd.length
    have a2 := congrArg List.length h.pre
    simp only [List.length_append, List.length_cons] at a2
    have a3 := hc.add_mul_le (show 1 ≤ (suf (q-1) v).length + 1 by omega)
      (P - ((suf (q-1) v).length + 1))
    rw [show (suf (q-1) v).length + 1 + (P - ((suf (q-1) v).length + 1)) = P by omega] at a3
    have a4 := hc.add_sub_le (show 1 ≤ q-1 by omega)
      (show q-1 ≤ (suf (q-2) u).length + 1 by omega)
    have a5 := h6 _ (by omega) s1
    have a6 := Nat.mul_le_mul_left μ
      (show c (q-1) ≤ P - ((suf (q-1) v).length + 1) by omega)
    omega

variable [Fintype β] [Inhabited β] {lam φ κ ω : ℝ}

/-- The part of `crossing` with `a + i ≥ m`, in terms of the number of words left after `N` more
letters. -/
theorem crossing_far_le (hc : MatchSeq c μ) (hl : Rates c β μ lam φ κ ω)
    (h2 : Fintype.card β * lam^(μ+1) < 1) {e k N m t : ℕ} (ht : t ≤ μ * m)
    (hN : ∀ a i, m ≤ a + i → N + μ * (a+i) ≤ c (e+1+a+i) + t) :
    lam^t * ∑ x ∈ (crossingPairs c e k).filter (fun x => m ≤ x.1 + x.2),
        (W c β x.2 : ℝ) * W c β (k - (x.2 + c (e+1+x.1+x.2))) ≤
      farRate (Fintype.card β) μ m lam * W c β (k - N) := by
  have h0 := hl.pos
  have h1 : lam^μ < 1 := pow_lt_one₀ h0.le hl.lt_one (by have := hc.one_le; omega)
  set q := Fintype.card β with hq
  set M := (crossingPairs c e k).filter (fun x => m ≤ x.1 + x.2) with hM
  have h3 : ∑ x ∈ M, (lam^μ)^x.1 * ((q:ℝ)*lam^(μ+1))^x.2 ≤ farRate q μ m lam := by
    have h4 := sum_pow_mul_pow_le (by positivity : 0 ≤ lam^μ) h1
      (by positivity : (0:ℝ) ≤ q*lam^(μ+1)) h2
      (M ∪ (range m ×ˢ range m).filter fun x => x.1 + x.2 < m)
    rw [sum_union] at h4
    · unfold farRate
      linarith
    · rw [disjoint_left]
      intro x hx hx'
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hx').2
      omega
  rw [mul_sum]
  calc _ ≤ ∑ x ∈ M, (lam^μ)^x.1 * ((q:ℝ)*lam^(μ+1))^x.2 * W c β (k - N) := by
        apply sum_le_sum
        rintro ⟨a, i⟩ hx
        obtain ⟨hx, hm⟩ := mem_filter.mp hx
        have h3 := (mem_filter.mp hx).2
        simp only at h3 hm ⊢
        have h4 := hN a i hm
        have h5 := ht.trans (Nat.mul_le_mul_left μ hm)
        have h6 := hl.ratio (k := k - N) (i := i + c (e+1+a+i) - N) (by omega)
        rw [show k - N - (i + c (e+1+a+i) - N) = k - (i + c (e+1+a+i)) by omega] at h6
        have h7 : lam^t * lam^(i + c (e+1+a+i) - N) ≤ lam^(i + μ*(a+i)) := by
          rw [← pow_add]
          exact pow_le_pow_of_le_one h0.le hl.lt_one.le (by omega)
        have h8 : (W c β i : ℝ) ≤ (q:ℝ)^i := by exact_mod_cast W_le_pow (β := β) hc i
        calc _ ≤ lam^t * ((q:ℝ)^i * (lam^(i + c (e+1+a+i) - N) * W c β (k - N))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul h8 h6 (by positivity) (by positivity)) (by positivity)
          _ = (q:ℝ)^i * (lam^t * lam^(i + c (e+1+a+i) - N)) * W c β (k - N) := by ring
          _ ≤ (q:ℝ)^i * lam^(i + μ*(a+i)) * W c β (k - N) := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h7 (by positivity)) (by positivity)
          _ = _ := by
              rw [mul_pow, ← pow_mul, ← pow_mul, show i + μ*(a+i) = μ*a + (μ+1)*i by ring, pow_add]
              ring
    _ = (∑ x ∈ M, (lam^μ)^x.1 * ((q:ℝ)*lam^(μ+1))^x.2) * W c β (k - N) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

/-- A gap of `g` times the number of words left after `N` letters covers all pairs with
`a + i ≥ m`. -/
theorem fee_far_le (hc : MatchSeq c μ) (hl : Rates c β μ lam φ κ ω)
    (h2 : Fintype.card β * lam^(μ+1) < 1) {S : List β} {o : β} {N m t : ℕ} (ht : t ≤ μ * m)
    (hN : ∀ a i, m ≤ a + i → N + μ * (a+i) ≤ c (S.length+1+1+a+i) + t) {g : ℝ}
    (hg : ∀ k, N ≤ k →
      (F c (o :: S ++ [o]) k : ℝ) + g * W c β (k - N) ≤ F c (S ++ [o]) k)
    (hr : farRate (Fintype.card β) μ m lam ≤ lam^t * g) (k : ℕ) :
    (F c (o :: S ++ [o]) k : ℝ) +
        ∑ x ∈ (crossingPairs c (S.length+1) k).filter (fun x => m ≤ x.1 + x.2),
          (W c β x.2 : ℝ) * W c β (k - (x.2 + c (S.length+1+1+x.1+x.2))) ≤
      F c (S ++ [o]) k := by
  rcases Nat.lt_or_ge k N with hk | hk
  · rw [sum_eq_zero, add_zero]
    · exact_mod_cast F_append [o] (S ++ [o]) k
    · intro x hx
      exfalso
      obtain ⟨hx, hm⟩ := mem_filter.mp hx
      have h3 := (mem_filter.mp hx).2
      have h4 := hN x.1 x.2 hm
      have h5 := ht.trans (Nat.mul_le_mul_left μ hm)
      omega
  · have h3 := (crossing_far_le (β := β) (e := S.length+1) (k := k) hc hl h2 ht hN).trans
      (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))
    rw [mul_assoc] at h3
    have h4 := le_of_mul_le_mul_left h3 (pow_pos hl.pos t)
    have h5 := hg k hk
    linarith

/-- **The gap for a long word** covers all powers with periods from `|S| + 2 + m` on. It comes from
period `|S| + 2` or `|S| + 3`. Every other visible period `P` costs at most `lam ^ l P`. -/
theorem gap_long (hc : MatchSeq c μ) (hl : Rates c β μ lam φ κ ω)
    (h2 : Fintype.card β * lam^(μ+1) < 1) {S : List β} {o : β} (hS : Good c S) (ho : o ∉ S)
    (hL : 2 ≤ S.length) (h4 : 4 ≤ c 2) (hd : LongStep c μ (S.length+1)) {m : ℕ} (hm : 2 ≤ m)
    (l : ℕ → ℕ) (hlP : ∀ P, S.length + 1 ≤ P → 1 ≤ l P ∧ l P + 2 ≤ c P)
    (hlQ : ∀ P Q, 1 ≤ Q → 2 * Q ≤ P → l P + c Q + Q ≤ c P + P + 1) {K : ℝ}
    (hK : ∀ M : Finset ℕ, (∀ P ∈ M, S.length + 1 ≤ P) → ∑ P ∈ M, lam^(l P) ≤ K)
    (hr : farRate (Fintype.card β) μ m lam ≤ 1 - κ - (lam + K))
    (hr' : (S.length+2) ∣ c (S.length+2) ∨ farRate (Fintype.card β) μ m lam ≤
      lam^μ * (S.toFinset.card * (1 - κ - (lam + K)))) (k : ℕ) :
    (F c (o :: S ++ [o]) k : ℝ) +
        ∑ x ∈ (crossingPairs c (S.length+1) k).filter (fun x => m ≤ x.1 + x.2),
          (W c β x.2 : ℝ) * W c β (k - (x.2 + c (S.length+1+1+x.1+x.2))) ≤
      F c (S ++ [o]) k := by
  by_cases hd2 : (S.length+2) ∣ c (S.length+2)
  · refine fee_far_le hc hl h2 (N := c (S.length+2)) (t := 0) (Nat.zero_le _) (fun a i _ => ?_)
      (g := 1 - κ - (lam + K)) (fun k hk => ?_) (by simpa using hr) k
    · have := hc.add_mul_le (show 1 ≤ S.length + 2 by omega) (a+i)
      rwa [← Nat.add_assoc] at this
    · refine gap_return_twice hc hl hS ho (by omega) hd2 l (fun P hP _ => ?_) hK hk
      obtain ⟨h5, h6⟩ := hlP P hP
      refine ⟨h5, by omega, fun h7 => ?_⟩
      have := hlQ P _ (show 1 ≤ S.length + 2 by omega) h7
      omega
  · obtain ⟨hd3, hd4⟩ := hd.resolve_left hd2
    refine fee_far_le hc hl h2 (N := c (S.length+3) + 1) (t := μ)
      (Nat.le_mul_of_pos_right μ (by omega)) (fun a i hai => ?_)
      (g := S.toFinset.card * (1 - κ - (lam + K))) (fun k hk => ?_) (hr'.resolve_left hd2) k
    · have h5 := hc.add_mul_le (show 1 ≤ S.length + 4 by omega) (a+i-2)
      obtain ⟨j, hj⟩ : ∃ j, a + i = j + 2 := ⟨a+i-2, by omega⟩
      rw [show S.length + 1 + 1 + a + i = S.length + 4 + j by omega]
      rw [hj, Nat.add_sub_cancel] at h5
      rw [show S.length + 1 + 2 = S.length + 3 by omega,
        show S.length + 1 + 3 = S.length + 4 by omega] at hd4
      rw [hj, Nat.mul_add]
      omega
    · refine gap_return_between hc hl hS ho hL h4 hd3 l (fun P hP _ => ?_) hK hk
      obtain ⟨h5, h6⟩ := hlP P hP
      refine ⟨h5, h6, fun h7 => ?_⟩
      have := hlQ P _ (show 1 ≤ S.length + 3 by omega) h7
      omega

local notation "qq" => Fintype.card β

/-- **The accounting with two payers.** Hidden words of period at most `|S| + 1 + m u`, where `S` is
the word after `u`, are paid for by the second payer. At each fresh edge the fees of both kinds have
to be covered. -/
theorem treeBound_of_pays (hc : MatchSeq c μ) (hold : OldLe c β) (hq : 1 ≤ qq) (m : List α → ℕ)
    (h : ∀ {n : ℕ} {u₀ : List α} {a : α} (Ω : Finset (List α)) (u : List α → List α)
      (z : List α → α) (Y Z : List α → List α) (P : List α → ℕ), Good c u₀ → Fresh qq u₀ a →
      (∀ w ∈ Ω, w.length ≤ n ∧ Dec c qq w (u w) (z w) (Y w) (P w) ∧
        Second c qq w u₀ a (u w) (z w) (Y w) (Z w) (P w) ∧
        P w ≤ (suf (qq-1) (u w)).length + 1 + m (u w)) →
      Pays c β u₀ (n - (u₀.length+1)) (∑ w ∈ Ω, cost c β n w +
        firstFee c β (m u₀) ((suf (qq-1) u₀).length + 1) (n - (u₀.length+1)))) :
    TreeBound c β α := by
  intro choices n m₀ hm hchoices htop
  rcases isEmpty_or_nonempty α with hα | hα
  · refine account hold hq hm hchoices htop id (fun w hw => ?_) fun u a _ _ => isEmptyElim a
    obtain ⟨-, z, -⟩ := hidden_dec hc hq hw
    exact isEmptyElim z
  have hdec : ∀ w ∈ hidden c β choices n, ∃ u z Y P, Dec c qq w u z Y P :=
    fun w hw => hidden_dec hc hq hw
  choose! u z Y P hD using hdec
  have hsec : ∀ w ∈ hidden c β choices n,
      ∃ v t Z, Second c qq w v t (u w) (z w) (Y w) Z (P w) :=
    fun w hw => (hD w hw).second hc hq
  choose! v t Z hS using hsec
  let short : List α → Prop := fun w => P w ≤ (suf (qq-1) (u w)).length + 1 + m (u w)
  refine account hold hq hm hchoices htop
    (fun w => if short w then v w ++ [t w] else u w ++ [z w]) (fun w hw => ?_) fun u₀ a hu hf => ?_
  · by_cases hs : short w
    · obtain ⟨R, h1, h2⟩ := (hS w hw).eq
      simp only [ite_eq_left hs]
      exact ⟨v w, t w, R, rfl, h1, h2, (hS w hw).fresh hq (hD w hw)⟩
    · obtain ⟨R, h1, h2, -⟩ := (hD w hw).eq
      have h3 := hc.lt (p := P w) (by have := (hD w hw).len; omega)
      simp only [ite_eq_right hs]
      refine ⟨u w, z w, Y w ++ R, rfl, by rw [List.append_assoc]; simpa using h1, fun h => ?_,
        (hD w hw).fresh⟩
      have := congrArg List.length h
      rw [List.length_append, List.length_nil] at this
      omega
  set Ω := (hidden c β choices n).filter fun w =>
    (if short w then v w ++ [t w] else u w ++ [z w]) = u₀ ++ [a] with hΩ
  have h1 := h (Ω.filter short) u z Y Z P hu hf fun w hw => by
    obtain ⟨hw, hs⟩ := mem_filter.mp hw
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    rw [ite_eq_left hs] at he
    obtain ⟨h3, h4⟩ := List.append_inj' he rfl
    have h5 := hS w hw
    rw [h3, (List.cons.inj h4).1] at h5
    exact ⟨(mem_hidden.mp hw).1, hD w hw, h5, hs⟩
  have h2 := first_le (β := β) hc hq (m u₀) (n := n) (u := u₀) (z := a)
    (Ω.filter fun w => ¬ short w) Y P fun w hw => by
      obtain ⟨hw, hs⟩ := mem_filter.mp hw
      obtain ⟨hw, he⟩ := mem_filter.mp hw
      rw [ite_eq_right hs] at he
      obtain ⟨h5, h6⟩ := List.append_inj' he rfl
      have h7 := hD w hw
      rw [h5, (List.cons.inj h6).1] at h7
      obtain ⟨h8, -, h9, -⟩ := mem_hidden.mp hw
      obtain ⟨R, k1, k2, -⟩ := h7.eq
      have k3 := hc.lt (p := P w) (by have := h7.len; omega)
      refine ⟨h7, h8, (good_of_parent (p := u₀ ++ a :: Y w) (r := R) h9 k1 ?_).right, ?_⟩
      · rintro rfl
        rw [List.length_nil] at k2
        omega
      · simp only [short] at hs
        rw [h5] at hs
        omega
  intro G o k1 e k2 b
  have h3 := h1 G o k1 e k2 b
  unfold firstFee at h3
  have h4 := sum_filter_add_sum_filter_not Ω short (cost c β n)
  linarith

/-- The accounting with two payers and uniform bounds for the fees. If the word `S` after `u` is
long and the period is at most `|S| + 1 + m`, the second payer pays. Its fees are at most `ψ`, and
they are covered together with those of a first payer (`hgap`). For a long `S` the gap covers all
other periods (`hlong`). -/
theorem treeBound_of_payers (hc : MatchSeq c μ) (hl : Rates c β μ lam φ κ ω) (hq : 2 ≤ qq)
    (m : ℕ) (long : List α → Prop) {ψ : ℝ} (hψ : φ + ψ ≤ ω)
    (hlen : ∀ {w v : List α} {t : α} {u : List α} {z : α} {Y Z : List α} {P : ℕ},
      Late c qq long m w v t u z Y Z P →
        v.length + 1 + c ((suf (qq-1) v).length + 1) ≤ w.length)
    (hsum : ∀ {n : ℕ} {v : List α} {t : α} (Ω : Finset (List α)) (u : List α → List α)
      (z : List α → α) (Y Z : List α → List α) (P : List α → ℕ),
      (∀ w ∈ Ω, w.length ≤ n ∧ Late c qq long m w v t (u w) (z w) (Y w) (Z w) (P w)) →
        ∑ w ∈ Ω, cost c β n w ≤
          ψ * W c β (n - (v.length+1) - c ((suf (qq-1) v).length + 1)))
    (hgap : ∀ (u : List α) (e : α → β) (o : β), Good c ((suf (qq-1) u).map e) →
      o ∉ (suf (qq-1) u).map e → ((suf (qq-1) u).map e).toFinset.card = qq - 1 →
      (∀ x ∈ suf (qq-1) u, ∀ y ∈ suf (qq-1) u, e x = e y → x = y) →
      (¬ long u ∨ ∃ w t u' z Y Z P, Late c qq long m w u t u' z Y Z P) →
      ∀ (k : ℕ) (f : ℝ), c (((suf (qq-1) u).map e).length + 1) ≤ k →
        FeeLe c β ω (((suf (qq-1) u).map e).length + 1) k f →
        (F c (o :: (suf (qq-1) u).map e ++ [o]) k : ℝ) + f ≤ F c ((suf (qq-1) u).map e ++ [o]) k)
    (hlong : ∀ (u : List α) (e : α → β) (o : β), Good c ((suf (qq-1) u).map e) →
      o ∉ (suf (qq-1) u).map e → ((suf (qq-1) u).map e).toFinset.card = qq - 1 → long u →
      ∀ k : ℕ, (F c (o :: (suf (qq-1) u).map e ++ [o]) k : ℝ) +
        ∑ x ∈ (crossingPairs c (((suf (qq-1) u).map e).length + 1) k).filter
            (fun x => m ≤ x.1 + x.2),
          (W c β x.2 : ℝ) *
            W c β (k - (x.2 + c (((suf (qq-1) u).map e).length + 1 + 1 + x.1 + x.2))) ≤
          F c ((suf (qq-1) u).map e ++ [o]) k) : TreeBound c β α := by
  refine treeBound_of_pays hc (oldLe_of_rates hc hl) (by omega) (fun u => if long u then m else 0)
    fun {n u₀ a} Ω u z Y Z P hu hf hΩ => ?_
  have h2 : ∀ w ∈ Ω, w.length ≤ n ∧ Late c qq long m w u₀ a (u w) (z w) (Y w) (Z w) (P w) := by
    intro w hw
    obtain ⟨g1, g2, g3, g4⟩ := hΩ w hw
    have g5 := g3.len
    by_cases hlg : long (u w)
    · simp only [ite_eq_left hlg] at g4
      exact ⟨g1, g2, g3, hlg, g4⟩
    · simp only [ite_eq_right hlg] at g4
      omega
  set j := n - (u₀.length+1) with hj
  set L := (suf (qq-1) u₀).length with hL
  have hfirst := firstFee_le (c := c) (β := β) (if long u₀ then m else 0) (L+1) j
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · -- only the first payer
    rw [sum_empty, zero_add]
    have h3 := feeLe_crossing (β := β) (k := j) hc hl (show 1 ≤ L + 1 by omega)
    have hfee : FeeLe c β ω (L+1) j _ :=
      ⟨fun h => hfirst.trans (h3.1 h), fun h => hfirst.trans (h3.2 h)⟩
    refine pays_of_return hc hl (by omega) hu hf hfee fun e o hSg ho hcard hinj => ?_
    have hlen : ((suf (qq-1) u₀).map e).length = L := List.length_map _
    by_cases hlg : long u₀
    · have h5 := hlong u₀ e (e o) hSg ho hcard hlg j
      rw [hlen] at h5
      simpa only [firstFee, ite_eq_left hlg] using h5
    · rcases Nat.lt_or_ge j (c (L+1)) with hjL | hjL
      · have h4 : (F c (e o :: (suf (qq-1) u₀).map e ++ [e o]) j : ℝ) ≤
            F c ((suf (qq-1) u₀).map e ++ [e o]) j := by
          exact_mod_cast F_append [e o] ((suf (qq-1) u₀).map e ++ [e o]) j
        have := hfee.1 hjL
        linarith
      · exact hgap u₀ e (e o) hSg ho hcard hinj (Or.inl hlg) j _ (by rwa [hlen]) (by rwa [hlen])
  · -- a second payer
    obtain ⟨g1, g2⟩ := h2 w₀ hw₀
    have hjL : c (L+1) ≤ j := by
      have h3 := hlen g2
      rw [← hL] at h3
      omega
    have h3 := hsum (n := n) Ω u z Y Z P h2
    rw [← hL, ← hj] at h3
    have hfee : ∀ f ≤ crossing c β (L+1) j, FeeLe c β ω (L+1) j (∑ w ∈ Ω, cost c β n w + f) := by
      refine fun f hf => ⟨fun h => by omega, fun h => ?_⟩
      have h4 := hf.trans (hl.crossing_le _ _ (by omega) h)
      have h5 := mul_le_mul_of_nonneg_right hψ (Nat.cast_nonneg (α := ℝ) (W c β (j - c (L+1))))
      linarith
    refine pays_of_return hc hl (by omega) hu hf (hfee _ hfirst) fun e o hSg ho hcard hinj => ?_
    have hlen : ((suf (qq-1) u₀).map e).length = L := List.length_map _
    exact hgap u₀ e (e o) hSg ho hcard hinj (Or.inr ⟨w₀, a, _, _, _, _, _, g2⟩) j _
      (by rwa [hlen]) (by rw [hlen]; exact hfee _ hfirst)

/-! ## Three or more letters -/

/-- The gap at a second payer: `S = T z E` with `z ∉ T` and `|E| ≤ 1`. -/
theorem gap_return_second (hc : MatchSeq c μ) (hl : Rates c β μ lam φ κ ω)
    (hr : ω + κ + (lam/(1-lam^2) + lam^3/(1-lam)) ≤ 1)
    (hq : 3 ≤ Fintype.card β) (hμ : 3 ≤ μ * (Fintype.card β - 1))
    {S T E : List β} {o z : β} (hS : Good c S) (ho : o ∉ S)
    (hcard : S.toFinset.card = Fintype.card β - 1) (hSz : S = T ++ z :: E) (hz : z ∉ T)
    (hE : E.length ≤ 1) {k : ℕ} {f : ℝ} (hk : c (S.length+1) ≤ k)
    (hf : FeeLe c β ω (S.length+1) k f) :
    (F c (o :: S ++ [o]) k : ℝ) + f ≤ F c (S ++ [o]) k := by
  have hSl : Fintype.card β - 1 ≤ S.length := hcard ▸ List.toFinset_card_le S
  by_cases hd : (S.length+1) ∣ c (S.length+1)
  swap
  · exact gap_return_of_not_dvd hc hl hr hS ho (by omega) hd hk hf
  by_cases ha : ∃ a ∈ S, a ≠ z ∧ a ∉ E
  · obtain ⟨a, h1, h2, h3⟩ := ha
    exact gap_return_marked hc hl hr hS ho hd hSz hz hE h1 h2 h3 hk hf
  · -- then `q = 3`, and `S` is `e … e z e`
    push Not at ha
    have h1 : S.toFinset ⊆ (z :: E).toFinset := by
      intro a h
      rw [List.mem_toFinset] at h ⊢
      by_cases haz : a = z
      · simp [haz]
      · exact List.mem_cons_of_mem _ (ha a h haz)
    have h2 := card_le_card h1
    have h3 := List.toFinset_card_le (z :: E)
    rw [List.length_cons] at h3
    obtain ⟨e, rfl⟩ : ∃ e, E = [e] := List.length_eq_one_iff.mp (by omega)
    have hze : z ≠ e := by
      rintro rfl
      simp at h2
      omega
    have hT : ∀ x ∈ T, x = e := by
      intro x hx
      have h4 := ha x (by simp [hSz, hx]) (by rintro rfl; exact hz hx)
      simpa using h4
    have hTl : T.length ≤ c 1 := by
      rw [hSz] at hS
      exact hS.left.length_le hT
    have h5 := hc.step 1 le_rfl
    rw [show Fintype.card β - 1 = 2 by simp only [List.length_singleton] at h3; omega] at hμ
    exact gap_return_of_dvd hc hl hr hS ho hd hSz (by simpa using hze) (by simp)
      (by simpa using (show T.length + 2 ≤ c 2 by norm_num at h5; omega)) hk hf

/-- **Three or more letters.** The condition `hd` is about the numbers `N` that divide `c N`. -/
theorem treeBound_of_longStep (hc : MatchSeq c μ) (hl : Constants (Fintype.card β) μ lam)
    (hq : 3 ≤ Fintype.card β) (hμ : 3 ≤ μ * (Fintype.card β - 1))
    (hd : ∀ N, c (Fintype.card β - 1) + (Fintype.card β - 1) ≤ N → N ∣ c N →
      (∀ p < N, 2 * p ≤ c p) ∧ LongStep c μ N) : TreeBound c β α := by
  have hl' := hl.rates hc
  have h6 : ∀ N, c (qq-1) + (qq-1) ≤ N → N ∣ c N → 6 ≤ μ * c (qq-1) := by
    intro N h1 h2
    have := hc.two_le
    have h3 := hc.add_sub_le le_rfl (show 1 ≤ qq - 1 by omega)
    have h4 := Nat.mul_le_mul_left μ ((hd N h1 h2).1 (qq-1) (by omega))
    rw [Nat.mul_left_comm] at h4
    omega
  have hr := hl.return_letter
  have h0 := hl.pos
  -- `S = D b S'`, where `S'` has `q - 2` letters
  have hsplit : ∀ (u : List α) (e : α → β), ((suf (qq-1) u).map e).toFinset.card = qq - 1 →
      ∃ D b, suf (qq-1) u = D ++ b :: suf (qq-2) u ∧ b ∉ suf (qq-2) u ∧
        qq - 2 ≤ (suf (qq-2) u).length := by
    intro u e hcard
    have h1 : ((suf (qq-1) u).map e).toFinset.card ≤ (suf (qq-1) u).toFinset.card := by
      rw [List.toFinset_map]; exact card_image_le
    obtain ⟨D, b, m1, m2, m3⟩ := suf_split (m := qq-2) (u := suf (qq-1) u) (by omega)
    rw [suf_suf (by omega)] at m1 m2 m3
    have m4 := List.toFinset_card_le (suf (qq-2) u)
    exact ⟨D, b, m1, m2, by omega⟩
  refine treeBound_of_payers hc hl' (by omega) 2 (LongWord c qq) (ψ := 2*lam^4) le_rfl
    (fun h => by have := (h.facts hc hq h6).2; omega)
    (fun Ω u z Y Z P h => Late.sum_le hl' (by omega) Ω u z Y Z P h fun w hw =>
      ((h w hw).2.facts hc hq h6).2)
    (fun u e o hS ho hcard hinj hcase k f hk hf => ?_) fun u e o hS ho hcard hlong k => ?_
  · rcases hcase with hlong | ⟨w, t, u', z, Y, Z, P, g⟩
    · have hSq := List.toFinset_card_le ((suf (qq-1) u).map e)
      by_cases hdv : (((suf (qq-1) u).map e).length + 1) ∣ c (((suf (qq-1) u).map e).length + 1)
      swap
      · exact gap_return_of_not_dvd hc hl' hr hS ho (by omega) hdv hk hf
      obtain ⟨D, b, m1, m2, m3⟩ := hsplit u e hcard
      have m4 : (suf (qq-1) u).length = D.length + ((suf (qq-2) u).length + 1) := by
        conv_lhs => rw [m1]
        simp
      refine gap_return_of_dvd hc hl' hr hS ho hdv (D := D.map e) (b := e b)
        (S' := (suf (qq-2) u).map e) ?_ ?_ ?_ ?_ hk hf
      · conv_lhs => rw [m1]
        simp
      · intro h
        obtain ⟨x, hx, hxb⟩ := List.mem_map.mp h
        have := hinj x (by rw [m1]; simp [hx]) b (by rw [m1]; simp) hxb
        exact m2 (this ▸ hx)
      · rw [List.length_map]; omega
      · rw [List.length_map] at hdv
        rw [List.length_map, List.length_map]
        by_contra hn
        exact hlong ⟨hdv, by omega⟩
    · obtain ⟨T, t1, t2⟩ := (g.facts hc hq h6).1
      have hE : (Y ++ Z).length ≤ 1 := by
        have := g.second.len
        have := g.le
        rw [List.length_append]
        omega
      refine gap_return_second hc hl' hr hq hμ hS ho hcard (T := T.map e) (z := e z)
        (E := (Y ++ Z).map e) (by rw [t1]; simp) ?_ (by rwa [List.length_map]) hk hf
      intro h
      obtain ⟨x, hx, hxz⟩ := List.mem_map.mp h
      have := hinj x (by rw [t1]; simp [hx]) z (by rw [t1]; simp) hxz
      exact t2 (this ▸ hx)
  · obtain ⟨D, b, m1, m2, m3⟩ := hsplit u e hcard
    have h1 := hc.add_sub_le (show 1 ≤ qq - 1 by omega)
      (show qq - 1 ≤ (suf (qq-2) u).length + 1 by omega)
    have h2 := hc.lt (show 1 ≤ qq - 1 by omega)
    obtain ⟨h4, h5⟩ := hlong
    have hlen : ((suf (qq-1) u).map e).length = (suf (qq-1) u).length := List.length_map _
    obtain ⟨h7, h8⟩ := hd _ (by omega) h4
    refine gap_long hc hl' hl.mul_lt hS ho (by omega) (h7 2 (by omega)) (by rwa [hlen]) le_rfl
      (fun P => P-1) (fun P hP => ?_) (fun P Q hQ hP => ?_) (K := lam^3/(1-lam)) (fun M hM => ?_)
      hl.long_word (Or.inr (by rw [hcard]; exact hl.long_step)) k
    · have := hc.lt (show 1 ≤ P by omega)
      omega
    · have := hc.add_sub_le hQ (show Q ≤ P by omega)
      omega
    · refine sum_pow_le h0.le hl.lt_one M (fun P => P-1) 3 (fun a ha b hb h => ?_) fun P hP => ?_
      · have := hM a ha
        have := hM b hb
        omega
      · have := hM P hP
        omega

/-- Four or more letters with steps of at least 1, or three letters with steps of at least 2. -/
theorem treeBound_three_le {q : ℕ} [NeZero q] (hq : 4 ≤ q ∧ μ = 1 ∨ q = 3 ∧ μ = 2)
    (hc : MatchSeq c μ) (hd : ∀ N, c (q-1) + (q-1) ≤ N → N ∣ c N →
      (∀ p < N, 2 * p ≤ c p) ∧ LongStep c μ N) : TreeBound c (Fin q) α := by
  rcases hq with ⟨hq, rfl⟩ | ⟨rfl, rfl⟩
  · exact treeBound_of_longStep (β := Fin q) hc (by simpa using constants_large hq)
      (by simp; omega) (by simp; omega) (by simpa using hd)
  · exact treeBound_of_longStep (β := Fin 3) hc (by simpa using constants_three)
      (by simp) (by simp) (by simpa using hd)

/-- **All exponents** above 2 for four or more letters, and from 3 on for three letters. -/
theorem ExponentSeq.treeBound {a : ℝ} (h : ExponentSeq a c) {q : ℕ} [NeZero q]
    (hq : 4 ≤ q ∧ 1 ≤ a ∨ q = 3 ∧ 2 ≤ a) : TreeBound c (Fin q) α := by
  obtain ⟨μ, h1, h2, h3⟩ : ∃ μ : ℕ, 1 ≤ μ ∧ (μ:ℝ) ≤ a ∧ (4 ≤ q ∧ μ = 1 ∨ q = 3 ∧ μ = 2) := by
    rcases hq with ⟨hq, ha⟩ | ⟨hq, ha⟩
    · exact ⟨1, le_rfl, by exact_mod_cast ha, Or.inl ⟨hq, rfl⟩⟩
    · exact ⟨2, by omega, by exact_mod_cast ha, Or.inr ⟨hq, rfl⟩⟩
  have hc := h.matchSeq h1 h2
  refine treeBound_three_le h3 hc fun N hN hdN => h.longStep h1 h2 ?_ hdN
  have := hc.lt (show 1 ≤ q - 1 by omega)
  omega

end PowerFree
