module

public import PowerFree.Long

@[expose] public section

/-!
# The second payer

If `S` is long, the two shortest kinds of powers (`Short`) are too expensive for the first payer.
They are paid for at the first edge of the second period that writes a letter outside `S z`
(`Dec.second`). At such an edge the current word is `T z E` with `|E| ≤ 1`, and at most two words
are paid for there, each at a cost of at most `lam ^ 6` (`second_le`). This gives `TreeBound` for
all match sequences with steps at least 2 in which `N ∣ c N` implies `N + 1 ∣ c (N + 1)` for
large `N`, in particular for `c p = m p` with `m ≥ 2`.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (Forced suf suf_suffix suf_card suf_max suf_split suf_suf suf_run Fresh card_snoc
  card_mono run_letters run_unique first_out get_ne mid_left Path)

variable {α β : Type} {c : ℕ → ℕ} {μ : ℕ}

/-- The word `S` of `q - 1` letters after `u` is long, and the period `P` is at most `|S| + 3`. -/
def Short (c : ℕ → ℕ) (q : ℕ) (u : List α) (P : ℕ) : Prop :=
  ((suf (q-1) u).length + 1) ∣ c ((suf (q-1) u).length + 1) ∧
    c ((suf (q-2) u).length + 1) + (suf (q-2) u).length ≤ (suf (q-1) u).length ∧
    P ≤ (suf (q-1) u).length + 3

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

/-- The history at the second edge, and the letters left after a short power. -/
theorem Second.facts (hc : MatchSeq c 2) {q P : ℕ} (hq : 3 ≤ q) {w v u : List α} {t z : α}
    {Y Z : List α} (h : Second c q w v t u z Y Z P) (hd : Dec c q w u z Y P)
    (hs : Short c q u P) :
    (∃ T, suf (q-1) v = T ++ z :: (Y ++ Z) ∧ z ∉ T) ∧
      v.length + 1 + (c ((suf (q-1) v).length + 1) + 6) ≤ w.length := by
  obtain ⟨-, s2, s3⟩ := hs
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
    -- the oldest letter of `S` is no longer needed after `z`
    have h7 : (suf (q-1) v).length ≤ (suf (q-2) u).length + 1 + (Y ++ Z).length := by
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
    rw [List.length_append] at h7
    have a1 := hd.length
    have a2 := congrArg List.length h.pre
    simp only [List.length_append, List.length_cons] at a2
    have a3 := hc.add_mul_le (show 1 ≤ (suf (q-1) v).length + 1 by omega)
      (P - ((suf (q-1) v).length + 1))
    rw [show (suf (q-1) v).length + 1 + (P - ((suf (q-1) v).length + 1)) = P by omega] at a3
    have a4 := hc.add_sub_le (show 1 ≤ 2 by omega)
      (show 2 ≤ (suf (q-2) u).length + 1 by omega)
    have a5 := hc.step 1 le_rfl
    have a6 := hc.two_le
    norm_num at a5
    omega

variable [Fintype β] [Inhabited β] {lam : ℝ}

/-- **The fee of the second payer.** At most two short words are paid for at one edge. -/
theorem second_le (hc : MatchSeq c 2) (hl : Constants (Fintype.card β) 2 lam)
    (hq : 3 ≤ Fintype.card β) {n : ℕ} {v : List α} {t : α} (Ω : Finset (List α))
    (u : List α → List α) (z : List α → α) (Y Z : List α → List α) (P : List α → ℕ)
    (h : ∀ w ∈ Ω, Dec c (Fintype.card β) w (u w) (z w) (Y w) (P w) ∧ w.length ≤ n ∧
      Short c (Fintype.card β) (u w) (P w) ∧
      Second c (Fintype.card β) w v t (u w) (z w) (Y w) (Z w) (P w)) :
    ∑ w ∈ Ω, cost c β n w ≤ 2 * lam^6 *
      W c β (n - (v.length+1) - c ((suf (Fintype.card β - 1) v).length + 1)) := by
  set L := (suf (Fintype.card β - 1) v).length with hL
  have hcost : ∀ w ∈ Ω, cost c β n w ≤ lam^6 * W c β (n - (v.length+1) - c (L+1)) := by
    intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := h w hw
    have h5 := (h4.facts hc hq h1 h3).2
    rw [← hL] at h5
    have h6 := W_ratio (β := β) hc hl (k := n - (v.length+1) - c (L+1))
      (i := w.length - (v.length+1) - c (L+1)) (by omega)
    rw [show n - (v.length+1) - c (L+1) - (w.length - (v.length+1) - c (L+1)) = n - w.length
      by omega] at h6
    refine h6.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_le_pow_of_le_one hl.pos.le hl.lt_one.le (by omega)
  have hcard : Ω.card ≤ 2 := by
    have hrun : ∀ w ∈ Ω, ∀ y ∈ Y w ++ Z w,
        y ∈ suf (Fintype.card β - 1) (u w) ++ [z w] := by
      intro w hw y hy
      obtain ⟨h1, -, -, h4⟩ := h w hw
      rcases List.mem_append.mp hy with hy | hy
      · exact h1.old y hy
      · exact h4.old y hy
    rw [← card_range 2]
    refine card_le_card_of_injOn (fun w => (Y w).length + P w -
      ((suf (Fintype.card β - 1) (u w)).length + 2 + (Y w ++ Z w).length)) ?_ ?_
    · intro w hw
      obtain ⟨h1, -, h3, h4⟩ := h w hw
      have a1 := h4.len
      have a2 := h3.2.2
      simp only [coe_range, Set.mem_Iio, List.length_append]
      omega
    · intro w hw w' hw' heq
      obtain ⟨h1, -, h3, h4⟩ := h w hw
      obtain ⟨h1', -, h3', h4'⟩ := h w' hw'
      have e1 := h4.pre.symm.trans h4'.pre
      have l1 := run_unique (by omega) h1.fresh (hrun w hw) h1'.fresh e1
      have l2 := run_unique (by omega) h1'.fresh (hrun w' hw') h1.fresh e1.symm
      obtain ⟨e2, e3⟩ := List.append_inj' e1 (by simp only [List.length_cons]; omega)
      obtain ⟨e4, e5⟩ := List.cons.inj e3
      have a1 := h4.len
      have a2 := h3.2.2
      have a1' := h4'.len
      have a2' := h3'.2.2
      have a3 := congrArg List.length e5
      rw [← e2] at a1' a2'
      simp only [← e2, List.length_append] at a3 heq
      have hY : Y w = Y w' := (List.append_inj e5 (by omega)).1
      have hP : P w = P w' := by omega
      rw [← e2, ← e4, ← hY, ← hP] at h1'
      exact h1.unique h1'
  calc _ ≤ ∑ _w ∈ Ω, lam^6 * (W c β (n - (v.length+1) - c (L+1)) : ℝ) := sum_le_sum hcost
    _ = Ω.card * (lam^6 * W c β (n - (v.length+1) - c (L+1))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * (lam^6 * W c β (n - (v.length+1) - c (L+1))) := by
        have := hl.pos
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

/-- Conditions for the sequences with long words. The last one compares the fee for all powers
that are not short with the gap from period `|S| + 2`. -/
structure LongConstants (q : ℕ) (lam : ℝ) : Prop extends Constants q 2 lam where
  long_word : 1/((1 - lam^2) * (1 - q*lam^3)) - 1 - lam^2 - q*lam^3 +
    lam^2 * feeRate q 2 lam + (lam/(1-lam^2) + lam^3/(1-lam)) ≤ 1

/-- The part of `crossing` with periods at least `e + 3`. -/
theorem crossing_far_le (hc : MatchSeq c 2) (hl : LongConstants (Fintype.card β) lam) {e k : ℕ}
    (h : c (e+1) ≤ k) :
    ∑ x ∈ (crossingPairs c e k).filter (fun x => 2 ≤ x.1 + x.2),
        (W c β x.2 : ℝ) * W c β (k - (x.2 + c (e+1+x.1+x.2))) ≤
      (1/((1 - lam^2) * (1 - Fintype.card β*lam^3)) - 1 - lam^2 - Fintype.card β*lam^3) *
        W c β (k - c (e+1)) := by
  have h0 := hl.pos
  have h1 : lam^2 < 1 := pow_lt_one₀ h0.le hl.lt_one two_ne_zero
  have h2 : (Fintype.card β : ℝ) * lam^3 < 1 := hl.mul_lt
  set q := Fintype.card β with hq
  set M := (crossingPairs c e k).filter (fun x => 2 ≤ x.1 + x.2) with hM
  have h3 : ∑ x ∈ M, (lam^2)^x.1 * ((q:ℝ)*lam^3)^x.2 ≤
      1/((1 - lam^2) * (1 - q*lam^3)) - 1 - lam^2 - q*lam^3 := by
    have h4 := sum_pow_mul_pow_le (sq_nonneg lam) h1 (by positivity : (0:ℝ) ≤ q*lam^3) h2
      (M ∪ {(0,0), (1,0), (0,1)})
    rw [sum_union] at h4
    · have h5 : ∑ x ∈ ({(0,0), (1,0), (0,1)} : Finset (ℕ × ℕ)),
          (lam^2)^x.1 * ((q:ℝ)*lam^3)^x.2 = 1 + (lam^2 + q*lam^3) := by
        rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]
        simp
      rw [h5] at h4
      linarith
    · rw [disjoint_left]
      intro x hx hx'
      have := (mem_filter.mp hx).2
      simp only [mem_insert, mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl <;> simp at this
  calc _ ≤ ∑ x ∈ M, (lam^2)^x.1 * ((q:ℝ)*lam^3)^x.2 * W c β (k - c (e+1)) := by
        apply sum_le_sum
        rintro ⟨a, i⟩ hx
        have h3 := (mem_filter.mp (mem_filter.mp hx).1).2
        simp only at h3 ⊢
        have h4 := hc.add_mul_le (show 1 ≤ e + 1 by omega) (a+i)
        rw [← Nat.add_assoc] at h4
        have h5 := W_ratio (β := β) hc hl.toConstants (k := k - c (e+1))
          (i := i + c (e+1+a+i) - c (e+1)) (by omega)
        rw [show k - c (e+1) - (i + c (e+1+a+i) - c (e+1)) = k - (i + c (e+1+a+i)) by omega]
          at h5
        have h6 : lam^(i + c (e+1+a+i) - c (e+1)) ≤ lam^(2*a + 3*i) :=
          pow_le_pow_of_le_one h0.le hl.lt_one.le (by omega)
        have h7 : (W c β i : ℝ) ≤ (q:ℝ)^i := by exact_mod_cast W_le_pow (β := β) hc i
        calc _ ≤ (q:ℝ)^i * (lam^(2*a + 3*i) * W c β (k - c (e+1))) :=
              mul_le_mul h7 (h5.trans (mul_le_mul_of_nonneg_right h6 (by positivity)))
                (by positivity) (by positivity)
          _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
    _ = (∑ x ∈ M, (lam^2)^x.1 * ((q:ℝ)*lam^3)^x.2) * W c β (k - c (e+1)) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

/-- The gap at a second payer: `S = T z E` with `z ∉ T` and `|E| ≤ 1`. -/
theorem gap_return_second (hc : MatchSeq c 2) (hl : Constants (Fintype.card β) 2 lam)
    (hq : 3 ≤ Fintype.card β) {S T E : List β} {o z : β} (hS : Good c S) (ho : o ∉ S)
    (hcard : S.toFinset.card = Fintype.card β - 1) (hSz : S = T ++ z :: E) (hz : z ∉ T)
    (hE : E.length ≤ 1) {k : ℕ} {f : ℝ} (hk : c (S.length+1) ≤ k)
    (hf : FeeLe c β 2 lam (S.length+1) k f) :
    (F c (o :: S ++ [o]) k : ℝ) + f ≤ F c (S ++ [o]) k := by
  have hSl : Fintype.card β - 1 ≤ S.length := hcard ▸ List.toFinset_card_le S
  by_cases hd : (S.length+1) ∣ c (S.length+1)
  swap
  · exact gap_return_of_not_dvd hc hl hS ho (by omega) hd hk hf
  by_cases ha : ∃ a ∈ S, a ≠ z ∧ a ∉ E
  · obtain ⟨a, h1, h2, h3⟩ := ha
    exact gap_return_marked hc hl hS ho hd hSz hz hE h1 h2 h3 hk hf
  · -- then `S` is `e … e z e`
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
      by_contra hn
      have hTg : Good c T := by rw [hSz] at hS; exact hS.left
      refine hTg 0 1 ⟨one_pos, by omega, fun i hi => ?_⟩
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        hT _ (List.getElem_mem _), hT _ (List.getElem_mem _)]
    have := hc.step 1 le_rfl
    exact gap_return_of_dvd hc hl hS ho hd hSz (by simpa using hze) (by simp)
      (by simpa using (show T.length + 2 ≤ c 2 by norm_num at this; omega)) hk hf

/-- **Match sequences with long words.** -/
theorem treeBound_of_dvd_succ (hc : MatchSeq c 2) (hl : LongConstants (Fintype.card β) lam)
    (hq : 3 ≤ Fintype.card β)
    (hd : ∀ N, c (Fintype.card β - 1) + (Fintype.card β - 1) ≤ N → N ∣ c N →
      (N + 1) ∣ c (N + 1)) : TreeBound c β α := by
  intro choices n m hm hchoices htop
  have hl' := hl.toConstants
  have h0 := hl.pos
  rcases isEmpty_or_nonempty α with hα | hα
  · refine account hc hl' (by omega) hm hchoices htop id (fun w hw => ?_)
      fun u a _ _ => isEmptyElim a
    obtain ⟨-, z, -⟩ := hidden_dec hc (by omega) hw
    exact isEmptyElim z
  have hdec : ∀ w ∈ hidden c β choices n, ∃ u z Y P, Dec c (Fintype.card β) w u z Y P :=
    fun w hw => hidden_dec hc (by omega) hw
  choose! u z Y P hD using hdec
  have hsec : ∀ w ∈ hidden c β choices n,
      ∃ v t Z, Second c (Fintype.card β) w v t (u w) (z w) (Y w) Z (P w) :=
    fun w hw => (hD w hw).second hc (by omega)
  choose! v t Z hS using hsec
  let short : List α → Prop := fun w => Short c (Fintype.card β) (u w) (P w)
  refine account hc hl' (by omega) hm hchoices htop
    (fun w => if short w then v w ++ [t w] else u w ++ [z w]) (fun w hw => ?_) fun u₀ a hu hf => ?_
  · by_cases hs : short w
    · obtain ⟨R, h1, h2⟩ := (hS w hw).eq
      simp only [ite_eq_left hs]
      exact ⟨v w, t w, R, rfl, h1, h2, (hS w hw).fresh (by omega) (hD w hw)⟩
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
  set j := n - (u₀.length+1) with hj
  set L := (suf (Fintype.card β - 1) u₀).length with hL
  have h2 : ∀ w ∈ Ω.filter short, Dec c (Fintype.card β) w (u w) (z w) (Y w) (P w) ∧
      w.length ≤ n ∧ Short c (Fintype.card β) (u w) (P w) ∧
      Second c (Fintype.card β) w u₀ a (u w) (z w) (Y w) (Z w) (P w) := by
    intro w hw
    obtain ⟨hw, hs⟩ := mem_filter.mp hw
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    rw [ite_eq_left hs] at he
    obtain ⟨h3, h4⟩ := List.append_inj' he rfl
    have h5 := hS w hw
    rw [h3, (List.cons.inj h4).1] at h5
    exact ⟨hD w hw, (mem_hidden.mp hw).1, hs, h5⟩
  have h1 : ∀ w ∈ Ω.filter (fun w => ¬ short w), Dec c (Fintype.card β) w u₀ a (Y w) (P w) ∧
      w.length ≤ n ∧ Good c (a :: Y w) ∧ ¬ Short c (Fintype.card β) u₀ (P w) := by
    intro w hw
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
      rwa [h5] at hs
  have hfirst : ∑ w ∈ Ω.filter (fun w => ¬ short w), cost c β n w ≤ crossing c β (L+1) j := by
    have := first_le (β := β) hc (by omega) 0 (n := n) (u := u₀) (z := a) _ Y P (fun w hw =>
      ⟨(h1 w hw).1, (h1 w hw).2.1, (h1 w hw).2.2.1, (h1 w hw).1.len.trans' (by omega)⟩)
    simp only [Nat.zero_le, filter_true] at this
    exact this
  have hsplit := sum_filter_add_sum_filter_not Ω short (cost c β n)
  rw [← hsplit]
  rcases (Ω.filter short).eq_empty_or_nonempty with he | ⟨w₀, hw₀⟩
  · -- only the first payer
    rw [he, sum_empty, zero_add]
    have hfee : FeeLe c β 2 lam (L+1) j (∑ w ∈ Ω.filter (fun w => ¬ short w), cost c β n w) := by
      have h3 := feeLe_crossing (β := β) (k := j) hc hl' (show 1 ≤ L + 1 by omega)
      exact ⟨fun h => hfirst.trans (h3.1 h), fun h => hfirst.trans (h3.2 h)⟩
    refine pays_of_return hc hl' (by omega) hu hf hfee fun e o hSg ho hcard hinj => ?_
    have hlen : ((suf (Fintype.card β - 1) u₀).map e).length = L := List.length_map _
    have hLq : Fintype.card β - 1 ≤ L := by
      have := List.toFinset_card_le ((suf (Fintype.card β - 1) u₀).map e)
      omega
    have hnone : (F c (e o :: (suf (Fintype.card β - 1) u₀).map e ++ [e o]) j : ℝ) ≤
        F c ((suf (Fintype.card β - 1) u₀).map e ++ [e o]) j := by
      exact_mod_cast F_append [e o] ((suf (Fintype.card β - 1) u₀).map e ++ [e o]) j
    rcases Nat.lt_or_ge j (c (L+1)) with hjL | hjL
    · have := hfee.1 hjL
      linarith
    by_cases hdv : (L+1) ∣ c (L+1)
    swap
    · exact gap_return_of_not_dvd hc hl' hSg ho (by omega) (by rwa [hlen]) (by rwa [hlen])
        (by rwa [hlen])
    obtain ⟨-, hS'⟩ := hf
    obtain ⟨D, b, m1, m2, m3⟩ := suf_split (m := Fintype.card β - 2)
      (u := suf (Fintype.card β - 1) u₀) (by
        have : ((suf (Fintype.card β - 1) u₀).map e).toFinset.card ≤
            (suf (Fintype.card β - 1) u₀).toFinset.card := by
          rw [List.toFinset_map]; exact card_image_le
        omega)
    rw [suf_suf (by omega)] at m1 m2 m3
    have m4 := List.toFinset_card_le (suf (Fintype.card β - 2) u₀)
    have m5 : L = D.length + ((suf (Fintype.card β - 2) u₀).length + 1) := by
      rw [hL]
      conv_lhs => rw [m1]
      simp
    by_cases hlong : c ((suf (Fintype.card β - 2) u₀).length + 1) +
        (suf (Fintype.card β - 2) u₀).length ≤ L
    swap
    · refine gap_return_of_dvd hc hl' hSg ho (by rwa [hlen])
        (D := D.map e) (b := e b) (S' := (suf (Fintype.card β - 2) u₀).map e) ?_ ?_ ?_ ?_
        (by rwa [hlen]) (by rwa [hlen])
      · conv_lhs => rw [m1]
        simp
      · intro h
        obtain ⟨x, hx, hxb⟩ := List.mem_map.mp h
        have := hinj x (by rw [m1]; simp [hx]) b (by rw [m1]; simp) hxb
        exact m2 (this ▸ hx)
      · rw [List.length_map]; omega
      · rw [List.length_map, List.length_map]; omega
    -- a long word: only periods from `|S| + 4` on are left
    have hfar := first_le (β := β) hc (by omega) 2 (n := n) (u := u₀) (z := a) _ Y P (fun w hw =>
      ⟨(h1 w hw).1, (h1 w hw).2.1, (h1 w hw).2.2.1, by
        have h3 := (h1 w hw).2.2.2
        by_contra hn
        exact h3 ⟨hdv, hlong, by omega⟩⟩)
    rw [← hL, ← hj] at hfar
    rcases Nat.lt_or_ge j (c (L+2)) with hj2 | hj2
    · rw [sum_eq_zero (s := (crossingPairs c (L+1) j).filter _)] at hfar
      · linarith
      · intro x hx
        exfalso
        have h3 := (mem_filter.mp (mem_filter.mp hx).1).2
        have h4 := hc.add_sub_le (show 1 ≤ L + 2 by omega)
          (show L + 2 ≤ L + 1 + 1 + x.1 + x.2 by omega)
        omega
    · have h3 := hfar.trans (crossing_far_le (β := β) (e := L+1) hc hl hj2)
      have h4 := hc.add_sub_le (show 1 ≤ Fintype.card β - 1 by omega)
        (show Fintype.card β - 1 ≤ (suf (Fintype.card β - 2) u₀).length + 1 by omega)
      have h5 := gap_return_twice hc hl' hSg ho (by omega) (k := j)
        (by rw [hlen]; exact hd (L+1) (by omega) hdv) (by rwa [hlen])
      rw [hlen] at h5
      have h6 := mul_le_mul_of_nonneg_right hl.long_word
        (Nat.cast_nonneg (α := ℝ) (W c β (j - c (L+2))))
      rw [show L + 1 + 1 = L + 2 from rfl] at h3
      linarith
  · -- a second payer
    obtain ⟨g1, g2, g3, g4⟩ := h2 w₀ hw₀
    obtain ⟨⟨T, t1, t2⟩, t3⟩ := g4.facts hc hq g1 g3
    rw [← hL] at t3
    have hjL : c (L+1) ≤ j := by omega
    have hrecv := second_le hc hl' hq (n := n) (Ω.filter short) u z Y Z P h2
    rw [← hL, ← hj] at hrecv
    have hfee : FeeLe c β 2 lam (L+1) j (∑ w ∈ Ω.filter short, cost c β n w +
        ∑ w ∈ Ω.filter (fun w => ¬ short w), cost c β n w) := by
      refine ⟨fun h => by omega, fun h => ?_⟩
      have h3 := hfirst.trans (crossing_le hc hl' (by omega) h)
      unfold feeBound
      linarith
    refine pays_of_return hc hl' (by omega) hu hf hfee fun e o hSg ho hcard hinj => ?_
    have hE : (Y w₀ ++ Z w₀).length ≤ 1 := by
      have := g4.len
      have := g3.2.2
      rw [List.length_append]
      omega
    refine gap_return_second hc hl' hq hSg ho hcard (T := T.map e) (z := e (z w₀))
      (E := (Y w₀ ++ Z w₀).map e) (by rw [t1]; simp) ?_ (by rwa [List.length_map])
      (by rwa [List.length_map]) (by rwa [List.length_map])
    intro h
    obtain ⟨x, hx, hxz⟩ := List.mem_map.mp h
    have := hinj x (by rw [t1]; simp [hx]) (z w₀) (by rw [t1]; simp) hxz
    exact t2 (this ▸ hx)

/-! ## Constants, and powers with an integer exponent -/

theorem constants_long {q : ℕ} (hq : 3 ≤ q) : LongConstants q (1/((q:ℝ) - 1/2)) := by
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1/((q:ℝ) - 1/2) := ⟨_, rfl⟩
  rw [← hx]
  have hb : (0:ℝ) < q - 1/2 := by linarith
  have h0 : 0 < x := by rw [hx]; positivity
  have hqx : (q:ℝ) * x = 1 + 1/2 * x := by
    have : x * (q - 1/2) = 1 := by rw [hx]; exact one_div_mul_cancel hb.ne'
    linear_combination this
  have h1 : x ≤ 2/5 := by nlinarith
  have hinv : 1/x = q - 1/2 := by rw [hx, one_div_one_div]
  have hx2 : x^2 ≤ 4/25 := by nlinarith
  have hx3 : x^3 ≤ 8/125 := by
    calc x^3 = x^2 * x := by ring
      _ ≤ 4/25 * (2/5) := mul_le_mul hx2 h1 h0.le (by norm_num)
      _ = _ := by norm_num
  have hx6 : x^6 ≤ (8/125)^2 := by
    calc x^6 = (x^3)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hx3 2
  have hq0 : 0 < (q:ℝ) * x^3 := by positivity
  have hρ : (q:ℝ) * x^3 ≤ 24/125 := by
    have : (q:ℝ) * x^3 = x^2 + 1/2 * x^3 := by
      calc _ = q * x * x^2 := by ring
        _ = _ := by rw [hqx]; ring
    linarith
  -- `g` is the double geometric sum
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1/((1-x^2) * (1 - q*x^3)) := ⟨_, rfl⟩
  have hpos : 0 < (1-x^2) * (1 - q*x^3) := mul_pos (by linarith) (by linarith)
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have hg1 : g ≤ 3125/2121 := by
    rw [hg, div_le_iff₀ hpos]
    have : (21/25:ℝ) * (101/125) ≤ (1-x^2) * (1 - q*x^3) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  have hfr : feeRate q 2 x = x^2 * g := by
    rw [hg]; unfold feeRate; rw [mul_one_div]
  have hφ : feeRate q 2 x ≤ 4/25 * (3125/2121) := by
    rw [hfr]; exact mul_le_mul hx2 hg1 hg0 (by norm_num)
  have hφ0 : 0 ≤ feeRate q 2 x := by rw [hfr]; positivity
  have hB : feeBound q 2 x ≤ 4/25 * (3125/2121) + 2 * (8/125)^2 := by
    unfold feeBound
    linarith
  have hB0 : 0 ≤ feeBound q 2 x := by
    unfold feeBound
    positivity
  have h2 : x/(1-x^2) ≤ 10/21 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h3 : x^3/(1-x) ≤ 8/75 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h4 : x^2 * feeRate q 2 x ≤ 4/25 * (4/25 * (3125/2121)) :=
    mul_le_mul hx2 hφ hφ0 (by norm_num)
  refine ⟨⟨h0, by linarith, ?_, show (q:ℝ) * x^3 < 1 by linarith, ?_, ?_⟩, ?_⟩
  · rw [hinv]
    linarith
  · have h5 : x^2 * feeBound q 2 x ≤ 4/25 * (4/25 * (3125/2121) + 2 * (8/125)^2) :=
      mul_le_mul hx2 hB hB0 (by norm_num)
    norm_num at h4 h5 hφ ⊢
    linarith
  · norm_num at h4 hB ⊢
    linarith
  · -- the double sum without its first three terms
    have h5 : g - 1 - x^2 - q*x^3 ≤ (3125/2121 - 1) * (4/25 + 24/125) := by
      have h6 : g * ((1-x^2) * (1 - q*x^3)) = 1 := by
        rw [hg, one_div, inv_mul_cancel₀ hpos.ne']
      have h7 : g - 1 - x^2 - q*x^3 = (g-1) * (x^2 + q*x^3) - g * (x^2 * (q*x^3)) := by
        linear_combination h6
      have h8 : 0 ≤ g * (x^2 * (q*x^3)) := by positivity
      have h9 : (g-1) * (x^2 + q*x^3) ≤ (3125/2121 - 1) * (4/25 + 24/125) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      linarith
    rw [← hg]
    norm_num at h4 h5 ⊢
    linarith

theorem matchSeq_mul {m : ℕ} (hm : 2 ≤ m) : MatchSeq (fun p => m * p) 2 :=
  ⟨by omega, by simpa using hm, fun p _ => by rw [Nat.mul_succ]; omega⟩

theorem treeBound_mul {q m : ℕ} [NeZero q] (hq : 3 ≤ q) (hm : 2 ≤ m) :
    TreeBound (fun p => m * p) (Fin q) α :=
  treeBound_of_dvd_succ (matchSeq_mul hm) (by simpa using constants_long hq) (by simpa using hq)
    fun N _ _ => Nat.dvd_mul_left _ _

end PowerFree
