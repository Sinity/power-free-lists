module

public import PowerFree.TwoGaps
public import PowerFree.TwoLetters

@[expose] public section

/-!
# Two letters: the payers

The first payer pays for all words, except if its run `S` has three letters and `c 4 = 12`. Then the
words of period at most 7 are paid for at the first letter `t` of the second period outside `S z`.
If the run before `t` has three letters, the letter after `t` pays instead (`Late.turn`). So a run
of one or two letters receives at most four words of each kind.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (suf suf_suffix suf_card suf_max card_snoc card_mono suf_snoc_fresh Fresh)

variable {α : Type} {c c₀ : ℕ → ℕ} {K Q : ℕ}

/-! ## Covered fees -/

section Covered
variable (h : Class c c₀ K Q) {S : List (Fin 2)} {o : Fin 2}
include h

theorem Class.run_length (hS : Good c S) (ho : o ∉ S) : S.length ≤ 3 := by
  rw [← h.one]
  refine hS.length_le (a := o + 1) fun x hx => ?_
  exact fin_two_ne x o (by rintro rfl; exact ho hx)

omit h in
theorem rename_run (ho : o ∉ S) : ∃ σ : Fin 2 ≃ Fin 2, S.map σ = List.replicate S.length 0 ∧
    σ o = 1 ∧ ∀ y ∈ S, σ y = 0 := by
  have h1 : ∀ x o : Fin 2, x ≠ o → (Equiv.swap (o+1) 0) x = 0 := by decide
  have h2 : ∀ o : Fin 2, (Equiv.swap (o+1) 0) o = 1 := by decide
  have h3 : ∀ y ∈ S, (Equiv.swap (o+1) 0) y = 0 := fun y hy =>
    h1 y o (by rintro rfl; exact ho hy)
  refine ⟨Equiv.swap (o+1) 0, List.eq_replicate_iff.mpr ⟨List.length_map _, fun b hb => ?_⟩,
    h2 o, h3⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  exact h3 y hy

theorem Class.covered_return (hS : Good c S) (ho : o ∉ S) (hL : 1 ≤ S.length) {j : ℕ} {f : ℝ}
    (hf : FeeOk c c₀ S.length j f) : (F c (o :: S ++ [o]) j : ℝ) + f ≤ F c (S ++ [o]) j := by
  obtain ⟨σ, s1, s2, -⟩ := rename_run ho
  have h1 := h.gap_return hL (h.run_length hS ho) hf
  rw [← F_perm σ (o :: S ++ [o]), ← F_perm σ (S ++ [o])]
  simpa [run, s1, s2] using h1

theorem Class.covered_same (hS : Good c S) (ho : o ∉ S) {y : Fin 2} (hy : y ∈ S) {j : ℕ} {f : ℝ}
    (hf : FeeOk c c₀ S.length j f) : (F c (S ++ [y]) j : ℝ) + f ≤ F c (S ++ [o]) j := by
  have hL : 1 ≤ S.length := List.length_pos_of_mem hy
  have h3 := h.run_length hS ho
  rcases Nat.lt_or_ge 2 S.length with h2 | h2
  · -- four equal letters
    have h4 : ¬ Good c (S ++ [y]) := by
      intro hg
      have := hg.length_le (a := y) fun x hx => ?_
      · rw [h.one, List.length_append, List.length_singleton] at this
        omega
      · rcases List.mem_append.mp hx with hx | hx
        · rw [fin_two_ne x o (by rintro rfl; exact ho hx),
            fin_two_ne y o (by rintro rfl; exact ho hy)]
        · exact List.mem_singleton.mp hx
    have h5 := h.covered_return hS ho hL hf
    rw [F_bad h4, Nat.cast_zero]
    have : (0:ℝ) ≤ F c (o :: S ++ [o]) j := Nat.cast_nonneg _
    linarith
  · obtain ⟨σ, s1, s2, s3⟩ := rename_run ho
    have h1 := h.gap_same hL h2 hf
    rw [← F_perm σ (S ++ [y]), ← F_perm σ (S ++ [o])]
    simpa [run, s1, s2, s3 y hy] using h1

theorem Class.oldLe : OldLe c (Fin 2) := by
  intro S y o hS ho hy k
  have h1 := h.covered_same hS ho hy (j := k) (f := 0)
    ⟨fun _ => le_rfl, fun _ _ => by rw [mul_zero]; positivity, fun _ _ _ _ => Nat.cast_nonneg _,
      fun _ _ _ _ => le_rfl⟩
  rw [add_zero] at h1
  exact_mod_cast h1

theorem Class.pays {u : List α} {a : α} (hu : Good c u) (hf : Fresh 2 u a) {j : ℕ} {f : ℝ}
    (hfee : FeeOk c c₀ (suf 1 u).length j f) : Pays c (Fin 2) u j f := by
  refine pays_of_gaps (a := a) (by simp) hu (by simpa using hf) (fun S y o hl hS ho hy => ?_)
    fun e o hS ho hcard _ => ?_
  · simp only [Fintype.card_fin, Nat.add_one_sub_one] at hl
    exact h.covered_same hS ho hy (by rwa [hl])
  · simp only [Fintype.card_fin, Nat.add_one_sub_one] at hS ho hcard ⊢
    refine h.covered_return (S := (suf 1 u).map e) (o := e o) hS ho ?_ (by rwa [List.length_map])
    by_contra hn
    rw [List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp (Nat.lt_of_not_le hn))] at hcard
    simp at hcard

end Covered

/-! ## The second and the third payer -/

/-- The run after `u` has three letters and `4 ∣ c 4`. -/
def LongRun (c : ℕ → ℕ) (u : List α) : Prop := (suf 1 u).length = 3 ∧ c 4 = 12

theorem suf_one_pos {v : List α} {t : α} (h : Fresh 2 v t) : 1 ≤ (suf 1 v).length := by
  obtain ⟨-, -, -, -, h1, -, -⟩ := h.split (by omega)
  have := List.toFinset_card_le (suf 1 v)
  simp only [Nat.add_one_sub_one] at h1
  omega

section LatePayers
variable {w v u : List α} {t z : α} {Y Z : List α} {P : ℕ}

theorem Late.lengths (hw : Late c 2 (LongRun c) 3 w v t u z Y Z P) :
    v.length = u.length + 1 + Y.length + Z.length ∧ w.length = u.length + 1 + Y.length + c P ∧
      5 + Y.length + Z.length ≤ P ∧ P ≤ 7 := by
  have h1 := hw.dec.length
  have h2 := congrArg List.length hw.second.pre
  have h3 := hw.second.len
  have h4 := hw.le
  have h5 := hw.isLong.1
  simp only [List.length_append, List.length_cons, Nat.add_one_sub_one] at h2 h3 h4
  omega

/-- The letters left if the second payer pays. -/
theorem Late.left_second (h : Class c c₀ K Q) (hw : Late c 2 (LongRun c) 3 w v t u z Y Z P)
    (h2 : (suf 1 v).length ≤ 2) :
    v.length + 1 + (c ((suf 1 v).length + 1) + if (suf 1 v).length = 1 then 7 else 6) ≤
      w.length := by
  obtain ⟨a1, a2, a3, a4⟩ := hw.lengths
  have a5 := hw.run
  have a6 := suf_one_pos (hw.second.fresh (by omega) hw.dec)
  rw [List.length_append] at a5
  have hK := h.four
  have e4 : c₀ 4 = 12 := (h.eq 4 (by omega) hK).symm.trans hw.isLong.2
  obtain ⟨b2, b3, b5, b6, b7, -⟩ := h.long e4
  have e2 := h.eq 2 (by omega) (by omega)
  have e3 := h.eq 3 (by omega) (by omega)
  have l5 := h.le 5 (by omega)
  have l6 := h.le 6 (by omega)
  have l7 := h.le 7 (by omega)
  have hP : P = 5 ∨ P = 6 ∨ P = 7 := by omega
  have hL : (suf 1 v).length = 1 ∨ (suf 1 v).length = 2 := by omega
  rcases hL with hL | hL <;> rw [hL] at a5 ⊢ <;> norm_num <;> rcases hP with rfl | rfl | rfl <;>
    omega

/-- If the run before `t` has three letters, the letter after `t` is fresh, and the run before it is
`t`. -/
theorem Late.turn (h : Class c c₀ K Q) (hw : Late c 2 (LongRun c) 3 w v t u z Y Z P)
    (h2 : ¬ (suf 1 v).length ≤ 2) :
    ∃ a R, w = v ++ [t] ++ [a] ++ R ∧ R ≠ [] ∧ Fresh 2 (v ++ [t]) a ∧
      (suf 1 (v ++ [t])).length = 1 ∧ (v ++ [t]).length + 1 + (c 2 + 10) ≤ w.length := by
  obtain ⟨a1, a2, a3, a4⟩ := hw.lengths
  have a5 := hw.run
  rw [List.length_append] at a5
  obtain rfl : P = 7 := by omega
  have hK := h.four
  have e4 : c₀ 4 = 12 := (h.eq 4 (by omega) hK).symm.trans hw.isLong.2
  obtain ⟨b2, -, -, -, b7, -⟩ := h.long e4
  have e2 := h.eq 2 (by omega) (by omega)
  have l7 := h.le 7 (by omega)
  have hvt := hw.second.fresh (by omega) hw.dec
  obtain ⟨-, -, -, -, f3, f4, -⟩ := hvt.split (by omega)
  obtain ⟨-, -, -, -, -, g4, -⟩ := hw.dec.fresh.split (by omega)
  simp only [Nat.add_one_sub_one] at f3 f4 g4
  have hnew := hw.second.new
  simp only [Nat.add_one_sub_one, List.mem_append, List.mem_singleton, not_or] at hnew
  -- the letter after `t`
  obtain ⟨X, hX⟩ := suf_suffix 1 u
  have hXl := congrArg List.length hX
  rw [List.length_append, hw.isLong.1] at hXl
  obtain ⟨a, ha⟩ : ∃ a, (suf 1 u)[0]? = some a :=
    ⟨_, List.getElem?_eq_getElem (by rw [hw.isLong.1]; omega)⟩
  have haS : a ∈ suf 1 u := List.mem_of_getElem? ha
  have hwa : w[v.length + 1]? = some a := by
    obtain ⟨R, r1, r2, r3⟩ := hw.dec.eq
    have r4 := r3 (Z.length + 1) (Nat.zero_le _) (by omega)
    have r5 : (u ++ z :: Y).length = u.length + 1 + Y.length := by
      rw [List.length_append, List.length_cons]; omega
    rw [r5, show u.length + 1 + Y.length + (Z.length + 1) - 7 = X.length by omega] at r4
    rw [r1, List.getElem?_append_right (by omega), r5,
      show v.length + 1 - (u.length + 1 + Y.length) = Z.length + 1 by omega, r4]
    rw [List.append_assoc, ← hX, List.append_assoc, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_append_left (by rw [hw.isLong.1]; omega), ha]
  obtain ⟨R, r1, r2⟩ := hw.second.eq
  have r3 : R[0]? = some a := by
    rw [r1, List.getElem?_append_right (by simp)] at hwa
    simpa using hwa
  obtain ⟨R', rfl⟩ : ∃ R', R = a :: R' := by
    cases R with
    | nil => simp at r3
    | cons b R' =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at r3
      exact ⟨R', by rw [r3]⟩
  -- the run before `t` consists of letters `z`
  have hzv : z ∈ suf 1 v := by
    have h3 : z :: (Y ++ Z) <:+ suf 1 v := by
      refine List.suffix_of_suffix_length_le (l₃ := v) ?_ (suf_suffix 1 v) (by
        rw [List.length_cons, List.length_append]; omega)
      rw [hw.second.pre]
      exact List.suffix_append _ _
    exact h3.subset (by simp)
  have haz : a ≠ z := by rintro rfl; exact g4 haS
  have hav : a ∉ suf 1 v := by
    intro h3
    have := card_le_one.mp f3.le a (List.mem_toFinset.mpr h3) z (List.mem_toFinset.mpr hzv)
    exact haz this
  have hat : a ≠ t := by rintro rfl; exact hnew.1 haS
  have hs2 := suf_snoc_fresh (by omega) hvt
  simp only [Nat.add_one_sub_one] at hs2
  have hs1 : suf 1 (v ++ [t]) = [t] := by
    have h3 := suf_snoc_fresh (q := 1) le_rfl (u := v) (z := t) ⟨f3, f4⟩
    have h4 : suf 0 v = [] := by
      have := suf_card 0 v
      rwa [Nat.le_zero, card_eq_zero, List.toFinset_eq_empty_iff] at this
    rw [h3, Nat.sub_self, h4, List.nil_append]
  refine ⟨a, R', by rw [r1]; simp, ?_, ⟨?_, ?_⟩, by rw [hs1]; rfl, ?_⟩
  · rintro rfl
    have := congrArg List.length r1
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  · rw [hs2, card_snoc f4, f3]
  · rw [hs2, List.mem_append, List.mem_singleton]
    exact not_or.mpr ⟨hav, hat⟩
  · rw [List.length_append, List.length_singleton]
    omega

end LatePayers

/-! ## The fee at one edge -/

theorem Class.received_le (h : Class c c₀ K Q) {n s N e k : ℕ} (Ω : Finset (List α))
    (h4 : Ω.card ≤ 4) (hw : ∀ w ∈ Ω, w.length ≤ n ∧ s + (N + e) ≤ w.length) (hk : n - s = k + N) :
    (10:ℝ)^9 * ∑ w ∈ Ω, cost c (Fin 2) n w ≤ unit 4 e * W c (Fin 2) k := by
  have h1 : ∀ w ∈ Ω, cost c (Fin 2) n w ≤ (4/7)^e * W c (Fin 2) k := by
    intro w hwΩ
    obtain ⟨a1, a2⟩ := hw w hwΩ
    have a3 := (h.slow k).step.ratio (i := w.length - (s + N)) (by omega)
    rw [show k - (w.length - (s + N)) = n - w.length by omega] at a3
    exact a3.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity))
  have h2 := unit_ge 4 e
  calc _ ≤ (10:ℝ)^9 * (4 * ((4/7)^e * W c (Fin 2) k)) := by
        refine mul_le_mul_of_nonneg_left ((sum_le_sum h1).trans ?_) (by positivity)
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4) (by positivity)
    _ = (10:ℝ)^9 * ((4:ℕ) * (4/7)^e) * W c (Fin 2) k := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

theorem sum_cost_eq_zero {n s m : ℕ} {Ω : Finset (List α)}
    (hw : ∀ w ∈ Ω, w.length ≤ n ∧ s + m ≤ w.length) (hn : n - s < m) :
    ∑ w ∈ Ω, cost c (Fin 2) n w = 0 := by
  refine sum_eq_zero fun w hwΩ => ?_
  have := hw w hwΩ
  omega

/-- The fees of all payers at one edge: `A` comes from second payers, `B` from third payers. -/
theorem Class.feeOk (h : Class c c₀ K Q) {n : ℕ} {u : List α} (hL : 1 ≤ (suf 1 u).length)
    (hL3 : (suf 1 u).length ≤ 3) {m₀ : ℕ} (hm3 : LongRun c u → m₀ = 3)
    (hm0 : ¬ LongRun c u → m₀ = 0) (A B : Finset (List α)) (hA4 : A.card ≤ 4) (hB4 : B.card ≤ 4)
    (hA : ∀ w ∈ A, c 4 = 12 ∧ (suf 1 u).length ≤ 2 ∧ w.length ≤ n ∧ u.length + 1 +
      (c ((suf 1 u).length + 1) + if (suf 1 u).length = 1 then 7 else 6) ≤ w.length)
    (hB : ∀ w ∈ B, c 4 = 12 ∧ (suf 1 u).length = 1 ∧ w.length ≤ n ∧
      u.length + 1 + (c 2 + 10) ≤ w.length) :
    FeeOk c c₀ (suf 1 u).length (n - (u.length+1))
      (∑ w ∈ A, cost c (Fin 2) n w + ∑ w ∈ B, cost c (Fin 2) n w +
        firstFee c (Fin 2) m₀ ((suf 1 u).length + 1) (n - (u.length+1))) := by
  have hK := h.four
  have e4 := h.eq 4 (by omega) hK
  obtain ⟨L, hLu⟩ : ∃ L, L = (suf 1 u).length := ⟨_, rfl⟩
  unfold LongRun at hm3 hm0
  rw [← hLu] at hL hL3 hA hB hm3 hm0 ⊢
  have eN := h.eq (L+1) (by omega) (by omega)
  set j := n - (u.length+1) with hj
  have hA' : j < c (L+1) + 6 → ∑ w ∈ A, cost c (Fin 2) n w = 0 := fun hlt =>
    sum_cost_eq_zero (s := u.length+1) (m := c (L+1) + 6) (fun w hw => by
      obtain ⟨-, -, a3, a4⟩ := hA w hw
      split at a4 <;> omega) hlt
  have hB' : j < c (L+1) + 10 → ∑ w ∈ B, cost c (Fin 2) n w = 0 := fun hlt =>
    sum_cost_eq_zero (s := u.length+1) (m := c (L+1) + 10) (fun w hw => by
      obtain ⟨-, a2, a3, a4⟩ := hB w hw
      rw [show L + 1 = 2 by omega]
      omega) hlt
  have hfirst := firstFee_le (c := c) (β := Fin 2) m₀ (L+1) j
  refine ⟨fun hlt => ?_, fun k hk => ?_, fun hs k hk hjk => ?_, fun hl k hk hjk => ?_⟩
  · rw [hA' (by omega), hB' (by omega)]
    rw [crossing_eq_zero h.seq (by omega) hlt.le] at hfirst
    linarith
  · have h1 := firstFee_le_rate (m₀ := m₀) h.toKnown (h.slow k).step
      (show 1 ≤ L + 1 by omega) (le_refl (c (L+1)))
    rw [← hk] at h1
    have h2 : (10:ℝ)^9 * (∑ w ∈ A, cost c (Fin 2) n w + ∑ w ∈ B, cost c (Fin 2) n w) ≤
        received c₀ L * W c (Fin 2) k := by
      by_cases h12 : c 4 = 12
      · unfold received
        rw [ite_eq_left (e4 ▸ h12)]
        have h3 : L = 1 ∨ L = 2 ∨ L = 3 := by omega
        rcases h3 with rfl | rfl | rfl
        · have b1 := h.received_le (e := 7) A hA4 (fun w hw => (hA w hw).2.2) hk
          have b2 := h.received_le (e := 10) B hB4 (fun w hw => (hB w hw).2.2) hk
          simp only [ite_true]
          push_cast
          linarith
        · have b1 := h.received_le (e := 6) A hA4 (fun w hw => (hA w hw).2.2) hk
          have b2 : B = ∅ := eq_empty_of_forall_notMem fun w hw => by
            have := (hB w hw).2.1
            omega
          rw [b2, sum_empty, add_zero]
          simpa using b1
        · have b1 : A = ∅ := eq_empty_of_forall_notMem fun w hw => by
            have := (hA w hw).2.1
            omega
          have b2 : B = ∅ := eq_empty_of_forall_notMem fun w hw => by
            have := (hB w hw).2.1
            omega
          rw [b1, b2]
          simp
      · have b1 : A = ∅ := eq_empty_of_forall_notMem fun w hw => h12 (hA w hw).1
        have b2 : B = ∅ := eq_empty_of_forall_notMem fun w hw => h12 (hB w hw).1
        rw [b1, b2]
        simp only [sum_empty, add_zero, mul_zero]
        positivity
    have h3 : m₀ = if L = 3 ∧ c₀ 4 = 12 then 3 else 0 := by
      split
      · rename_i h3
        exact hm3 ⟨h3.1, e4.trans h3.2⟩
      · rename_i h3
        exact hm0 fun h4 => h3 ⟨h4.1, e4 ▸ h4.2⟩
    unfold feeAt
    rw [← h3, ← eN]
    push_cast
    linarith
  · rw [hA' (by omega), hB' (by omega)]
    have h1 := h.feeSmall_le (show 1 ≤ L + 1 by omega) (by omega) hk
    rw [← hjk] at h1
    linarith
  · have h1 : A = ∅ := eq_empty_of_forall_notMem fun w hw => by
      have := (hA w hw).2.1
      omega
    have h2 : B = ∅ := eq_empty_of_forall_notMem fun w hw => by
      have := (hB w hw).2.1
      omega
    obtain ⟨rfl, h12⟩ := hl
    obtain ⟨-, -, -, -, -, b8⟩ := h.long h12
    rw [h1, h2, hm3 ⟨rfl, e4.trans h12⟩, firstFee_eq_zero]
    · simp
    · intro m hm
      have h2 := h.seq.add_mul_le (show 1 ≤ 8 by omega) (m-4)
      have h3 := h.le 8 (by omega)
      rw [show 8 + (m-4) = 3 + 1 + m by omega] at h2
      have h4 : c (3+1) = 12 := e4.trans h12
      omega

/-! ## The accounting -/

theorem Class.treeBound (h : Class c c₀ K Q) : TreeBound c (Fin 2) α := by
  have hc := h.seq
  have hq : 1 ≤ Fintype.card (Fin 2) := by simp
  intro choices n m₀ hm hchoices htop
  rcases isEmpty_or_nonempty α with hα | hα
  · refine account h.oldLe hq hm hchoices htop id (fun w hw => ?_) fun u a _ _ => isEmptyElim a
    obtain ⟨-, z, -⟩ := hidden_dec hc hq hw
    exact isEmptyElim z
  have hdec : ∀ w ∈ hidden c (Fin 2) choices n, ∃ u z Y P, Dec c 2 w u z Y P :=
    fun w hw => by simpa only [Fintype.card_fin] using hidden_dec hc hq hw
  choose! u z Y P hD using hdec
  have hsec : ∀ w ∈ hidden c (Fin 2) choices n,
      ∃ v t Z, Second c 2 w v t (u w) (z w) (Y w) Z (P w) :=
    fun w hw => (hD w hw).second hc (by omega)
  choose! v t Z hS using hsec
  let short : List α → Prop := fun w => LongRun c (u w) ∧ P w ≤ (suf 1 (u w)).length + 1 + 3
  let direct : List α → Prop := fun w => (suf 1 (v w)).length ≤ 2
  have hlate : ∀ w ∈ hidden c (Fin 2) choices n, short w →
      Late c 2 (LongRun c) 3 w (v w) (t w) (u w) (z w) (Y w) (Z w) (P w) :=
    fun w hw hs => ⟨hD w hw, hS w hw, hs.1, hs.2⟩
  have hturn : ∀ w ∈ hidden c (Fin 2) choices n, short w ∧ ¬ direct w →
      ∃ a R, w = v w ++ [t w] ++ [a] ++ R ∧ R ≠ [] ∧ Fresh 2 (v w ++ [t w]) a ∧
        (suf 1 (v w ++ [t w])).length = 1 ∧ (v w ++ [t w]).length + 1 + (c 2 + 10) ≤ w.length :=
    fun w hw hs => (hlate w hw hs.1).turn h hs.2
  choose! b R hT using hturn
  let pay : List α → List α := fun w => if short w then
    if direct w then v w ++ [t w] else v w ++ [t w] ++ [b w] else u w ++ [z w]
  refine account h.oldLe hq hm hchoices htop pay (fun w hw => ?_) fun u₀ a hu hf => ?_
  · simp only [pay, Fintype.card_fin]
    by_cases hs : short w
    · by_cases hd : direct w
      · obtain ⟨R, h1, h2⟩ := (hS w hw).eq
        rw [ite_eq_left hs, ite_eq_left hd]
        exact ⟨v w, t w, R, rfl, h1, h2, (hS w hw).fresh (by omega) (hD w hw)⟩
      · obtain ⟨h1, h2, h3, -⟩ := hT w hw ⟨hs, hd⟩
        rw [ite_eq_left hs, ite_eq_right hd]
        exact ⟨_, _, _, rfl, h1, h2, h3⟩
    · obtain ⟨R, h1, h2, -⟩ := (hD w hw).eq
      have h3 := hc.lt (p := P w) (by have := (hD w hw).len; omega)
      rw [ite_eq_right hs]
      refine ⟨u w, z w, Y w ++ R, rfl, by rw [List.append_assoc]; simpa using h1, fun h => ?_,
        (hD w hw).fresh⟩
      have := congrArg List.length h
      rw [List.length_append, List.length_nil] at this
      omega
  rw [Fintype.card_fin] at hf
  set Ω := (hidden c (Fin 2) choices n).filter fun w => pay w = u₀ ++ [a] with hΩ
  let A := (Ω.filter short).filter direct
  let B := (Ω.filter short).filter fun w => ¬ direct w
  have hA : ∀ w ∈ A, w.length ≤ n ∧ v w = u₀ ∧ direct w ∧
      Late c 2 (LongRun c) 3 w u₀ a (u w) (z w) (Y w) (Z w) (P w) := by
    intro w hw
    obtain ⟨hw, hd⟩ := mem_filter.mp hw
    obtain ⟨hw, hs⟩ := mem_filter.mp hw
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    simp only [pay] at he
    rw [ite_eq_left hs, ite_eq_left hd] at he
    obtain ⟨h3, h4⟩ := List.append_inj' he rfl
    have h5 := hlate w hw hs
    rw [h3, (List.cons.inj h4).1] at h5
    exact ⟨(mem_hidden.mp hw).1, h3, hd, h5⟩
  have hB : ∀ w ∈ B, w.length ≤ n ∧ v w ++ [t w] = u₀ ∧ (suf 1 u₀).length = 1 ∧
      u₀.length + 1 + (c 2 + 10) ≤ w.length ∧
        Late c 2 (LongRun c) 3 w (v w) (t w) (u w) (z w) (Y w) (Z w) (P w) := by
    intro w hw
    obtain ⟨hw, hd⟩ := mem_filter.mp hw
    obtain ⟨hw, hs⟩ := mem_filter.mp hw
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    simp only [pay] at he
    rw [ite_eq_left hs, ite_eq_right hd] at he
    obtain ⟨h3, -⟩ := List.append_inj' he rfl
    obtain ⟨-, -, -, h4, h5⟩ := hT w hw ⟨hs, hd⟩
    rw [h3] at h4 h5
    exact ⟨(mem_hidden.mp hw).1, h3, h4, h5, hlate w hw hs⟩
  have hA4 : A.card ≤ 4 := Late.card_le (by omega) A u z Y Z P fun w hw => (hA w hw).2.2.2
  have hB4 : B.card ≤ 4 := by
    rcases B.eq_empty_or_nonempty with h0 | ⟨w₀, hw₀⟩
    · rw [h0]
      simp
    · refine Late.card_le (c := c) (q := 2) (m := 3) (long := LongRun c) (by omega)
        (v := v w₀) (t := t w₀) B u z Y Z P fun w hw => ?_
      obtain ⟨h3, h4⟩ := List.append_inj' ((hB w hw).2.1.trans (hB w₀ hw₀).2.1.symm) rfl
      have h5 := (hB w hw).2.2.2.2
      rwa [h3, (List.cons.inj h4).1] at h5
  have h2 := first_le (β := Fin 2) hc hq (if LongRun c u₀ then 3 else 0) (n := n) (u := u₀) (z := a)
    (Ω.filter fun w => ¬ short w) Y P fun w hw => by
      obtain ⟨hw, hs⟩ := mem_filter.mp hw
      obtain ⟨hw, he⟩ := mem_filter.mp hw
      simp only [pay] at he
      rw [ite_eq_right hs] at he
      obtain ⟨h5, h6⟩ := List.append_inj' he rfl
      have h7 := hD w hw
      rw [h5, (List.cons.inj h6).1] at h7
      obtain ⟨h8, -, h9, -⟩ := mem_hidden.mp hw
      obtain ⟨R, k1, k2, -⟩ := h7.eq
      have k4 := h7.len
      have k3 := hc.lt (p := P w) (by omega)
      simp only [Fintype.card_fin]
      refine ⟨h7, h8, (good_of_parent (p := u₀ ++ a :: Y w) (r := R) h9 k1 ?_).right, ?_⟩
      · rintro rfl
        rw [List.length_nil] at k2
        omega
      · simp only [short] at hs
        rw [h5] at hs
        simp only [Nat.add_one_sub_one] at k4 ⊢
        split
        · rename_i hl
          by_contra hn
          exact hs ⟨hl, by omega⟩
        · omega
  have hL : (suf 1 u₀).length ≤ 3 := by
    obtain ⟨X, hX⟩ := suf_suffix 1 u₀
    rw [← hX] at hu
    rw [← h.one]
    rcases List.eq_nil_or_concat (suf 1 u₀) with h0 | ⟨T, x, h0⟩
    · rw [h0]; simp
    · refine hu.right.length_le (a := x) fun y hy => ?_
      exact card_le_one.mp (suf_card 1 u₀) y (List.mem_toFinset.mpr hy) x
        (List.mem_toFinset.mpr (by rw [h0]; simp))
  have hfee := h.feeOk (n := n) (suf_one_pos hf) hL (m₀ := if LongRun c u₀ then 3 else 0)
    (fun hl => ite_eq_left hl) (fun hl => ite_eq_right hl) A B hA4 hB4 (fun w hw => by
      obtain ⟨g1, g2, g3, g4⟩ := hA w hw
      simp only [direct] at g3
      rw [g2] at g3
      exact ⟨g4.isLong.2, g3, g1, g4.left_second h g3⟩) fun w hw => by
      obtain ⟨g1, -, g3, g4, g5⟩ := hB w hw
      exact ⟨g5.isLong.2, g3, g1, g4⟩
  have h1 := h.pays hu hf hfee
  intro G o k1 e k2 x
  have h3 := h1 G o k1 e k2 x
  unfold firstFee at h3
  simp only [Fintype.card_fin, Nat.add_one_sub_one] at h2 h3 ⊢
  have h4 := sum_filter_add_sum_filter_not Ω short (cost c (Fin 2) n)
  have h5 := sum_filter_add_sum_filter_not (Ω.filter short) direct (cost c (Fin 2) n)
  linarith

end PowerFree
