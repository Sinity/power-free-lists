module

public import PowerFree.Constants
public import PowerFree.Doubled
public import PowerFree.ListGrowth
public import PowerFree.ThreeGap
public import PowerFree.ThueMorse
public import PowerFree.TwoLetters

@[expose] public section

/-!
# When equality holds for fixed lists

Let one list of `q` letters be given for each of `n ≥ c 1 + 1` positions. If only as many good words
follow the lists as over one alphabet, then all lists are equal (`fixed_eq`).

Suppose that `s` is the first position whose list differs from the first list `D`. Take `y` in `D`
but not in the list of `s`, and `x` in the list of `s` but not in `D`. At one good word `u` of
length `s` over `D` we offer `y` instead of `x`, and below `u y` always the list `D`. By the
theorem for lists that depend on the past, `u y` has at least as many good continuations as `u x`
had (`le_of_minimal`). If `s ≥ c 1`, let `u` end with `c 1` letters `y`. Then `u y` has none, and
`u x` has some: for three or more letters by the growth for lists, and for two letters because it
has at least as many as `u z` over `D` (`le_countFrom_below`), and `u z` begins a stretched
Thue-Morse word. If `s < c 1`, let `u = y ^ s`. Then `u y` has fewer than `u x`: this is `RunLt`,
proved in `Rates.runLt`, in `LowSeq.runLt` for three letters and exponents up to `5/2`, and in
`runLt_two` for two letters.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (wordsOf mem_wordsOf continuations mem_continuations Path path_snoc geom_le)

variable {α β : Type} {c : ℕ → ℕ} {μ : ℕ} {lam φ κ ω : ℝ}

/-! ## A letter once more or a new letter -/

theorem MatchSeq.one_le_apply (hc : MatchSeq c μ) {p : ℕ} (hp : 1 ≤ p) : c 1 ≤ c p := by
  have := hc.add_sub_le le_rfl hp
  omega

theorem good_replicate (hc : MatchSeq c μ) (y : α) {i : ℕ} (hi : i ≤ c 1) :
    Good c (List.replicate i y) := by
  rintro s p ⟨h1, h2, -⟩
  have := hc.one_le_apply h1
  rw [List.length_replicate] at h2
  omega

theorem not_good_replicate (y : α) {i : ℕ} (hi : c 1 < i) : ¬ Good c (List.replicate i y) :=
  fun h => by
    have := h.length_le fun _ => List.eq_of_mem_replicate
    rw [List.length_replicate] at this
    omega

theorem good_snoc_new (hc : MatchSeq c μ) {u : List α} {x : α} (hu : Good c u) (hx : x ∉ u) :
    Good c (u ++ [x]) :=
  good_periodic (p := []) (Q := 1) (fun i h1 h2 => by rw [List.length_nil] at h2; omega) hc hu hx
    le_rfl (by omega) (by have := hc.two_le; rw [List.length_nil]; omega)

/-- After `y ^ i` a new letter leaves more good words than the letter `y` once more. -/
def RunLt (c : ℕ → ℕ) (β : Type) [Fintype β] : Prop :=
  ∀ ⦃y o : β⦄, o ≠ y → ∀ ⦃i k : ℕ⦄, 1 ≤ i → i < c 1 → c 1 ≤ i + k →
    F c (List.replicate i y ++ [y]) k < F c (List.replicate i y ++ [o]) k

section
variable [Fintype β] [Inhabited β]

theorem W_pos (hc : MatchSeq c μ) (h0 : 0 ≤ lam)
    (hl : ∀ k, (W c β k : ℝ) ≤ lam * W c β (k+1)) (k : ℕ) : 0 < W c β k := by
  induction k with
  | zero => rw [W_zero hc]; exact one_pos
  | succ k ih =>
    have h1 : (0:ℝ) < lam * W c β (k+1) :=
      (by exact_mod_cast ih : (0:ℝ) < W c β k).trans_le (hl k)
    exact_mod_cast pos_of_mul_pos_right h1 h0

theorem Rates.runLt (hc : MatchSeq c μ) (hl : Rates c β μ lam φ κ ω) (hω : 0 < ω) : RunLt c β := by
  intro y o hyo i k hi hi' hk
  have ho : o ∉ List.replicate i y := fun h => hyo (List.eq_of_mem_replicate h)
  rcases Nat.lt_or_ge k (c 1) with hk' | hk'
  · -- Now all words are good after `y ^ i o`, but not `y ^ k` after `y ^ (i + 1)`.
    have h1 : (wordsOf β k).filter (fun v => Good c (List.replicate i y ++ [o] ++ v)) =
        wordsOf β k := by
      refine filter_true_of_mem fun v hv s p hP => ?_
      have h1 := hc.one_le_apply hP.1
      have h2 := hP.1
      have h3 := hP.2.1
      simp only [List.length_append, List.length_replicate, List.length_singleton,
        mem_wordsOf.mp hv] at h3
      have h4 := hP.2.2 (i - (s+p)) (by omega)
      rw [show s + p + (i - (s+p)) = i by omega, List.append_assoc,
        List.getElem?_append_left (by rw [List.length_replicate]; omega),
        List.getElem?_append_right (by rw [List.length_replicate])] at h4
      simp only [List.length_replicate, Nat.sub_self, List.singleton_append,
        List.getElem?_cons_zero] at h4
      exact ho (List.mem_of_getElem? h4)
    unfold F
    rw [h1]
    refine card_lt_card (filter_ssubset.mpr
      ⟨List.replicate k y, mem_wordsOf.mpr List.length_replicate, ?_⟩)
    rw [← List.replicate_succ', ← List.replicate_add]
    exact not_good_replicate y (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
    have e : List.replicate (j+1) y = List.replicate j y ++ y :: [] := List.replicate_succ'
    have hg := good_replicate hc y hi'.le
    rw [e] at ho hg ⊢
    have h1 := gap_split hc hl hg List.not_mem_nil ho (k := k)
      (f := lam^μ * ω * W c β (k - c 1)) ⟨fun h => absurd h (by simpa using hk'), fun _ => le_rfl⟩
    have h2 : (0:ℝ) < lam^μ * ω * W c β (k - c 1) :=
      mul_pos (mul_pos (pow_pos hl.pos _) hω) (by exact_mod_cast W_pos hc hl.pos.le hl.step _)
    exact_mod_cast (lt_add_of_pos_right _ h2).trans_le h1

/-- Less than a third of the good words after a letter begin with this letter. -/
theorem LowSeq.runLt (hs : LowSeq c) (hq : Fintype.card β = 3) : RunLt c β := by
  intro y o hyo i k hi hi' hk
  have h1 := hs.one
  obtain rfl : i = 1 := by omega
  have h2 := (hs.growth hq k).2.2 (by omega)
  have h3 : (2 * F c [y, o] k + doubled c β k : ℝ) = W c β (k+1) := by
    exact_mod_cast two_mul_F_pair hq hyo.symm k
  have h4 : (0:ℝ) < W c β (k+1) := by
    exact_mod_cast W_pos hs.matchSeq (by norm_num) (fun k => (hs.growth hq k).1) (k+1)
  rw [List.replicate_one, List.singleton_append, List.singleton_append, F_pair]
  have : (doubled c β k : ℝ) < F c [y, o] k := by linarith
  exact_mod_cast this

theorem runLt_two (hc : MatchSeq c 3) (h1 : 3 ≤ c 1) (hq : Fintype.card β = 2) : RunLt c β :=
  (twoConstants_three.rates hc (by norm_num) h1 hq).runLt hc (by norm_num)

end

/-! ## Changing one child -/

variable {choices choices' : List α → Finset α}

theorem path_append_iff {h v : List α} :
    Path choices [] (h ++ v) ↔ Path choices [] h ∧ Path choices h v := by
  induction v using List.reverseRecOn with
  | nil => simp [Path]
  | append_singleton v a ih =>
    rw [← List.append_assoc, path_snoc, ih, and_assoc]
    refine and_congr_right fun _ => ⟨fun h1 => path_append h1.1 h1.2, fun h1 => ?_⟩
    exact ⟨by simpa using path_take h1 v.length, h1 v a [] rfl⟩

/-- At the vertex `u` the letter `x` is replaced by `y`. Only the words below `u x` and below `u y`
change. -/
theorem replace_child {u : List α} {x y : α} (hu : Path choices [] u) (hx : x ∈ choices u)
    (hy : y ∉ choices u) (h1 : choices' u = insert y ((choices u).erase x))
    (h2 : ∀ v, v ≠ u → ¬ u ++ [y] <+: v → choices' v = choices v) (k : ℕ) :
    countFrom c choices' [] (u.length+1+k) + countFrom c choices (u ++ [x]) k ≤
      countFrom c choices [] (u.length+1+k) + countFrom c choices' (u ++ [y]) k := by
  let A := (continuations choices [] (u.length+1+k)).filter fun w => Good c ([] ++ w)
  let A' := (continuations choices' [] (u.length+1+k)).filter fun w => Good c ([] ++ w)
  have hA : (A.filter (u ++ [x] <+: ·)).card + (A.filter (¬ u ++ [x] <+: ·)).card = A.card :=
    card_filter_add_card_filter_not _
  have hA' : (A'.filter (u ++ [y] <+: ·)).card + (A'.filter (¬ u ++ [y] <+: ·)).card = A'.card :=
    card_filter_add_card_filter_not _
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have e1 : countFrom c choices (u ++ [x]) k ≤ (A.filter (u ++ [x] <+: ·)).card := by
    refine card_le_card_of_injOn (u ++ [x] ++ ·) (fun v hv => ?_)
      fun _ _ _ _ h => List.append_cancel_left h
    obtain ⟨h3, h4⟩ := mem_filter.mp hv
    obtain ⟨h5, h6⟩ := mem_continuations.mp h3
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_continuations.mpr ⟨by simp [h5]; omega,
      path_append_iff.mpr ⟨path_snoc.mpr ⟨hu, hx⟩, h6⟩⟩, h4⟩, List.prefix_append _ _⟩
  have e2 : (A'.filter (u ++ [y] <+: ·)).card ≤ countFrom c choices' (u ++ [y]) k := by
    refine card_le_card_of_injOn (List.drop (u.length+1)) (fun w hw => ?_)
      fun w hw w' hw' h => ?_
    · obtain ⟨h3, v, rfl⟩ := mem_filter.mp hw
      obtain ⟨h4, h5⟩ := mem_filter.mp h3
      obtain ⟨h6, h7⟩ := mem_continuations.mp h4
      rw [List.drop_left' (by simp)]
      refine mem_filter.mpr ⟨mem_continuations.mpr ⟨?_, (path_append_iff.mp h7).2⟩, h5⟩
      simp only [List.length_append, List.length_singleton] at h6
      omega
    · obtain ⟨-, v, rfl⟩ := mem_filter.mp hw
      obtain ⟨-, v', rfl⟩ := mem_filter.mp hw'
      rw [List.drop_left' (by simp), List.drop_left' (by simp)] at h
      rw [h]
  have e3 : A'.filter (¬ u ++ [y] <+: ·) ⊆ A.filter (¬ u ++ [x] <+: ·) := by
    intro w hw
    obtain ⟨h3, h4⟩ := mem_filter.mp hw
    obtain ⟨h5, h6⟩ := mem_filter.mp h3
    obtain ⟨h7, h8⟩ := mem_continuations.mp h5
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_continuations.mpr ⟨h7, fun v a v' hv => ?_⟩, h6⟩, ?_⟩
    · have h9 := h8 v a v' hv
      rw [List.nil_append] at h9 ⊢
      by_cases hvu : v = u
      · subst hvu
        rw [h1, mem_insert] at h9
        rcases h9 with rfl | h9
        · exact absurd ⟨v', by simp [hv]⟩ h4
        · exact mem_of_mem_erase h9
      · rwa [h2 v hvu fun h => h4 (h.trans ⟨a :: v', hv.symm⟩)] at h9
    · rintro ⟨t, rfl⟩
      have h9 := h8 u x t (by simp)
      rw [List.nil_append, h1, mem_insert] at h9
      exact h9.elim hxy (notMem_erase _ _)
  have e4 := card_le_card e3
  change A'.card + _ ≤ A.card + _
  omega

theorem countFrom_congr {h : List α} (hh : ∀ v, choices (h ++ v) = choices' (h ++ v)) (k : ℕ) :
    countFrom c choices h k = countFrom c choices' h k := by
  unfold countFrom
  congr 1
  ext v
  simp only [mem_filter, mem_continuations, Path, hh]

/-- The same letters are offered every time after `h`, and `e` names them. -/
theorem countFrom_le_F [Fintype β] {D : Finset α} {h : List α} (hh : ∀ a ∈ h, a ∈ D)
    (hD : ∀ v, choices (h ++ v) = D) {e : α → β} {g : β → α} (hg : ∀ a ∈ D, g (e a) = a) (k : ℕ) :
    countFrom c choices h k ≤ F c (h.map e) k := by
  have hv : ∀ v ∈ (continuations choices h k).filter (fun v => Good c (h ++ v)),
      ∀ a ∈ v, a ∈ D := by
    intro v hv a ha
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    rw [← hD s]
    exact (mem_continuations.mp (mem_filter.mp hv).1).2 s a t rfl
  refine card_le_card_of_injOn (List.map e) (fun v hv' => ?_) fun v hv' w hw he => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp hv'
    refine mem_filter.mpr ⟨mem_wordsOf.mpr (by simp [(mem_continuations.mp h1).1]), ?_⟩
    have hm : ∀ a ∈ h ++ v, a ∈ D := fun a ha =>
      (List.mem_append.mp ha).elim (hh a) (hv v hv' a)
    rw [← List.map_append, good_map fun a ha b hb hab => by
      rw [← hg a (hm a ha), hab, hg b (hm b hb)]]
    exact h2
  · have hid : ∀ v ∈ (continuations choices h k).filter (fun v => Good c (h ++ v)),
        (v.map e).map g = v := fun v hv' => by
      rw [List.map_map]
      exact (List.map_congr_left fun a ha => hg a (hv v hv' a ha)).trans (List.map_id v)
    rw [← hid v hv', ← hid w hw, he]

/-! ## Fixed lists -/

/-- For `q ≥ 3` letters the numbers of good words grow at least by the factor 2. -/
theorem two_add_sum_le (hc : MatchSeq c μ) {q : ℕ} (hq : 3 ≤ q) (s : Finset ℕ)
    (hs : ∀ p ∈ s, 1 ≤ p) : (2:ℝ) + ∑ p ∈ s, (1/2)^(c p - 1) ≤ q := by
  have h1 : ∑ p ∈ s, (1/2 : ℝ)^(c p - 1) ≤ ∑ p ∈ s, (1/2)^p := sum_le_sum fun p hp =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hc.lt (hs p hp); omega)
  have h2 := geom_le (x := 1/2) (by norm_num) (by norm_num) (insert 0 s)
  rw [sum_insert fun h => absurd (hs 0 h) (by omega), pow_zero] at h2
  have h3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  linarith

/-- A good word of length `s ≥ c 1` over `D` that ends with `c 1` letters `y`. -/
theorem exists_ends_run (hc : MatchSeq c μ) {D : Finset α} (hD : 3 ≤ D.card) {y : α} (hy : y ∈ D)
    {s : ℕ} (hs : c 1 ≤ s) : ∃ t : List α, (t ++ List.replicate (c 1) y).length = s ∧
      Good c (t ++ List.replicate (c 1) y) ∧ ∀ a ∈ t ++ List.replicate (c 1) y, a ∈ D := by
  rcases Nat.eq_or_lt_of_le hs with rfl | hs
  · exact ⟨[], by simp, by simpa using good_replicate hc y le_rfl,
      fun a ha => by
        rwa [List.eq_of_mem_replicate (show a ∈ List.replicate (c 1) y by simpa using ha)]⟩
  obtain ⟨m, rfl⟩ : ∃ m, s = c 1 + 1 + m := ⟨s - c 1 - 1, by omega⟩
  obtain ⟨z, hz, hzy⟩ := exists_mem_ne (by omega : 1 < D.card) y
  have hz' : z ∉ List.replicate (c 1) y := fun h => hzy (List.eq_of_mem_replicate h)
  have h1 := countFrom_pos (choices := fun _ => D) hz' (by norm_num : (1:ℝ) ≤ 2)
    (two_add_sum_le hc hD) (good_snoc_new hc (good_replicate hc y le_rfl) hz')
    (fun p hp => by have := hc.lt hp; omega) m fun _ _ => rfl
  obtain ⟨v, hv⟩ := card_pos.mp h1
  obtain ⟨h2, h3⟩ := mem_filter.mp hv
  obtain ⟨h4, h5⟩ := mem_continuations.mp h2
  have e : (List.replicate (c 1) y ++ [z] ++ v).reverse =
      v.reverse ++ [z] ++ List.replicate (c 1) y := by simp
  refine ⟨v.reverse ++ [z], by simp [h4]; omega, e ▸ h3.reverse, fun a ha => ?_⟩
  simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at ha
  rcases ha with (ha | rfl) | ha
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    exact h5 s a t rfl
  · exact hz
  · rwa [List.eq_of_mem_replicate ha]

section Fixed
variable {q : ℕ} [NeZero q] {L : ℕ → Finset α} {n s : ℕ} (hc : MatchSeq c μ)
  (hT : TreeBound c (Fin q) α) (hL : ∀ i < n, (L i).card = q)
  (heq : countFrom c (fun u => L u.length) [] n = wordCount c q n)
  (hs : s < n) (hs0 : ∀ i < s, L i = L 0) {x y : α} (hx : x ∈ L s) (hy : y ∉ L s) (hy0 : y ∈ L 0)
include hc hT hL heq hs hs0 hx hy hy0

/-- If the lists leave as few words as possible, then `u y` has at least as many good continuations
over the first list as `u x` has. -/
theorem le_of_minimal {u : List α} (hu : u.length = s) (hu0 : ∀ a ∈ u, a ∈ L 0) {e : α → Fin q}
    {g : Fin q → α} (hg : ∀ a ∈ L 0, g (e a) = a) :
    countFrom c (fun u => L u.length) (u ++ [x]) (n-1-s) ≤ F c ((u ++ [y]).map e) (n-1-s) := by
  subst hu
  let choices' : List α → Finset α := fun v =>
    if v = u then insert y ((L u.length).erase x) else if u ++ [y] <+: v then L 0 else L v.length
  have hq0 := hL 0 (by omega)
  have h1 : wordCount c q n ≤ countFrom c choices' [] n := adaptive hc hT n fun v hv => by
    simp only [choices']
    split_ifs
    · have h1 := card_pos.mpr ⟨x, hx⟩
      rw [card_insert_of_notMem fun h => hy (mem_of_mem_erase h), card_erase_of_mem hx,
        Nat.sub_add_cancel h1, hL _ hs]
    · exact hq0
    · exact hL _ hv
  have hu' : Path (fun u => L u.length) [] u := fun v a t hv => by
    change a ∈ L v.length
    rw [hs0 _ (by rw [hv, List.length_append, List.length_cons]; omega)]
    exact hu0 a (by rw [hv]; simp)
  have h2 := replace_child (c := c) (choices := fun u => L u.length) (choices' := choices') hu' hx
    hy (by simp [choices']) (fun v h3 h4 => by simp [choices', h3, h4]) (n-1-u.length)
  rw [show u.length + 1 + (n-1-u.length) = n by omega, heq] at h2
  refine le_trans (by omega) (countFrom_le_F (choices := choices') (D := L 0) (fun a ha => ?_)
    (fun v => ?_) hg _)
  · rcases List.mem_append.mp ha with ha | ha
    · exact hu0 a ha
    · rwa [List.mem_singleton.mp ha]
  · have h3 : u ++ [y] ++ v ≠ u := fun h => by
      have := congrArg List.length h
      simp at this
    simp only [choices', h3, List.prefix_append, ite_false, ite_true]

end Fixed

/-- Below `u x`, where `x` is a new letter, there are at least as many good words as over one
alphabet `D` below `u z`: otherwise it would be better to offer `x` instead of `z` after `u`. -/
theorem le_countFrom_below {q : ℕ} [NeZero q] (hc : MatchSeq c μ) (hT : TreeBound c (Fin q) α)
    {D : Finset α} (hD : D.card = q) {u : List α} (hu : ∀ a ∈ u, a ∈ D) {x z : α} (hx : x ∉ D)
    (hz : z ∈ D) {k : ℕ} (hchoices : ∀ v, v.length < k → (choices (u ++ [x] ++ v)).card = q) :
    countFrom c (fun _ => D) (u ++ [z]) k ≤ countFrom c choices (u ++ [x]) k := by
  let choices' : List α → Finset α := fun v =>
    if v = u then insert x (D.erase z) else if u ++ [x] <+: v then choices v else D
  have h1 : wordCount c q (u.length+1+k) ≤ countFrom c choices' [] (u.length+1+k) :=
    adaptive hc hT _ fun v hv => by
      simp only [choices']
      split_ifs with h1 h2
      · have h3 := card_pos.mpr ⟨z, hz⟩
        rw [card_insert_of_notMem fun h => hx (mem_of_mem_erase h), card_erase_of_mem hz,
          Nat.sub_add_cancel h3, hD]
      · obtain ⟨w, rfl⟩ := h2
        exact hchoices w (by simp at hv; omega)
      · exact hD
  have h2 := replace_child (c := c) (choices := fun _ => D) (choices' := choices') (u := u)
    (fun v a t hv => hu a (by rw [hv]; simp)) hz hx (by simp [choices'])
    (fun v h3 h4 => by simp [choices', h3, h4]) k
  have h3 : countFrom c choices' (u ++ [x]) k = countFrom c choices (u ++ [x]) k :=
    countFrom_congr (fun v => by
      have h4 : u ++ [x] ++ v ≠ u := fun h => by
        have := congrArg List.length h
        simp at this
      simp only [choices', h4, List.prefix_append, ite_false, ite_true]) k
  rw [constant, hD, h3] at h2
  omega

/-- **Equality for fixed lists.** If at least one good word is excluded at all, that is for
`n ≥ c 1 + 1`, only equal lists leave as few good words as one alphabet. -/
theorem fixed_eq {q : ℕ} [NeZero q] (hq : 3 ≤ q ∨ q = 2 ∧ ∀ p, 1 ≤ p → 3*p ≤ c p)
    (hc : MatchSeq c μ) (hT : TreeBound c (Fin q) α) (hr : RunLt c (Fin q))
    {n : ℕ} (hn : c 1 + 1 ≤ n) {L : ℕ → Finset α}
    (hL : ∀ i < n, (L i).card = q)
    (heq : countFrom c (fun u => L u.length) [] n = wordCount c q n) : ∀ i < n, L i = L 0 := by
  by_contra! hne
  let s := Nat.find hne
  obtain ⟨hs, hs'⟩ : s < n ∧ L s ≠ L 0 := Nat.find_spec hne
  have hs0 : ∀ i < s, L i = L 0 := fun i hi => by
    by_contra h
    exact Nat.find_min hne hi ⟨by omega, h⟩
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr fun h => hs' (by rw [h])
  have hq0 := hL 0 (by omega)
  have hqs := hL s hs
  obtain ⟨y, hy0, hy⟩ := not_subset.mp fun h =>
    hs' (eq_of_subset_of_card_le h (by rw [hq0, hqs])).symm
  obtain ⟨x, hx, hx0⟩ := not_subset.mp fun h =>
    hs' (eq_of_subset_of_card_le h (by rw [hq0, hqs]))
  let E := (L 0).equivFinOfCardEq hq0
  let e : α → Fin q := fun a => if h : a ∈ L 0 then E ⟨a, h⟩ else 0
  have he : ∀ a ∈ L 0, (fun i => (E.symm i).1) (e a) = a := fun a ha => by simp [e, ha]
  have key := fun u hu hu0 => le_of_minimal hc hT hL heq hs hs0 hx hy hy0 (u := u) hu hu0 (e := e)
    (g := fun i => (E.symm i).1) he
  rcases Nat.lt_or_ge s (c 1) with hsc | hsc
  · have h1 := key (List.replicate s y) List.length_replicate
      fun a ha => by rwa [List.eq_of_mem_replicate ha]
    obtain ⟨o, ho⟩ : ∃ o : Fin q, o ≠ e y := by
      have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr (by omega)
      exact exists_ne _
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    have hxr : x ∉ List.replicate s y := fun h => hxy (List.eq_of_mem_replicate h)
    have h2 := countFrom_ge hT (good_snoc_new hc (good_replicate hc y hsc.le) hxr)
      (choices := fun u => L u.length) (e := fun a => if a = x then o else e y)
      (fun a ha b hb hab => by
        have h3 : ∀ a ∈ List.replicate s y ++ [x], a = x ∨ a = y := fun a ha =>
          (List.mem_append.mp ha).symm.imp List.mem_singleton.mp List.eq_of_mem_replicate
        rcases h3 a ha with rfl | rfl <;> rcases h3 b hb with rfl | rfl
        · rfl
        · exact absurd (by simpa [hxy.symm] using hab) ho
        · exact absurd (by simpa [hxy.symm] using hab.symm) ho
        · rfl) (n-1-s) fun v hv => by
      rw [Fintype.card_fin]
      exact hL _ (by simp; omega)
    have h3 := hr ho (i := s) (k := n-1-s) hs1 hsc (by omega)
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, ite_true,
      ite_eq_right hxy.symm] at h1 h2
    omega
  · obtain ⟨t, h1, h3, h6⟩ : ∃ t : List α, (t ++ List.replicate (c 1) y).length = s ∧
        (∀ a ∈ t ++ List.replicate (c 1) y, a ∈ L 0) ∧ 0 < countFrom c (fun u => L u.length)
          (t ++ List.replicate (c 1) y ++ [x]) (n-1-s) := by
      rcases hq with hq | ⟨rfl, hq⟩
      · obtain ⟨t, h1, h2, h3⟩ := exists_ends_run hc (hq0 ▸ hq) hy0 hsc
        have hxt : x ∉ t ++ List.replicate (c 1) y := fun h => hx0 (h3 x h)
        exact ⟨t, h1, h3, countFrom_pos (choices := fun u => L u.length) hxt
          (by norm_num : (1:ℝ) ≤ 2) (two_add_sum_le hc hq) (good_snoc_new hc h2 hxt)
          (fun p hp => by have := hc.lt hp; omega) (n-1-s) fun v hv => hL _ (by
            rw [List.length_append, List.length_append, h1, List.length_singleton]
            omega)⟩
      · obtain ⟨z, hz, hzy⟩ := exists_mem_ne (by omega : 1 < (L 0).card) y
        obtain ⟨t, v, h1, h2, h3, h4, h5⟩ :=
          exists_good_run hq (fun p hp => hc.one_le_apply hp) hzy.symm (s - c 1) (n-1-s)
        have h6 : (t ++ List.replicate (c 1) y).length = s := by simp [h1]; omega
        have h7 : ∀ a ∈ t ++ List.replicate (c 1) y, a ∈ L 0 := fun a ha => by
          rcases List.mem_append.mp ha with ha | ha
          · rcases h3 a ha with rfl | rfl <;> assumption
          · rwa [List.eq_of_mem_replicate ha]
        refine ⟨t, h6, h7, lt_of_lt_of_le (card_pos.mpr ⟨v, mem_filter.mpr
          ⟨mem_continuations.mpr ⟨h2, fun w a w' hw => ?_⟩, h5⟩⟩) (le_countFrom_below hc hT hq0 h7
            hx0 hz fun v hv => hL _ (by
              rw [List.length_append, List.length_append, h6, List.length_singleton]
              omega))⟩
        rcases h4 a (by rw [hw]; simp) with rfl | rfl <;> assumption
    have h4 := key _ h1 h3
    have h5 : ¬ Good c ((t ++ List.replicate (c 1) y ++ [y]).map e) := by
      rw [List.append_assoc, ← List.replicate_succ', List.map_append, List.map_replicate]
      exact fun h => not_good_replicate _ (Nat.lt_succ_self _) h.right
    rw [F_bad h5] at h4
    omega

end PowerFree
