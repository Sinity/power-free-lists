module

public import Check
public import PowerFree.Equality
import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

/-!
# Further results on power-free words from lists

The definitions are those of `Check.lean`.

* `five_thirds`, `eight_fifths`, `eight_fifths_plus`, `three_halves_plus`, `three_halves`,
  `seven_fifths_plus`: below exponent 2 constant lists do not always give the least number of words.
* `fixed_lists_eq`, `power_free_eq`, `exponent_free_eq`, `exponent_plus_free_eq`: if one list is
  fixed for each position, only equal lists attain the least number of words, from the first length
  at which a word is excluded. For `q = 2` the exponents here start at 4.
* `growth`, `growth_nil`: the number of good continuations grows at least by a constant factor.
* `long_words`: words of every length without exponents above `1 + 1/t` from lists of `q` letters,
  if `t + 2 √t ≤ q`.
-/

namespace Check

theorem ncard_paths {α : Type} (c : ℕ → ℕ) (choices : List α → Finset α) (n : ℕ) :
    Set.ncard {w ∈ paths choices n | Good c w} = PowerFree.countFrom c choices [] n := by
  classical
  unfold PowerFree.countFrom
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [Finset.coe_filter, LargeLists.mem_continuations, LargeLists.Path, good_iff,
    List.nil_append]
  rfl

/-! ## Below exponent 2 -/

private theorem exponentFree_iff {α : Type} (a : ℕ) {b : ℕ} (hb : 0 < b) {β : ℝ}
    (hβ : β = 1 + a / b) {w : List α} :
    ExponentFree β w ↔ Good (fun p => (a * p + (b - 1)) / b) w := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h : (fun p : ℕ => ⌈(β - 1) * p⌉₊) = fun p => (a * p + (b - 1)) / b := by
    ext p
    refine eq_of_forall_ge_iff fun m => ?_
    rw [Nat.ceil_le, hβ, add_sub_cancel_left, div_mul_eq_mul_div, div_le_iff₀ hb',
      Nat.div_le_iff_le_mul_add_pred hb, mul_comm b m]
    norm_cast
    omega
  rw [good_iff, ← h, PowerFree.good_ceil_iff
    (by rw [hβ]; linarith [show (0:ℝ) ≤ a / b by positivity])]
  rfl

private theorem exponentPlusFree_iff {α : Type} (a b : ℕ) {β : ℝ} (hβ : β = 1 + a / b)
    {w : List α} : ExponentPlusFree β w ↔ Good (fun p => a * p / b + 1) w := by
  have h : (fun p : ℕ => ⌊(β - 1) * p⌋₊ + 1) = fun p => a * p / b + 1 := by
    ext p
    rw [hβ, add_sub_cancel_left, div_mul_eq_mul_div, ← Nat.cast_mul, Nat.floor_div_eq_div]
  rw [good_iff, ← h, PowerFree.good_floor_iff
    (by rw [hβ]; linarith [show (0:ℝ) ≤ a / b by positivity])]
  rfl

private theorem fewer {c : ℕ → ℕ} {q n a b : ℕ} (names : List ℕ → List ℕ) (hq : q ≤ 5)
    (h : ∀ v, (names v).Nodup ∧ (∀ i ∈ names v, i < 5) ∧ (names v).length = q)
    (hab : PowerFree.count c (PowerFree.offer names) n [] = a ∧
      PowerFree.count c (fun _ => List.range q) n [] = b) :
    ∃ choices : List ℕ → Finset ℕ, (∀ u, (choices u).card = q) ∧
      Set.ncard {w ∈ paths choices n | Good c w} = a ∧
      Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} = b := by
  have h0 : ∀ a ∈ ([] : List ℕ), a < 5 := by simp
  refine ⟨fun u => (PowerFree.offer names u.reverse).toFinset, fun u => ?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (PowerFree.offer_nodup (fun v => ⟨(h v).1, (h v).2.1⟩) _),
      PowerFree.offer, List.length_map]
    exact (h _).2.2
  · have h1 := PowerFree.count_eq (c := c) (PowerFree.offer_lt fun v => (h v).2.1) n []
      PowerFree.good_nil h0
    rw [ncard_paths, ← hab.1, h1, List.reverse_nil]
  · have h1 := PowerFree.count_eq (c := c) (lists := fun _ => List.range q)
      (fun _ _ a ha => (List.mem_range.mp ha).trans_le hq) n [] PowerFree.good_nil h0
    have h2 := constant c n ℕ (List.range q).toFinset
    rw [ncard_paths, List.toFinset_card_of_nodup List.nodup_range, List.length_range] at h2
    rw [← h2, ← hab.2, h1, List.reverse_nil]

private theorem three (v : List ℕ) : (PowerFree.namesThree v).Nodup ∧
    (∀ i ∈ PowerFree.namesThree v, i < 5) ∧ (PowerFree.namesThree v).length = 3 := by
  unfold PowerFree.namesThree
  split_ifs <;> decide

private theorem four (v : List ℕ) : (PowerFree.namesFour v).Nodup ∧
    (∀ i ∈ PowerFree.namesFour v, i < 5) ∧ (PowerFree.namesFour v).length = 4 := by
  unfold PowerFree.namesFour
  split_ifs <;> decide

/-- Exponent `5/3`: some lists of three letters leave 24 words of length 8, one alphabet 30. -/
theorem five_thirds : ∃ choices : List ℕ → Finset ℕ, (∀ u, (choices u).card = 3) ∧
    Set.ncard {w ∈ paths choices 8 | ExponentFree (5/3) w} = 24 ∧
    Set.ncard {w : List (Fin 3) | w.length = 8 ∧ ExponentFree (5/3) w} = 30 := by
  simp only [exponentFree_iff 2 (b := 3) (by norm_num)
    (by norm_num : (5/3 : ℝ) = 1 + (2:ℕ) / (3:ℕ))]
  exact fewer _ (by norm_num) three PowerFree.count_five_thirds

/-- Exponent `8/5`. -/
theorem eight_fifths : ∃ choices : List ℕ → Finset ℕ, (∀ u, (choices u).card = 3) ∧
    Set.ncard {w ∈ paths choices 8 | ExponentFree (8/5) w} = 24 ∧
    Set.ncard {w : List (Fin 3) | w.length = 8 ∧ ExponentFree (8/5) w} = 30 := by
  simp only [exponentFree_iff 3 (b := 5) (by norm_num)
    (by norm_num : (8/5 : ℝ) = 1 + (3:ℕ) / (5:ℕ))]
  exact fewer _ (by norm_num) three PowerFree.count_eight_fifths

/-- Exponent `8/5⁺`. -/
theorem eight_fifths_plus : ∃ choices : List ℕ → Finset ℕ, (∀ u, (choices u).card = 3) ∧
    Set.ncard {w ∈ paths choices 8 | ExponentPlusFree (8/5) w} = 24 ∧
    Set.ncard {w : List (Fin 3) | w.length = 8 ∧ ExponentPlusFree (8/5) w} = 30 := by
  simp only [exponentPlusFree_iff 3 5 (by norm_num : (8/5 : ℝ) = 1 + (3:ℕ) / (5:ℕ))]
  exact fewer _ (by norm_num) three PowerFree.count_eight_fifths_plus

/-- Exponent `3/2⁺`. -/
theorem three_halves_plus : ∃ choices : List ℕ → Finset ℕ, (∀ u, (choices u).card = 3) ∧
    Set.ncard {w ∈ paths choices 8 | ExponentPlusFree (3/2) w} = 24 ∧
    Set.ncard {w : List (Fin 3) | w.length = 8 ∧ ExponentPlusFree (3/2) w} = 30 := by
  simp only [exponentPlusFree_iff 1 2 (by norm_num : (3/2 : ℝ) = 1 + (1:ℕ) / (2:ℕ))]
  exact fewer _ (by norm_num) three PowerFree.count_three_halves_plus

/-- Exponent `3/2`: some lists of four letters leave 192 words of length 9, one alphabet 216. -/
theorem three_halves : ∃ choices : List ℕ → Finset ℕ, (∀ u, (choices u).card = 4) ∧
    Set.ncard {w ∈ paths choices 9 | ExponentFree (3/2) w} = 192 ∧
    Set.ncard {w : List (Fin 4) | w.length = 9 ∧ ExponentFree (3/2) w} = 216 := by
  simp only [exponentFree_iff 1 (b := 2) (by norm_num)
    (by norm_num : (3/2 : ℝ) = 1 + (1:ℕ) / (2:ℕ))]
  exact fewer _ (by norm_num) four PowerFree.count_three_halves

/-- Exponent `7/5⁺`. -/
theorem seven_fifths_plus : ∃ choices : List ℕ → Finset ℕ, (∀ u, (choices u).card = 4) ∧
    Set.ncard {w ∈ paths choices 9 | ExponentPlusFree (7/5) w} = 192 ∧
    Set.ncard {w : List (Fin 4) | w.length = 9 ∧ ExponentPlusFree (7/5) w} = 216 := by
  simp only [exponentPlusFree_iff 2 5 (by norm_num : (7/5 : ℝ) = 1 + (2:ℕ) / (5:ℕ))]
  exact fewer _ (by norm_num) four PowerFree.count_seven_fifths_plus

/-! ## Growth for lists -/

theorem ncard_pathsFrom {α : Type} (c : ℕ → ℕ) (choices : List α → Finset α) (u : List α) (k : ℕ) :
    Set.ncard {v ∈ pathsFrom choices u k | Good c (u ++ v)} =
      PowerFree.countFrom c choices u k := by
  classical
  unfold PowerFree.countFrom
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [Finset.coe_filter, LargeLists.mem_continuations, LargeLists.Path, good_iff]
  rfl

/-- After a word whose last letter occurs in it only once, the number of good continuations
grows with every letter at least by the factor `b`. -/
theorem growth (c : ℕ → ℕ) (hc : ∀ p, 1 ≤ p → 1 ≤ c p) (q : ℕ) (b : ℝ) (hb : 1 ≤ b)
    (hs : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p) → b + ∑ p ∈ s, (1/b)^(c p - 1) ≤ q)
    (k : ℕ) (α : Type) (choices : List α → Finset α) (u : List α) (x : α) (hx : x ∉ u)
    (h : ∀ v : List α, v.length ≤ k → (choices (u ++ [x] ++ v)).card = q) :
    b * Set.ncard {v ∈ pathsFrom choices (u ++ [x]) k | Good c (u ++ [x] ++ v)} ≤
      Set.ncard {v ∈ pathsFrom choices (u ++ [x]) (k+1) | Good c (u ++ [x] ++ v)} := by
  rw [ncard_pathsFrom, ncard_pathsFrom]
  exact PowerFree.countFrom_growth hx hb hs hc k h

/-- The same from the empty word. -/
theorem growth_nil (c : ℕ → ℕ) (hc : ∀ p, 1 ≤ p → 1 ≤ c p) (q : ℕ) (b : ℝ) (hb : 1 ≤ b)
    (hs : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p) → b + ∑ p ∈ s, (1/b)^(c p - 1) ≤ q)
    (k : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length ≤ k → (choices u).card = q) :
    b * Set.ncard {w ∈ paths choices k | Good c w} ≤
      Set.ncard {w ∈ paths choices (k+1) | Good c w} := by
  rw [ncard_paths, ncard_paths]
  exact PowerFree.countFrom_growth_nil hb hs hc k h

/-- Lists of `q ≥ t + 2 √t` letters allow words of every length without exponents above
`1 + 1/t`. -/
theorem long_words (t q : ℕ) (ht : 1 ≤ t) (hq : t + 2 * √t ≤ q) (n : ℕ) (α : Type)
    (choices : List α → Finset α) (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    ∃ w ∈ paths choices n, ExponentPlusFree (1 + 1/t) w := by
  simp only [exponentPlusFree_iff 1 t (β := 1 + 1/t) (by push_cast; rfl)]
  have h1 : (Set.ncard {w ∈ paths choices n | Good (fun p => 1 * p / t + 1) w}) ≠ 0 := by
    rw [ncard_paths]
    refine (PowerFree.countFrom_pos_nil (b := 1 + √t) (by linarith [Real.sqrt_nonneg t])
      (fun s hs => ?_) (fun p _ => Nat.le_add_left _ _) n h).ne'
    simp only [one_mul]
    exact (PowerFree.sum_div_le ht s hs).trans hq
  obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero h1
  exact ⟨w, hw⟩

/-! ## Equality for fixed lists -/

private theorem fixed_eq_paths {α : Type} (c : ℕ → ℕ) (n : ℕ) (L : ℕ → Finset α) :
    {w : List α | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ Good c w} =
      {w ∈ paths (fun u => L u.length) n | Good c w} := by
  ext w
  constructor
  · rintro ⟨h2, h3, h4⟩
    refine ⟨⟨h2, ?_⟩, h4⟩
    rintro u a v rfl
    exact h3 u.length a (by simp)
  · rintro ⟨⟨h2, h3⟩, h4⟩
    refine ⟨h2, fun i a hi => ?_, h4⟩
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    have := h3 (w.take i) w[i] (w.drop (i+1)) (by simp)
    simpa [hlt.le] using this

private theorem fixed_iff {c : ℕ → ℕ} {μ q : ℕ} [NeZero q]
    (hq : 3 ≤ q ∨ q = 2 ∧ ∀ p, 1 ≤ p → 3*p ≤ c p)
    (hc : PowerFree.MatchSeq c μ) {α : Type} (hT : PowerFree.TreeBound c (Fin q) α)
    (hr : PowerFree.RunLt c (Fin q)) {n : ℕ} (hn : c 1 + 1 ≤ n) {L : ℕ → Finset α}
    (hL : ∀ i < n, (L i).card = q) :
    Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ Good c w} =
      Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} ↔ ∀ i < n, L i = L 0 := by
  have hw : Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} = PowerFree.wordCount c q n := by
    have h1 := constant c n (Fin q) Finset.univ
    rw [ncard_paths, PowerFree.constant, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  rw [fixed_eq_paths, ncard_paths, hw]
  constructor
  · exact PowerFree.fixed_eq hq hc hT hr hn hL
  · intro h
    rw [← hL 0 (by omega), ← PowerFree.constant, ← ncard_paths, ← ncard_paths]
    congr 1
    ext w
    refine and_congr_left fun _ => and_congr_right fun hw => forall₄_congr fun u a v hu => ?_
    change a ∈ L u.length ↔ a ∈ L 0
    rw [h u.length (by rw [← hw, hu]; simp)]

private theorem runLt {c : ℕ → ℕ} {μ q : ℕ} [NeZero q] (hq : 4 ≤ q ∧ μ = 1 ∨ q = 3 ∧ μ = 2)
    (hc : PowerFree.MatchSeq c μ) : PowerFree.RunLt c (Fin q) := by
  have key : ∀ {lam : ℝ}, PowerFree.Constants (Fintype.card (Fin q)) μ lam →
      PowerFree.RunLt c (Fin q) := fun hl => (hl.rates hc).runLt hc (hl.feeBound_pos hc.one_le)
  rcases hq with ⟨hq, rfl⟩ | ⟨rfl, rfl⟩
  · exact key (by simpa using PowerFree.constants_large hq)
  · exact key (by simpa using PowerFree.constants_three)

/-- Match sequences: if a list of `q` letters is fixed for each of `n ≥ c 1 + 1` positions, then
the least number of good words is attained only by equal lists. -/
theorem fixed_lists_eq (c : ℕ → ℕ) (h1 : 2 ≤ c 1) (q : ℕ)
    (hc : 4 ≤ q ∧ (∀ p, 1 ≤ p → c p + 1 ≤ c (p+1)) ∨
      q = 3 ∧ (∀ p, 1 ≤ p → c p + 2 ≤ c (p+1)))
    (hd : ∀ N, c (q-1) + (q-1) ≤ N → ¬ N ∣ c N)
    (n : ℕ) (hn : c 1 + 1 ≤ n) (α : Type) (L : ℕ → Finset α) (hL : ∀ i < n, (L i).card = q) :
    Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ Good c w} =
      Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} ↔ ∀ i < n, L i = L 0 := by
  have : NeZero q := ⟨by rcases hc with h | h <;> omega⟩
  obtain ⟨μ, hq, hc⟩ : ∃ μ, (4 ≤ q ∧ μ = 1 ∨ q = 3 ∧ μ = 2) ∧ PowerFree.MatchSeq c μ := by
    rcases hc with ⟨h4, hc⟩ | ⟨h3, hc⟩
    · exact ⟨1, .inl ⟨h4, rfl⟩, le_rfl, h1, hc⟩
    · exact ⟨2, .inr ⟨h3, rfl⟩, by omega, h1, hc⟩
  exact fixed_iff (.inl (by omega)) hc
    (PowerFree.treeBound_three_le hq hc fun N hN hdN => absurd hdN (hd N hN)) (runLt hq hc) hn hL

private theorem exponentSeq_iff {c : ℕ → ℕ} {a : ℝ} (h : PowerFree.ExponentSeq a c) {q : ℕ}
    (hq : 3 ≤ q ∧ 1 ≤ a ∨ q = 2 ∧ 3 ≤ a) {α : Type}
    (low : a < 2 → PowerFree.TreeBound c (Fin 3) α ∧ PowerFree.RunLt c (Fin 3)) {n : ℕ}
    (hn : c 1 + 1 ≤ n) {L : ℕ → Finset α} (hL : ∀ i < n, (L i).card = q) :
    Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ Good c w} =
      Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} ↔ ∀ i < n, L i = L 0 := by
  have : NeZero q := ⟨by omega⟩
  rcases hq with ⟨hq, ha⟩ | ⟨rfl, ha⟩
  swap
  · have ha' : ((3:ℕ):ℝ) ≤ a := by exact_mod_cast ha
    have hc := h.matchSeq (μ := 3) (by norm_num) ha'
    have h3 (p : ℕ) : 3*p ≤ c p := by
      exact_mod_cast (mul_le_mul_of_nonneg_right ha p.cast_nonneg).trans (h.le p)
    exact fixed_iff (.inr ⟨rfl, fun p _ => h3 p⟩) hc (h.treeBound_two ha)
      (PowerFree.runLt_two hc (h3 1) (Fintype.card_fin 2)) hn hL
  have hc := h.matchSeq (μ := 1) le_rfl (by exact_mod_cast ha)
  rcases Nat.eq_or_lt_of_le hq with rfl | hq4
  · rcases lt_or_ge a 2 with ha2 | ha2
    · exact fixed_iff (.inl le_rfl) hc (low ha2).1 (low ha2).2 hn hL
    · have hc2 := h.matchSeq (μ := 2) (by omega) (by exact_mod_cast ha2)
      exact fixed_iff (.inl le_rfl) hc (h.treeBound (.inr ⟨rfl, ha2⟩))
        (runLt (.inr ⟨rfl, rfl⟩) hc2) hn hL
  · exact fixed_iff (.inl hq) hc (h.treeBound (.inl ⟨hq4, ha⟩)) (runLt (.inl ⟨hq4, rfl⟩) hc) hn hL

private theorem slope_facts {c : ℕ → ℕ} (hs : PowerFree.SlopeSeq c) {α : Type} :
    PowerFree.TreeBound c (Fin 3) α ∧ PowerFree.RunLt c (Fin 3) :=
  ⟨PowerFree.treeBound_slope hs (Fintype.card_fin 3),
    (hs.rates (Fintype.card_fin 3) le_rfl (by norm_num)).runLt hs.matchSeq (by norm_num)⟩

private theorem low_facts {c : ℕ → ℕ} (hs : PowerFree.AlmostAdd c) {α : Type} :
    PowerFree.TreeBound c (Fin 3) α ∧ PowerFree.RunLt c (Fin 3) :=
  ⟨hs.treeBound (Fintype.card_fin 3), hs.lowSeq.runLt (Fintype.card_fin 3)⟩

/-- Words without `k`-th powers, `k ≥ 3` for three or more letters and `k ≥ 4` for two letters, from
`n = k` on. -/
theorem power_free_eq (k q : ℕ) (hq : 3 ≤ q ∧ 3 ≤ k ∨ q = 2 ∧ 4 ≤ k) (n : ℕ) (hn : k ≤ n) (α : Type)
    (L : ℕ → Finset α) (hL : ∀ i < n, (L i).card = q) :
    Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ KthPowerFree k w} =
      Set.ncard {w : List (Fin q) | w.length = n ∧ KthPowerFree k w} ↔ ∀ i < n, L i = L 0 := by
  simp only [kthPowerFree_iff (show 1 ≤ k by omega), ← good_iff]
  have h2 : (2:ℝ) ≤ (k-1 : ℕ) := by exact_mod_cast (show 2 ≤ k-1 by omega)
  exact exponentSeq_iff (PowerFree.exponentSeq_mul (m := k-1) (by omega))
    (hq.imp (fun h => ⟨h.1, by linarith⟩) fun h => ⟨h.1, by exact_mod_cast (by omega : 3 ≤ k-1)⟩)
    (fun h => absurd h2 (not_le.mpr h)) (by omega) hL

/-- `β`-free words: `β > 2` for three or more letters, and `β ≥ 4` for two letters. From `n = ⌈β⌉`
on, some words of length `n` are excluded. -/
theorem exponent_free_eq (β : ℝ) (q : ℕ) (hq : 3 ≤ q ∧ 2 < β ∨ q = 2 ∧ 4 ≤ β) (n : ℕ)
    (hn : β ≤ n) (α : Type) (L : ℕ → Finset α) (hL : ∀ i < n, (L i).card = q) :
    Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ ExponentFree β w} =
      Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentFree β w} ↔ ∀ i < n, L i = L 0 := by
  have h2 : 2 < β := by rcases hq with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  unfold ExponentFree HasPeriod
  simp only [← PowerFree.good_ceil_iff (show 1 ≤ β by linarith), ← good_iff]
  refine exponentSeq_iff (PowerFree.exponentSeq_ceil (by linarith))
    (hq.imp (fun h => ⟨h.1, by linarith⟩) fun h => ⟨h.1, by linarith [h.2]⟩) (fun h3 => ?_) ?_ hL
  · rcases le_or_gt β (5/2) with h4 | h4
    · exact low_facts (PowerFree.almostAdd_ceil (by linarith) (by linarith))
    · exact slope_facts (PowerFree.slopeSeq_ceil (by linarith) h3.le)
  have hn0 : 1 ≤ n := by exact_mod_cast (by linarith : (1:ℝ) ≤ n)
  have h3 : ⌈(β-1) * ((1:ℕ):ℝ)⌉₊ ≤ n - 1 := by
    rw [Nat.ceil_le]
    push_cast [hn0]
    linarith
  omega

/-- `β⁺`-free words: `β ≥ 2` for three or more letters, and `β ≥ 4` for two letters. For `β = 2`
these are the overlap-free words. -/
theorem exponent_plus_free_eq (β : ℝ) (q : ℕ) (hq : 3 ≤ q ∧ 2 ≤ β ∨ q = 2 ∧ 4 ≤ β) (n : ℕ)
    (hn : β < n) (α : Type) (L : ℕ → Finset α) (hL : ∀ i < n, (L i).card = q) :
    Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ ExponentPlusFree β w} =
      Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentPlusFree β w} ↔
        ∀ i < n, L i = L 0 := by
  have h2 : 2 ≤ β := by rcases hq with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  unfold ExponentPlusFree HasPeriod
  simp only [← PowerFree.good_floor_iff (show 1 ≤ β by linarith), ← good_iff]
  refine exponentSeq_iff (PowerFree.exponentSeq_floor (by linarith))
    (hq.imp (fun h => ⟨h.1, by linarith⟩) fun h => ⟨h.1, by linarith [h.2]⟩) (fun h3 => ?_) ?_ hL
  · rcases lt_or_ge β (5/2) with h4 | h4
    · exact low_facts (PowerFree.almostAdd_floor (by linarith) (by linarith))
    · exact slope_facts (PowerFree.slopeSeq_floor (by linarith) h3)
  have hn0 : 1 ≤ n := by exact_mod_cast (by linarith : (1:ℝ) ≤ n)
  have h3 : ⌊(β-1) * ((1:ℕ):ℝ)⌋₊ < n - 1 := by
    rw [Nat.floor_lt (by push_cast; linarith)]
    push_cast [hn0]
    linarith
  omega

end Check

#print axioms Check.five_thirds
#print axioms Check.eight_fifths
#print axioms Check.eight_fifths_plus
#print axioms Check.three_halves_plus
#print axioms Check.three_halves
#print axioms Check.seven_fifths_plus
#print axioms Check.growth
#print axioms Check.growth_nil
#print axioms Check.long_words
#print axioms Check.fixed_lists_eq
#print axioms Check.power_free_eq
#print axioms Check.exponent_free_eq
#print axioms Check.exponent_plus_free_eq
