module

public import PowerFree

@[expose] public section

/-!
# Power-free words from lists

Suppose that every step offers a list of `q` letters, which may depend on the whole word written so
far, and the next letter must come from it. The theorems say that at least as many power-free
words of length `n` can be written as over one fixed alphabet of `q` letters:

* `power_free`, `cube_free`: words without `k`-th powers, for `k ≥ 3` and `q ≥ 3`, or `k ≥ 4` and
  `q = 2`;
* `overlap_free`: overlap-free words, `q ≥ 3`;
* `exponent_free`, `exponent_plus_free`: all exponents above 2 for `q ≥ 3`, and above 3 for
  `q = 2`;
* `match_sequences`, `match_sequences_three`: a common generalization, `q ≥ 3`;
* `below`, `power_free_below`: the same when a word has already been written;
* `fixed_lists`: one list for each position;
* `constant`: equality if the same letters are offered every time.

The definitions here use only Mathlib.
-/

namespace Check

/-- Words of length `n` in which the letter written after each prefix `u` is in `choices u`.
These are the root-to-leaf paths of a tree of depth `n`. -/
def paths {α : Type} (choices : List α → Finset α) (n : ℕ) : Set (List α) :=
  {w | w.length = n ∧ ∀ u a v, w = u ++ a :: v → a ∈ choices u}

/-- Words `v` of length `k` that follow `u` when the letter written after each prefix `w`
is in `choices w`. -/
def pathsFrom {α : Type} (choices : List α → Finset α) (u : List α) (k : ℕ) : Set (List α) :=
  {v | v.length = k ∧ ∀ x a y, v = x ++ a :: y → a ∈ choices (u ++ x)}

/-- No factor `a u a u a`, where `a` is a letter and `u` a word. -/
def OverlapFree {α : Type} (w : List α) : Prop :=
  ∀ x a u y, w ≠ x ++ a :: u ++ a :: u ++ a :: y

/-- No factor `u u ⋯ u` of `k` equal nonempty blocks. -/
def KthPowerFree {α : Type} (k : ℕ) (w : List α) : Prop :=
  ∀ x u y, u ≠ [] → w ≠ x ++ (List.replicate k u).flatten ++ y

/-- No factor `u u u` with `u` nonempty. -/
def CubeFree {α : Type} (w : List α) : Prop :=
  ∀ x u y, u ≠ [] → w ≠ x ++ u ++ u ++ u ++ y

/-- Letters at distance `p` are equal. -/
def HasPeriod {α : Type} (v : List α) (p : ℕ) : Prop :=
  ∀ i, i + p < v.length → v[i]? = v[i+p]?

/-- `β`-free: every factor of period `p` is shorter than `β p`. -/
def ExponentFree {α : Type} (β : ℝ) (w : List α) : Prop :=
  ∀ v, v <:+: w → ∀ p, 0 < p → HasPeriod v p → (v.length : ℝ) < β * p

/-- `β⁺`-free: every factor of period `p` has length at most `β p`. -/
def ExponentPlusFree {α : Type} (β : ℝ) (w : List α) : Prop :=
  ∀ v, v <:+: w → ∀ p, 0 < p → HasPeriod v p → (v.length : ℝ) ≤ β * p

/-- Every factor of period `p` is shorter than `p + c p`. -/
def Good {α : Type} (c : ℕ → ℕ) (w : List α) : Prop :=
  ∀ v, v <:+: w → ∀ p, 0 < p → HasPeriod v p → v.length < p + c p

/-! ## Match sequences -/

theorem good_iff {α : Type} {c : ℕ → ℕ} {w : List α} : Good c w ↔ PowerFree.Good c w :=
  PowerFree.good_iff_factor.symm

/-- Four or more letters, and `c` strictly increasing. -/
theorem match_sequences (c : ℕ → ℕ) (h1 : 2 ≤ c 1) (hc : ∀ p, 1 ≤ p → c p + 1 ≤ c (p+1))
    (q : ℕ) (hq : 4 ≤ q) (hd : ∀ N, c (q-1) + (q-1) ≤ N → ¬ N ∣ c N)
    (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} ≤
      Set.ncard {w ∈ paths choices n | Good c w} := by
  simp only [good_iff]
  have : NeZero q := ⟨by omega⟩
  exact PowerFree.trees ⟨le_rfl, h1, hc⟩ (PowerFree.treeBound_three_le
    (Or.inl ⟨hq, rfl⟩) ⟨le_rfl, h1, hc⟩ fun N hN hdN => absurd hdN (hd N hN))
    n choices h

/-- Three letters, and steps of at least 2. -/
theorem match_sequences_three (c : ℕ → ℕ) (h1 : 2 ≤ c 1) (hc : ∀ p, 1 ≤ p → c p + 2 ≤ c (p+1))
    (hd : ∀ N, c 2 + 2 ≤ N → ¬ N ∣ c N) (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = 3) :
    Set.ncard {w : List (Fin 3) | w.length = n ∧ Good c w} ≤
      Set.ncard {w ∈ paths choices n | Good c w} := by
  simp only [good_iff]
  exact PowerFree.trees ⟨by omega, h1, hc⟩ (PowerFree.treeBound_three_le
    (Or.inr ⟨rfl, rfl⟩) ⟨by omega, h1, hc⟩ fun N hN hdN => absurd hdN (hd N hN))
    n choices h

private theorem below_of_treeBound {c : ℕ → ℕ} {q : ℕ} [NeZero q] {α : Type}
    (hT : PowerFree.TreeBound c (Fin q) α) {k : ℕ} {choices : List α → Finset α} {u : List α}
    (hu : PowerFree.Good c u) {e : α → Fin q} (he : ∀ a ∈ u, ∀ b ∈ u, e a = e b → a = b)
    (h : ∀ v : List α, v.length < k → (choices (u ++ v)).card = q) :
    Set.ncard {v : List (Fin q) | v.length = k ∧ PowerFree.Good c (u.map e ++ v)} ≤
      Set.ncard {v ∈ pathsFrom choices u k | PowerFree.Good c (u ++ v)} := by
  classical
  have key : PowerFree.F c (u.map e) k ≤ PowerFree.countFrom c choices u k :=
    PowerFree.countFrom_ge hT hu he k (by simpa using h)
  refine (le_of_eq ?_).trans (key.trans (le_of_eq ?_))
  · unfold PowerFree.F
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  · unfold PowerFree.countFrom
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp only [Finset.coe_filter, LargeLists.mem_continuations, LargeLists.Path]
    rfl

/-- After a good word `u` with at most `q` different letters. The map `e` names these letters in
the constant alphabet. -/
theorem below (c : ℕ → ℕ) (h1 : 2 ≤ c 1) (q : ℕ)
    (hc : 4 ≤ q ∧ (∀ p, 1 ≤ p → c p + 1 ≤ c (p+1)) ∨
      q = 3 ∧ (∀ p, 1 ≤ p → c p + 2 ≤ c (p+1)))
    (hd : ∀ N, c (q-1) + (q-1) ≤ N → ¬ N ∣ c N)
    (k : ℕ) (α : Type) (choices : List α → Finset α) (u : List α) (hu : Good c u)
    (e : α → Fin q) (he : ∀ a ∈ u, ∀ b ∈ u, e a = e b → a = b)
    (h : ∀ v : List α, v.length < k → (choices (u ++ v)).card = q) :
    Set.ncard {v : List (Fin q) | v.length = k ∧ Good c (u.map e ++ v)} ≤
      Set.ncard {v ∈ pathsFrom choices u k | Good c (u ++ v)} := by
  simp only [good_iff] at hu ⊢
  have : NeZero q := ⟨by rcases hc with h | h <;> omega⟩
  refine below_of_treeBound ?_ hu he h
  rcases hc with ⟨h4, hc⟩ | ⟨rfl, hc⟩
  · exact PowerFree.treeBound_three_le (Or.inl ⟨h4, rfl⟩) ⟨le_rfl, h1, hc⟩
      fun N hN hdN => absurd hdN (hd N hN)
  · exact PowerFree.treeBound_three_le (Or.inr ⟨rfl, rfl⟩) ⟨by omega, h1, hc⟩
      fun N hN hdN => absurd hdN (hd N hN)

/-- One list for each position. -/
theorem fixed_lists (c : ℕ → ℕ) (h1 : 2 ≤ c 1) (q : ℕ)
    (hc : 4 ≤ q ∧ (∀ p, 1 ≤ p → c p + 1 ≤ c (p+1)) ∨
      q = 3 ∧ (∀ p, 1 ≤ p → c p + 2 ≤ c (p+1)))
    (hd : ∀ N, c (q-1) + (q-1) ≤ N → ¬ N ∣ c N)
    (n : ℕ) (α : Type) (L : ℕ → Finset α) (hL : ∀ i < n, (L i).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} ≤
      Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ Good c w} := by
  have key : Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} ≤
      Set.ncard {w ∈ paths (fun u => L u.length) n | Good c w} := by
    rcases hc with ⟨h4, hc⟩ | ⟨rfl, hc⟩
    · exact match_sequences c h1 hc q h4 hd n α _ fun u hu => hL _ hu
    · exact match_sequences_three c h1 hc hd n α _ fun u hu => hL _ hu
  refine key.trans (le_of_eq ?_)
  congr 1
  ext w
  constructor
  · rintro ⟨⟨h2, h3⟩, h4⟩
    refine ⟨h2, fun i a hi => ?_, h4⟩
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    have := h3 (w.take i) w[i] (w.drop (i+1)) (by simp)
    simpa [hlt.le] using this
  · rintro ⟨h2, h3, h4⟩
    refine ⟨⟨h2, ?_⟩, h4⟩
    rintro u a v rfl
    exact h3 u.length a (by simp)

/-- Equality if the same letters are offered every time. -/
theorem constant (c : ℕ → ℕ) (n : ℕ) (α : Type) (A : Finset α) :
    Set.ncard {w ∈ paths (fun _u => A) n | Good c w} =
      Set.ncard {w : List (Fin A.card) | w.length = n ∧ Good c w} := by
  classical
  refine Eq.trans ?_ ((PowerFree.constant c n A).trans ?_)
  · unfold PowerFree.countFrom
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp only [Finset.coe_filter, LargeLists.mem_continuations, LargeLists.Path, good_iff,
      List.nil_append]
    rfl
  · unfold PowerFree.wordCount PowerFree.F
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [good_iff]

/-! ## Powers -/

theorem kthPowerFree_iff {α : Type} {k : ℕ} (hk : 1 ≤ k) {w : List α} :
    KthPowerFree k w ↔ PowerFree.Good (fun p => (k-1) * p) w := by
  rw [PowerFree.good_mul_iff, Nat.sub_add_cancel hk]
  rfl

private theorem treeBound_power {k q : ℕ} [NeZero q] (hq : 3 ≤ q ∧ 3 ≤ k ∨ q = 2 ∧ 4 ≤ k)
    {α : Type} : PowerFree.TreeBound (fun p => (k-1) * p) (Fin q) α := by
  have hc := PowerFree.exponentSeq_mul (m := k-1) (by omega)
  rcases hq with ⟨hq, hk⟩ | ⟨rfl, hk⟩
  · have h2 : (2:ℝ) ≤ (k-1 : ℕ) := by exact_mod_cast (show 2 ≤ k-1 by omega)
    refine hc.treeBound ?_
    rcases Nat.eq_or_lt_of_le hq with h | h
    · exact Or.inr ⟨h.symm, h2⟩
    · exact Or.inl ⟨h, by linarith⟩
  · exact hc.treeBound_two (by exact_mod_cast (show 3 ≤ k-1 by omega))

/-- Words without `k`-th powers: `k ≥ 3` for three or more letters, `k ≥ 4` for two letters. -/
theorem power_free (k q : ℕ) (hq : 3 ≤ q ∧ 3 ≤ k ∨ q = 2 ∧ 4 ≤ k) (n : ℕ) (α : Type)
    (choices : List α → Finset α) (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ KthPowerFree k w} ≤
      Set.ncard {w ∈ paths choices n | KthPowerFree k w} := by
  simp only [kthPowerFree_iff (show 1 ≤ k by omega)]
  have : NeZero q := ⟨by omega⟩
  have hc := PowerFree.exponentSeq_mul (m := k-1) (by omega)
  exact PowerFree.trees (hc.matchSeq le_rfl (by exact_mod_cast (show 1 ≤ k-1 by omega)))
    (treeBound_power hq) n choices h

/-- Cube-free words, three or more letters. -/
theorem cube_free (q : ℕ) (hq : 3 ≤ q) (n : ℕ) (α : Type)
    (choices : List α → Finset α) (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ CubeFree w} ≤
      Set.ncard {w ∈ paths choices n | CubeFree w} := by
  have key : ∀ {γ : Type} (w : List γ), CubeFree w ↔ KthPowerFree 3 w := by
    simp [CubeFree, KthPowerFree, List.replicate_succ]
  simp only [key]
  exact power_free 3 q (Or.inl ⟨hq, le_rfl⟩) n α choices h

/-- After a word `u` without `k`-th powers and with at most `q` different letters. -/
theorem power_free_below (k q : ℕ) (hq : 3 ≤ q ∧ 3 ≤ k ∨ q = 2 ∧ 4 ≤ k) (l : ℕ) (α : Type)
    (choices : List α → Finset α) (u : List α) (hu : KthPowerFree k u)
    (e : α → Fin q) (he : ∀ a ∈ u, ∀ b ∈ u, e a = e b → a = b)
    (h : ∀ v : List α, v.length < l → (choices (u ++ v)).card = q) :
    Set.ncard {v : List (Fin q) | v.length = l ∧ KthPowerFree k (u.map e ++ v)} ≤
      Set.ncard {v ∈ pathsFrom choices u l | KthPowerFree k (u ++ v)} := by
  simp only [kthPowerFree_iff (show 1 ≤ k by omega)] at hu ⊢
  have : NeZero q := ⟨by omega⟩
  exact below_of_treeBound (treeBound_power hq) hu he h

/-! ## Overlaps and exponents -/

/-- Overlap-free words, three or more letters. -/
theorem overlap_free (q : ℕ) (hq : 3 ≤ q) (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ OverlapFree w} ≤
      Set.ncard {w ∈ paths choices n | OverlapFree w} := by
  unfold OverlapFree
  simp only [← PowerFree.good_overlap_iff]
  have : NeZero q := ⟨by omega⟩
  have hc : PowerFree.MatchSeq (fun p => p + 1) 1 := ⟨le_rfl, le_rfl, fun p _ => le_rfl⟩
  refine PowerFree.trees hc ?_ n choices h
  rcases Nat.eq_or_lt_of_le hq with rfl | hq
  · simpa using PowerFree.treeBound_floor_low (α := α) (a := 1) le_rfl (by norm_num)
      (Fintype.card_fin 3)
  · refine PowerFree.treeBound_three_le (Or.inl ⟨hq, rfl⟩) hc fun N hN hd => ?_
    have := Nat.le_of_dvd one_pos ((Nat.dvd_add_right (dvd_refl N)).mp hd)
    omega

private theorem trees_of_exponentSeq {a : ℝ} {c : ℕ → ℕ} (hc : PowerFree.ExponentSeq a c)
    {q : ℕ} (hq : 3 ≤ q ∧ 1 ≤ a ∨ q = 2 ∧ 2 ≤ a) (n : ℕ) (α : Type)
    (h2 : q = 2 → PowerFree.TreeBound c (Fin 2) α)
    (h3 : a < 2 → PowerFree.TreeBound c (Fin 3) α) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ PowerFree.Good c w} ≤
      Set.ncard {w ∈ paths choices n | PowerFree.Good c w} := by
  have : NeZero q := ⟨by omega⟩
  have ha : ((1:ℕ):ℝ) ≤ a := by
    push_cast
    rcases hq with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  refine PowerFree.trees (hc.matchSeq le_rfl ha) ?_ n choices h
  rcases hq with ⟨hq, ha⟩ | ⟨rfl, ha⟩
  · rcases Nat.eq_or_lt_of_le hq with rfl | hq
    · rcases lt_or_ge a 2 with h2 | h2
      · exact h3 h2
      · exact hc.treeBound (Or.inr ⟨rfl, h2⟩)
    · exact hc.treeBound (Or.inl ⟨hq, ha⟩)
  · exact h2 rfl

/-- `β`-free words: `β > 2` for three or more letters, and `β > 3` for two letters. -/
theorem exponent_free (β : ℝ) (q : ℕ) (hq : 3 ≤ q ∧ 2 < β ∨ q = 2 ∧ 3 < β)
    (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentFree β w} ≤
      Set.ncard {w ∈ paths choices n | ExponentFree β w} := by
  have h2 : 2 < β := by rcases hq with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  unfold ExponentFree HasPeriod
  simp only [← PowerFree.good_ceil_iff (show 1 ≤ β by linarith)]
  refine trees_of_exponentSeq (PowerFree.exponentSeq_ceil (by linarith))
    (hq.imp (fun h => ⟨h.1, by linarith⟩) fun h => ⟨h.1, by linarith [h.2]⟩) n α
    (fun h2 => (PowerFree.twoSeq_ceil (by
      rcases hq with ⟨h3, -⟩ | ⟨-, h3⟩
      · omega
      · linarith)).treeBound)
    (fun h3 => ?_) choices h
  rcases le_or_gt β (5/2) with h4 | h4
  · exact PowerFree.treeBound_ceil_low (by linarith) (by linarith) (Fintype.card_fin 3)
  · exact PowerFree.treeBound_slope (PowerFree.slopeSeq_ceil (by linarith) h3.le)
      (Fintype.card_fin 3)

/-- `β⁺`-free words: `β ≥ 2` for three or more letters, and `β ≥ 3` for two letters. -/
theorem exponent_plus_free (β : ℝ) (q : ℕ) (hq : 3 ≤ q ∧ 2 ≤ β ∨ q = 2 ∧ 3 ≤ β)
    (n : ℕ) (α : Type) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentPlusFree β w} ≤
      Set.ncard {w ∈ paths choices n | ExponentPlusFree β w} := by
  have h2 : 2 ≤ β := by rcases hq with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  unfold ExponentPlusFree HasPeriod
  simp only [← PowerFree.good_floor_iff (show 1 ≤ β by linarith)]
  refine trees_of_exponentSeq (PowerFree.exponentSeq_floor (by linarith))
    (hq.imp (fun h => ⟨h.1, by linarith [h.2]⟩) fun h => ⟨h.1, by linarith [h.2]⟩) n α
    (fun h2 => (PowerFree.twoSeq_floor (by
      rcases hq with ⟨h3, -⟩ | ⟨-, h3⟩
      · omega
      · linarith)).treeBound)
    (fun h3 => ?_) choices h
  rcases lt_or_ge β (5/2) with h4 | h4
  · exact PowerFree.treeBound_floor_low (by linarith) (by linarith) (Fintype.card_fin 3)
  · exact PowerFree.treeBound_slope (PowerFree.slopeSeq_floor (by linarith) h3)
      (Fintype.card_fin 3)

end Check

#print axioms Check.match_sequences
#print axioms Check.match_sequences_three
#print axioms Check.below
#print axioms Check.fixed_lists
#print axioms Check.constant
#print axioms Check.power_free
#print axioms Check.cube_free
#print axioms Check.power_free_below
#print axioms Check.overlap_free
#print axioms Check.exponent_free
#print axioms Check.exponent_plus_free
