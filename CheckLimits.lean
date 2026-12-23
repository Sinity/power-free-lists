module

public import CheckRandom
public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.Set.Finite.List
public import PowerFree.Circular
public import PowerFree.Infinite
public import PowerFree.Threshold

@[expose] public section

/-!
# Infinite words, growth rates and circular words

The definitions of good words are those of `Check.lean`.

* `infinite_word`: from lists of `q ≥ t + 2 √t` letters one can write an infinite word without
  exponents above `1 + 1/t`;
* `threshold`: from lists of `q ≥ 2` letters one can write an infinite word in which all exponents
  are smaller than `1 + 1/(√q - 1) ^ 2`;
* `growth_rate`, `growth_rate_plus`: the numbers of words over one alphabet and the least numbers of
  words that lists can leave have the same growth rate;
* `circular_square_free`, `circular_exponent_free`, `circular_exponent_plus_free`: words written
  around a circle, with one list for each place; at least a fixed share is good on the circle.
-/

namespace Check

open Filter Topology

private theorem infinite {α : Type} {choices : List α → Finset α} {G : List α → Prop}
    (hG : ∀ u v, G (u ++ v) → G u) (h : ∀ n, ∃ w ∈ paths choices n, G w) :
    ∃ w : ℕ → α, ∀ n, (List.range n).map w ∈ paths choices n ∧ G ((List.range n).map w) := by
  obtain ⟨w, hw⟩ := PowerFree.exists_infinite (S := choices)
    (Q := fun w => (∀ u a v, w = u ++ a :: v → a ∈ choices u) ∧ G w)
    (fun u v h => ⟨fun x a y hu => h.1 x a (y ++ v) (by simp [hu]), hG u v h.2⟩)
    (fun u a h => h.1 u a [] rfl)
    (fun n => by obtain ⟨w, h1, h2⟩ := h n; exact ⟨w, h1.1, h1.2, h2⟩)
  exact ⟨w, fun n => ⟨⟨by simp, (hw n).1⟩, (hw n).2⟩⟩

/-- An infinite word without exponents above `1 + 1/t`, from lists of `q ≥ t + 2 √t` letters. -/
theorem infinite_word (t q : ℕ) (ht : 1 ≤ t) (hq : t + 2 * √t ≤ q) (α : Type)
    (choices : List α → Finset α) (h : ∀ u, (choices u).card = q) :
    ∃ w : ℕ → α, ∀ n, (List.range n).map w ∈ paths choices n ∧
      ExponentPlusFree (1 + 1/t) ((List.range n).map w) :=
  infinite (fun u v h x hx => h x (hx.trans (List.prefix_append u v).isInfix))
    fun n => long_words t q ht hq n α choices fun u _ => h u

/-- An infinite word in which all exponents are smaller than `1 + 1/(√q - 1) ^ 2`, from lists of
`q ≥ 2` letters. -/
theorem threshold (q : ℕ) (hq : 2 ≤ q) (α : Type) (choices : List α → Finset α)
    (h : ∀ u, (choices u).card = q) :
    ∃ w : ℕ → α, ∀ n, (List.range n).map w ∈ paths choices n ∧
      ExponentFree (1 + 1/(√q - 1)^2) ((List.range n).map w) := by
  refine infinite (fun u v h x hx => h x (hx.trans (List.prefix_append u v).isInfix)) fun n => ?_
  have hb : 1 < √(q:ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
    omega
  have ha : 0 < 1/(√(q:ℝ) - 1)^2 := by
    have : 0 < √(q:ℝ) - 1 := by linarith
    positivity
  have h1 : (Set.ncard {w ∈ paths choices n | Good (fun p => ⌈1/(√(q:ℝ) - 1)^2 * p⌉₊) w}) ≠ 0 := by
    rw [ncard_paths]
    exact (PowerFree.countFrom_pos_nil hb.le (fun s hs => PowerFree.sqrt_add_sum_le hq s hs)
      (fun p hp => Nat.ceil_pos.mpr (mul_pos ha (by exact_mod_cast hp))) n fun u _ => h u).ne'
  obtain ⟨w, hw, h2⟩ := Set.nonempty_of_ncard_ne_zero h1
  refine ⟨w, hw, ?_⟩
  unfold ExponentFree HasPeriod
  rw [← PowerFree.good_ceil_iff (by linarith), ← good_iff]
  simpa using h2

/-- The least number of paths of length `n` with the property `G`, over all trees with `q` letters
after each word. -/
noncomputable def least (q n : ℕ) (G : List ℕ → Prop) : ℕ :=
  sInf {m | ∃ choices : List ℕ → Finset ℕ, (∀ u, (choices u).card = q) ∧
    m = Set.ncard {w ∈ paths choices n | G w}}

private theorem rate {c : ℕ → ℕ} {q : ℕ}
    (h : ∀ n (choices : List ℕ → Finset ℕ), (∀ u, (choices u).card = q) →
      Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} ≤
        Set.ncard {w ∈ paths choices n | Good c w}) :
    ∃ γ : ℝ, Tendsto (fun n : ℕ => (Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} : ℝ) ^
        (1 / n : ℝ)) atTop (𝓝 γ) ∧
      Tendsto (fun n : ℕ => (least q n (Good c) : ℝ) ^ (1 / n : ℝ)) atTop (𝓝 γ) := by
  have h1 (n : ℕ) : least q n (Good c) =
      Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} := by
    have h2 := constant c n ℕ (Finset.range q)
    rw [Finset.card_range] at h2
    refine le_antisymm (Nat.sInf_le ⟨fun _ => Finset.range q, by simp, h2.symm⟩)
      (le_csInf ⟨_, fun _ => Finset.range q, by simp, rfl⟩ ?_)
    rintro _ ⟨choices, h3, rfl⟩
    exact h n choices h3
  have hfin (n : ℕ) : {w : List (Fin q) | w.length = n ∧ Good c w}.Finite :=
    (List.finite_length_eq (Fin q) n).subset fun _ h => h.1
  have h2 : Submultiplicative fun n : ℕ =>
      (Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} : ℝ) := by
    intro m n
    simp only
    rw [← Nat.cast_mul, ← Set.ncard_prod]
    refine Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn (fun w => (w.take m, w.drop m)) ?_ ?_
      ((hfin m).prod (hfin n)))
    · rintro w ⟨h3, h4⟩
      exact ⟨⟨by simp [h3], fun v hv => h4 v (hv.trans (List.take_prefix m w).isInfix)⟩,
        by simp [h3], fun v hv => h4 v (hv.trans (List.drop_suffix m w).isInfix)⟩
    · intro v _ w _ h3
      rw [← List.take_append_drop m v, ← List.take_append_drop m w, (Prod.mk.inj h3).1,
        (Prod.mk.inj h3).2]
  have h3 := h2.tendsto_lim fun n => Nat.cast_nonneg _
  simp only [h1, one_div]
  exact ⟨_, h3, h3⟩

/-- The growth rate of the `β`-free words over `q` letters exists, and the least numbers of words
that lists of `q` letters can leave have the same growth rate. -/
theorem growth_rate (β : ℝ) (q : ℕ) (hq : 3 ≤ q ∧ 2 < β ∨ q = 2 ∧ 3 < β) :
    ∃ γ : ℝ, Tendsto (fun n : ℕ =>
        (Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentFree β w} : ℝ) ^ (1 / n : ℝ))
          atTop (𝓝 γ) ∧
      Tendsto (fun n : ℕ => (least q n (ExponentFree β) : ℝ) ^ (1 / n : ℝ)) atTop (𝓝 γ) := by
  have h1 : 1 ≤ β := by rcases hq with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  have h2 {α : Type} (w : List α) : ExponentFree β w ↔ Good (fun p => ⌈(β-1)*p⌉₊) w := by
    unfold ExponentFree HasPeriod
    rw [← PowerFree.good_ceil_iff h1, good_iff]
  have h3 := fun n (choices : List ℕ → Finset ℕ) (h : ∀ u, (choices u).card = q) =>
    exponent_free β q hq n ℕ choices fun u _ => h u
  simp only [h2, show ExponentFree β = Good (fun p => ⌈(β-1)*p⌉₊) from
    funext fun w => propext (h2 w)] at h3 ⊢
  exact rate h3

/-- The same for `β⁺`-free words. -/
theorem growth_rate_plus (β : ℝ) (q : ℕ) (hq : 3 ≤ q ∧ 2 ≤ β ∨ q = 2 ∧ 3 ≤ β) :
    ∃ γ : ℝ, Tendsto (fun n : ℕ =>
        (Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentPlusFree β w} : ℝ) ^ (1 / n : ℝ))
          atTop (𝓝 γ) ∧
      Tendsto (fun n : ℕ => (least q n (ExponentPlusFree β) : ℝ) ^ (1 / n : ℝ)) atTop (𝓝 γ) := by
  have h1 : 1 ≤ β := by rcases hq with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  have h2 {α : Type} (w : List α) :
      ExponentPlusFree β w ↔ Good (fun p => ⌊(β-1)*p⌋₊ + 1) w := by
    unfold ExponentPlusFree HasPeriod
    rw [← PowerFree.good_floor_iff h1, good_iff]
  have h3 := fun n (choices : List ℕ → Finset ℕ) (h : ∀ u, (choices u).card = q) =>
    exponent_plus_free β q hq n ℕ choices fun u _ => h u
  simp only [h2, show ExponentPlusFree β = Good (fun p => ⌊(β-1)*p⌋₊ + 1) from
    funext fun w => propext (h2 w)] at h3 ⊢
  exact rate h3

/-! ## Circular words -/

/-- The word `w` is written around a circle, and all factors that are not longer than `w` have the
property `G`. -/
def Circular {α : Type} (G : List α → Prop) (w : List α) : Prop :=
  ∀ v, v <:+: w ++ w → v.length ≤ w.length → G v

private theorem ncard_line {α : Type} (c : ℕ → ℕ) (L : ℕ → Finset α) (n : ℕ) :
    Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ Good c w} =
      (PowerFree.line c L 0 n).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [Finset.mem_coe, PowerFree.mem_line, Nat.zero_add, good_iff]
  rfl

private theorem ncard_circle {α : Type} (c : ℕ → ℕ) (L : ℕ → Finset α) (n : ℕ) :
    Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ Circular (Good c) w} =
      (PowerFree.circle c L n).card := by
  classical
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [Finset.mem_coe, PowerFree.circle, Finset.mem_filter, PowerFree.mem_line, Nat.zero_add,
    Circular, good_iff]
  exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2 w (List.prefix_append w w).isInfix le_rfl⟩, h.2.2⟩,
    fun h => ⟨h.1.1, h.1.2.1, h.2⟩⟩

/-- Square-free words and lists of `q ≥ 5` letters: at least the share 0.32 of the words that are
square-free on the line is square-free on the circle. -/
theorem circular_square_free (q : ℕ) (hq : 5 ≤ q) (n : ℕ) (α : Type) (L : ℕ → Finset α)
    (hL : ∀ i < n, (L i).card = q) :
    0.32 * (Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧
        ExponentFree 2 w} : ℝ) ≤
      Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧
        Circular (ExponentFree 2) w} := by
  have h1 : ExponentFree (α := α) 2 = Good fun p => ⌈((2:ℝ)-1)*p⌉₊ := by
    ext w
    unfold ExponentFree HasPeriod
    rw [← PowerFree.good_ceil_iff one_le_two, good_iff]
  rw [h1, ncard_line, ncard_circle]
  refine PowerFree.circle_square hL hq fun p _ => ?_
  norm_num

private theorem circular {c : ℕ → ℕ} {q n : ℕ} {α : Type} {L : ℕ → Finset α} {θ : ℝ}
    (hL : ∀ i < n, (L i).card = q)
    (hc : 4 ≤ q ∧ (∀ p, 1 ≤ p → p + 1 ≤ c p) ∧ θ = 0.7 ∨
      3 ≤ q ∧ (∀ p, 1 ≤ p → 2*p ≤ c p) ∧ θ = 0.52)
    (h : Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} ≤
      Set.ncard {w ∈ paths (fun u => L u.length) n | Good c w}) :
    θ * (Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} : ℝ) ≤
      Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ Circular (Good c) w} := by
  have h1 : (Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} : ℝ) ≤
      (PowerFree.line c L 0 n).card := by
    rw [ncard_paths] at h
    have h2 : PowerFree.countFrom c (fun u => L u.length) [] n =
        (PowerFree.line c L 0 n).card := by simp [PowerFree.countFrom, PowerFree.line]
    rw [h2] at h
    exact_mod_cast h
  rw [ncard_circle]
  rcases hc with ⟨hq, hc, rfl⟩ | ⟨hq, hc, rfl⟩
  · exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (PowerFree.circle_overlap hL hq hc)
  · exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (PowerFree.circle_cube hL hq hc)

/-- `β`-free words: at least the share `θ` of the number for one alphabet is `β`-free on the
circle, with `θ = 0.7` for `q ≥ 4`, `β > 2` and `θ = 0.52` for `q ≥ 3`, `β ≥ 3`. -/
theorem circular_exponent_free (β : ℝ) (q : ℕ) (θ : ℝ)
    (hq : 4 ≤ q ∧ 2 < β ∧ θ = 0.7 ∨ 3 ≤ q ∧ 3 ≤ β ∧ θ = 0.52) (n : ℕ) (α : Type) (L : ℕ → Finset α)
    (hL : ∀ i < n, (L i).card = q) :
    θ * (Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentFree β w} : ℝ) ≤
      Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧
        Circular (ExponentFree β) w} := by
  have h0 : 3 ≤ q ∧ 2 < β := by
    rcases hq with h | h
    · exact ⟨by omega, h.2.1⟩
    · exact ⟨h.1, by linarith [h.2.1]⟩
  have h1 (γ : Type) : ExponentFree (α := γ) β = Good fun p => ⌈(β-1)*p⌉₊ := by
    ext w
    unfold ExponentFree HasPeriod
    rw [← PowerFree.good_ceil_iff (by linarith), good_iff]
  have h2 := exponent_free β q (.inl h0) n α (fun u => L u.length) fun u hu => hL _ hu
  rw [h1, h1] at h2 ⊢
  refine circular hL (hq.imp (fun h => ⟨h.1, fun p hp => ?_, h.2.2⟩)
    fun h => ⟨h.1, fun p hp => ?_, h.2.2⟩) h2
  · have hp : (0:ℝ) < p := by exact_mod_cast hp
    rw [Nat.add_one_le_iff, Nat.lt_ceil]
    nlinarith [h.2.1]
  · have h3 : ((2*p : ℕ) : ℝ) ≤ ⌈(β-1)*p⌉₊ := by
      refine le_trans ?_ (Nat.le_ceil _)
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [h.2.1]) p.cast_nonneg
    exact_mod_cast h3

/-- The same for `β⁺`-free words, with `θ = 0.7` for `q ≥ 4`, `β ≥ 2`, so also for overlap-free
words, and `θ = 0.52` for `q ≥ 3`, `β ≥ 3`. -/
theorem circular_exponent_plus_free (β : ℝ) (q : ℕ) (θ : ℝ)
    (hq : 4 ≤ q ∧ 2 ≤ β ∧ θ = 0.7 ∨ 3 ≤ q ∧ 3 ≤ β ∧ θ = 0.52) (n : ℕ) (α : Type) (L : ℕ → Finset α)
    (hL : ∀ i < n, (L i).card = q) :
    θ * (Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentPlusFree β w} : ℝ) ≤
      Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧
        Circular (ExponentPlusFree β) w} := by
  have h0 : 3 ≤ q ∧ 2 ≤ β := by
    rcases hq with h | h
    · exact ⟨by omega, h.2.1⟩
    · exact ⟨h.1, by linarith [h.2.1]⟩
  have h1 (γ : Type) : ExponentPlusFree (α := γ) β = Good fun p => ⌊(β-1)*p⌋₊ + 1 := by
    ext w
    unfold ExponentPlusFree HasPeriod
    rw [← PowerFree.good_floor_iff (by linarith), good_iff]
  have h2 := exponent_plus_free β q (.inl h0) n α (fun u => L u.length) fun u hu => hL _ hu
  rw [h1, h1] at h2 ⊢
  refine circular hL (hq.imp (fun h => ⟨h.1, fun p hp => ?_, h.2.2⟩)
    fun h => ⟨h.1, fun p hp => ?_, h.2.2⟩) h2
  · refine Nat.succ_le_succ (Nat.le_floor ?_)
    nlinarith [h.2.1, p.cast_nonneg (α := ℝ)]
  · refine (Nat.le_floor ?_).trans (Nat.le_succ _)
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [h.2.1]) p.cast_nonneg

end Check

#print axioms Check.infinite_word
#print axioms Check.threshold
#print axioms Check.growth_rate
#print axioms Check.growth_rate_plus
#print axioms Check.circular_square_free
#print axioms Check.circular_exponent_free
#print axioms Check.circular_exponent_plus_free
