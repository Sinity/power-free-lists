module

public import CheckMore
public import PowerFree.RandomWords

@[expose] public section

/-!
# Random words without powers

Random letters `X 0, …, X (n-1)` from a finite alphabet are given such that no letter ever has
conditional probability above `1 / q`, whatever was written before. The theorems say that the word
is good at least with the probability `T / q ^ n`, where `T` is the number of good words of length
`n` over one alphabet of `q` letters. If the letters are independent, there is equality only if they
are uniform on one set of `q` letters.

* `random_letters`: the general step, for any property of words and any number `T` such that in
  every tree with `q` letters after each word at least `T` paths have the property;
* `random_match_sequences`, `random_power_free`, `random_exponent_free`,
  `random_exponent_plus_free`: the inequality;
* `random_match_sequences_eq`, `random_power_free_eq`, `random_exponent_free_eq`,
  `random_exponent_plus_free_eq`: equality.

The definitions of good words are those of `Check.lean`.
-/

namespace Check

open Finset MeasureTheory ProbabilityTheory

variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]

/-- The word formed by the first `n` letters. -/
def word (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : List α := List.ofFn fun i : Fin n => X i ω

/-- Whatever word was written before with positive probability, none of the first `n` letters has
conditional probability above `1 / q`. -/
structure Spread (μ : Measure Ω) (X : ℕ → Ω → α) (n q : ℕ) : Prop where
  measurable : ∀ i < n, Measurable (X i)
  le : ∀ i < n, ∀ u, μ {ω | word X i ω = u} ≠ 0 → ∀ a,
    μ[{ω | X i ω = a} | {ω | word X i ω = u}] ≤ (q : ENNReal)⁻¹

/-- The first `n` letters are independent, and none has probability above `1 / q`. -/
structure Independent (μ : Measure Ω) (X : ℕ → Ω → α) (n q : ℕ) : Prop where
  measurable : ∀ i < n, Measurable (X i)
  indep : iIndepFun (fun i : Fin n => X i) μ
  le : ∀ i < n, ∀ a, μ.real {ω | X i ω = a} ≤ 1 / q

/-- The first `n` letters are uniform on one set of `q` letters. -/
def Uniform (μ : Measure Ω) (X : ℕ → Ω → α) (n q : ℕ) : Prop := by
  classical
  exact ∃ S : Finset α, #S = q ∧
    ∀ i < n, ∀ a, μ.real {ω | X i ω = a} = if a ∈ S then 1 / (q : ℝ) else 0

variable [MeasurableSingletonClass α] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
  {n q : ℕ}

/-- **Random letters**, for any property `G` of words. -/
theorem random_letters (hq : 1 ≤ q) (hX : Spread μ X n q) (G : List α → Prop) (T : ℕ)
    (hT : ∀ choices : List α → Finset α, (∀ u, u.length < n → #(choices u) = q) →
      T ≤ Set.ncard {w ∈ paths choices n | G w}) :
    (T : ℝ) / q ^ n ≤ μ.real {ω | G (word X n ω)} :=
  PowerFree.Random.prob_ge hq hX.measurable hX.le G hT

private theorem equality (hq : 1 ≤ q) (hn : 2 ≤ n) (hX : Independent μ X n q) (G : List α → Prop)
    (T : ℕ) (hT : ∀ choices : List α → Finset α, (∀ u, u.length < n → #(choices u) = q) →
      T ≤ Set.ncard {w ∈ paths choices n | G w})
    (heq : ∀ L : ℕ → Finset α, (∀ i < n, #(L i) = q) →
      (Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ G w} = T ↔
        ∀ i < n, L i = L 0)) :
    μ.real {ω | G (word X n ω)} = T / q ^ n ↔ Uniform μ X n q := by
  classical
  have h := PowerFree.Random.prob_eq_iff hq hn hX.measurable hX.indep hX.le G hT heq
  unfold Uniform
  convert h
  rfl

/-! ## The inequality -/

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem match_trees (c : ℕ → ℕ) (h1 : 2 ≤ c 1)
    (hc : 4 ≤ q ∧ (∀ p, 1 ≤ p → c p + 1 ≤ c (p+1)) ∨
      q = 3 ∧ (∀ p, 1 ≤ p → c p + 2 ≤ c (p+1)))
    (hd : ∀ N, c (q-1) + (q-1) ≤ N → ¬ N ∣ c N)
    (choices : List α → Finset α)
    (h : ∀ u, u.length < n → #(choices u) = q) :
    Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} ≤
      Set.ncard {w ∈ paths choices n | Good c w} := by
  rcases hc with ⟨h4, hc⟩ | ⟨rfl, hc⟩
  · exact match_sequences c h1 hc q h4 hd n α choices h
  · exact match_sequences_three c h1 hc hd n α choices h

/-- Match sequences: a factor of period `p` must be shorter than `p + c p`. -/
theorem random_match_sequences (c : ℕ → ℕ) (h1 : 2 ≤ c 1)
    (hc : 4 ≤ q ∧ (∀ p, 1 ≤ p → c p + 1 ≤ c (p+1)) ∨
      q = 3 ∧ (∀ p, 1 ≤ p → c p + 2 ≤ c (p+1)))
    (hd : ∀ N, c (q-1) + (q-1) ≤ N → ¬ N ∣ c N) (hX : Spread μ X n q) :
    (Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} : ℝ) / q ^ n ≤
      μ.real {ω | Good c (word X n ω)} :=
  random_letters (by omega) hX _ _ (match_trees c h1 hc hd)

/-- Equality for match sequences and independent letters. -/
theorem random_match_sequences_eq (c : ℕ → ℕ) (h1 : 2 ≤ c 1)
    (hc : 4 ≤ q ∧ (∀ p, 1 ≤ p → c p + 1 ≤ c (p+1)) ∨
      q = 3 ∧ (∀ p, 1 ≤ p → c p + 2 ≤ c (p+1)))
    (hd : ∀ N, c (q-1) + (q-1) ≤ N → ¬ N ∣ c N)
    (hn : c 1 + 1 ≤ n) (hX : Independent μ X n q) :
    μ.real {ω | Good c (word X n ω)} =
      (Set.ncard {w : List (Fin q) | w.length = n ∧ Good c w} : ℝ) / q ^ n ↔ Uniform μ X n q :=
  equality (by omega) (by omega) hX _ _ (match_trees c h1 hc hd)
    fun L hL => fixed_lists_eq c h1 q hc hd n hn α L hL

/-- Words without `k`-th powers: `k ≥ 3` for three or more letters, `k ≥ 4` for two letters. -/
theorem random_power_free (k : ℕ) (hq : 3 ≤ q ∧ 3 ≤ k ∨ q = 2 ∧ 4 ≤ k) (hX : Spread μ X n q) :
    (Set.ncard {w : List (Fin q) | w.length = n ∧ KthPowerFree k w} : ℝ) / q ^ n ≤
      μ.real {ω | KthPowerFree k (word X n ω)} :=
  random_letters (by omega) hX _ _ fun choices h => power_free k q hq n α choices h

/-- `β`-free words: `β > 2` for three or more letters, and `β > 3` for two letters. -/
theorem random_exponent_free (β : ℝ) (hq : 3 ≤ q ∧ 2 < β ∨ q = 2 ∧ 3 < β) (hX : Spread μ X n q) :
    (Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentFree β w} : ℝ) / q ^ n ≤
      μ.real {ω | ExponentFree β (word X n ω)} :=
  random_letters (by omega) hX _ _ fun choices h => exponent_free β q hq n α choices h

/-- `β⁺`-free words: `β ≥ 2` for three or more letters, and `β ≥ 3` for two letters. -/
theorem random_exponent_plus_free (β : ℝ) (hq : 3 ≤ q ∧ 2 ≤ β ∨ q = 2 ∧ 3 ≤ β)
    (hX : Spread μ X n q) :
    (Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentPlusFree β w} : ℝ) / q ^ n ≤
      μ.real {ω | ExponentPlusFree β (word X n ω)} :=
  random_letters (by omega) hX _ _ fun choices h => exponent_plus_free β q hq n α choices h

/-! ## Equality for independent letters -/

/-- Equality for words without `k`-th powers. -/
theorem random_power_free_eq (k : ℕ) (hq : 3 ≤ q ∧ 3 ≤ k ∨ q = 2 ∧ 4 ≤ k) (hn : k ≤ n)
    (hX : Independent μ X n q) :
    μ.real {ω | KthPowerFree k (word X n ω)} =
      (Set.ncard {w : List (Fin q) | w.length = n ∧ KthPowerFree k w} : ℝ) / q ^ n ↔
        Uniform μ X n q :=
  equality (by omega) (by omega) hX _ _ (fun choices h => power_free k q hq n α choices h)
    fun L hL => power_free_eq k q hq n hn α L hL

/-- Equality for `β`-free words. -/
theorem random_exponent_free_eq (β : ℝ) (hq : 3 ≤ q ∧ 2 < β ∨ q = 2 ∧ 3 < β) (hn : β ≤ n)
    (hX : Independent μ X n q) :
    μ.real {ω | ExponentFree β (word X n ω)} =
      (Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentFree β w} : ℝ) / q ^ n ↔
        Uniform μ X n q := by
  have h2 : (2 : ℝ) ≤ n := by rcases hq with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  exact equality (by omega) (by exact_mod_cast h2) hX _ _
    (fun choices h => exponent_free β q hq n α choices h)
    fun L hL => exponent_free_eq β q hq n hn α L hL

/-- Equality for `β⁺`-free words. -/
theorem random_exponent_plus_free_eq (β : ℝ) (hq : 3 ≤ q ∧ 2 ≤ β ∨ q = 2 ∧ 3 ≤ β) (hn : β < n)
    (hX : Independent μ X n q) :
    μ.real {ω | ExponentPlusFree β (word X n ω)} =
      (Set.ncard {w : List (Fin q) | w.length = n ∧ ExponentPlusFree β w} : ℝ) / q ^ n ↔
        Uniform μ X n q := by
  have h2 : (2 : ℝ) ≤ n := by rcases hq with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  exact equality (by omega) (by exact_mod_cast h2) hX _ _
    (fun choices h => exponent_plus_free β q hq n α choices h)
    fun L hL => exponent_plus_free_eq β q hq n hn α L hL

end Check

#print axioms Check.random_letters
#print axioms Check.random_match_sequences
#print axioms Check.random_match_sequences_eq
#print axioms Check.random_power_free
#print axioms Check.random_power_free_eq
#print axioms Check.random_exponent_free
#print axioms Check.random_exponent_free_eq
#print axioms Check.random_exponent_plus_free
#print axioms Check.random_exponent_plus_free_eq
