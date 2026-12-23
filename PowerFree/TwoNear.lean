module

public import PowerFree.TwoPayers

@[expose] public section

/-!
# Two letters: one class of exponents

`Near c l r` says that the match sequence `c` belongs to a slope `2 + ε` with `ε` between `l` and
`r`. All these sequences agree with the least one for small periods, so one check covers the class.
-/

namespace PowerFree

variable {α : Type} {c : ℕ → ℕ}

/-- The values `c p` are the next integers after `(2 + ε) p`, for some `ε` between `l` and `r`. -/
structure Near (c : ℕ → ℕ) (l r : ℝ) : Prop where
  seq : MatchSeq c 2
  lower : ∀ p, 1 ≤ p → (2 + l) * p < c p
  upper : ∀ p, 1 ≤ p → (c p : ℝ) < (2 + r) * p + 1

theorem near_floor {x l r : ℝ} (h2 : 2 ≤ x) (hl : 2 + l ≤ x) (hr : x < 2 + r) :
    Near (fun p => ⌊x*p⌋₊ + 1) l r := by
  refine ⟨(exponentSeq_floor (by linarith)).matchSeq (by norm_num) (by exact_mod_cast h2),
    fun p _ => ?_, fun p hp => ?_⟩
  · have h1 := Nat.lt_floor_add_one (x*p)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) p]
  · have h1 := Nat.floor_le (show 0 ≤ x*p by positivity)
    have h3 : (0:ℝ) < p := by exact_mod_cast hp
    push_cast
    nlinarith

theorem near_ceil {x l r : ℝ} (h2 : 2 ≤ x) (hl : 2 + l < x) (hr : x ≤ 2 + r) :
    Near (fun p => ⌈x*p⌉₊) l r := by
  refine ⟨(exponentSeq_ceil (by linarith)).matchSeq (by norm_num) (by exact_mod_cast h2),
    fun p hp => ?_, fun p _ => ?_⟩
  · have h1 := Nat.le_ceil (x*p)
    have h3 : (0:ℝ) < p := by exact_mod_cast hp
    nlinarith
  · have h1 := Nat.ceil_lt_add_one (show 0 ≤ x*p by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) p]

/-- The programs accept the class that begins at `a / b`. The checks are separate, so that each
needs little memory. -/
structure Accepted (a b K Q : ℕ) : Prop where
  base : baseOk (least a b) = true
  growth : growthOk (least a b) Q = true
  words : ∀ L ≤ 3, 1 ≤ L → gainsOk (least a b) K L = true
  ret₁ : returnOk (least a b) K Q 1 = true
  ret₂ : returnOk (least a b) K Q 2 = true
  ret₃ : returnOk (least a b) K Q 3 = true
  small₁ : returnSmallOk (least a b) 1 = true
  small₂ : returnSmallOk (least a b) 2 = true
  small₃ : least a b 4 = 12 ∨ returnSmallOk (least a b) 3 = true
  old₁ : oldOk (least a b) K Q 1 = true
  old₂ : oldOk (least a b) K Q 2 = true

/-- The class from `a / b` to `a' / b'`, whose sequences agree up to period `K`. -/
theorem Accepted.treeBound {a b a' b' K Q : ℕ} (h : Accepted a b K Q) (hab : a < b) (hb' : 0 < b')
    (hK : 4 ≤ K) (hQ : 2 ≤ Q) (heq : ∀ p ≤ K, a' * p ≤ b' * (a * p / b + 1))
    (hlong : least a b 4 = 12 → least a b 2 = 6 ∧ least a b 3 = 9 ∧ 14 ≤ least a b 5 ∧
      17 ≤ least a b 6 ∧ 20 ≤ least a b 7 ∧ 23 ≤ least a b 8)
    (hc : Near c (a / b) (a' / b')) : TreeBound c (Fin 2) α := by
  have hb : (0:ℝ) < b := by exact_mod_cast (Nat.zero_le a).trans_lt hab
  have hb'' : (0:ℝ) < b' := by exact_mod_cast hb'
  have hle : ∀ p, 1 ≤ p → least a b p ≤ c p := fun p hp => by
    have h1 := hc.lower p hp
    have h2 : b * (2*p) + a*p < b * c p := by
      have h3 := mul_lt_mul_of_pos_left h1 hb
      rw [show (b:ℝ) * ((2 + a/b) * p) = b * (2*p) + a*p by field_simp] at h3
      exact_mod_cast h3
    have h3 : a*p/b < c p - 2*p := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.sub_mul, Nat.mul_comm (c p), Nat.mul_comm (2*p)]
      omega
    unfold least
    generalize a*p/b = q at h3 ⊢
    omega
  have heq' : ∀ p, 1 ≤ p → p ≤ K → c p = least a b p := fun p hp hpK => by
    refine le_antisymm ?_ (hle p hp)
    have h1 := hc.upper p hp
    have h2 : b' * c p < b' * (2*p + 1) + a'*p := by
      have h3 := mul_lt_mul_of_pos_left h1 hb''
      rw [show (b':ℝ) * ((2 + a'/b') * p + 1) = b' * (2*p+1) + a'*p by field_simp; ring] at h3
      exact_mod_cast h3
    have h3 := heq p hpK
    have h4 : b' * c p < b' * (2*p + 1 + (a*p/b + 1)) := by
      rw [Nat.mul_add b' (2*p+1)]
      omega
    have h5 := Nat.lt_of_mul_lt_mul_left h4
    unfold least
    generalize a*p/b = q at h5 ⊢
    omega
  have hone : c 1 = 3 := by
    rw [heq' 1 le_rfl (by omega), least, Nat.mul_one a, Nat.div_eq_of_lt hab]
  refine Class.treeBound (c₀ := least a b) (K := K) (Q := Q)
    ⟨⟨hc.seq, hone, hle, heq'⟩, ⟨hK, hQ, fun p hp => by
      unfold least
      generalize a*p/b = q
      omega, fun N i _ => by
      have := Nat.div_le_div_right (c := b) (Nat.mul_le_mul_left a (Nat.le_add_right N i))
      unfold least
      generalize a*N/b = q at this ⊢
      generalize a*(N+i)/b = q' at this ⊢
      omega, hlong, h.base, h.growth, fun L h1 h3 => h.words L h3 h1,
      fun L h1 h3 => ?_, fun L h1 h3 => ?_, fun L h1 h2 => ?_⟩⟩
  · interval_cases L
    exacts [h.ret₁, h.ret₂, h.ret₃]
  · interval_cases L
    exacts [Or.inr h.small₁, Or.inr h.small₂, h.small₃.imp (fun h => ⟨rfl, h⟩) id]
  · interval_cases L
    exacts [h.old₁, h.old₂]

end PowerFree
