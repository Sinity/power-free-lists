module

public import PowerFree.Gap
public import PowerFree.ThreeGrowth

@[expose] public section

/-!
# Gaps for three letters and exponents up to `5/2`

`LowSeq.sum_W_le` bounds the sums `∑ W i * x ^ i` that occur in fees and losses. `LowSeq.growthRate`
bounds the words that complete a power beginning before the last letter of the history. The powers
of period 2 that begin exactly one letter before it are counted separately (`card_period_two`).

The gap for the letter `o` that returns uses all continuations of `S o p` (`F_return`): after
`o S o` no word that begins with `p` is good. If `c N = N + 1` for `N = |S| + 1`, one letter is
forbidden after `S o p`, and the gap covers the whole fee (`LowSeq.gap_return_zero`), even together
with the costs from second payers (`Absorbed`, `LowSeq.crossing_add_le`).
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (wordsOf mem_wordsOf geom_le)

variable {β : Type} [Fintype β] [Inhabited β] {c : ℕ → ℕ}

/-! ## Sums over the counts -/

theorem LowSeq.W_two_add_le (hs : LowSeq c) (hq : Fintype.card β = 3) (j : ℕ) :
    (W c β (j+2) : ℝ) ≤ 8 * (2753/1000)^j := by
  induction j with
  | zero =>
    obtain ⟨w1, d0⟩ := hs.first (β := β) hq
    have h1 := W_succ_add_doubled_le (β := β) hs.one 0
    change W c β 2 + doubled c β 0 ≤ _ * W c β 1 at h1
    rw [w1, d0, hq] at h1
    have h2 : (W c β 2 : ℝ) ≤ (8:ℕ) := by exact_mod_cast (show W c β 2 ≤ 8 by omega)
    simpa using h2
  | succ j ih =>
    have h1 := W_succ_add_doubled_le (β := β) hs.one (j+1)
    rw [hq] at h1
    have h2 : (W c β (j+1+2) : ℝ) + doubled c β (j+1) ≤ 3 * W c β (j+2) := by exact_mod_cast h1
    have h3 : 247/1000 * (W c β (j+2) : ℝ) ≤ doubled c β (j+1) := (hs.growth hq (j+1)).2.1
    rw [pow_succ]
    linarith

theorem LowSeq.sum_W_le (hs : LowSeq c) (hq : Fintype.card β = 3) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : 2753/1000 * x < 1) (s : Finset ℕ) :
    ∑ i ∈ s, (W c β i : ℝ) * x^i ≤ 1 + 3 * x + 8 * x^2 / (1 - 2753/1000 * x) := by
  obtain ⟨n, hn⟩ : ∃ n, s ⊆ range (n+1+1) :=
    ⟨s.sup id, (subset_range_sup_succ s).trans (range_mono (by omega))⟩
  calc _ ≤ ∑ i ∈ range (n+1+1), (W c β i : ℝ) * x^i :=
        sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => by positivity
    _ = ∑ j ∈ range n, (W c β (j+2) : ℝ) * x^(j+2) + 3 * x + 1 := by
        rw [sum_range_succ', sum_range_succ', W_zero hs.matchSeq, Nat.zero_add,
          (hs.first (β := β) hq).1]
        norm_num
    _ ≤ ∑ j ∈ range n, 8 * x^2 * (2753/1000 * x)^j + 3 * x + 1 := by
        refine add_le_add (add_le_add (sum_le_sum fun j _ => ?_) le_rfl) le_rfl
        calc _ ≤ 8 * (2753/1000)^j * x^(j+2) :=
              mul_le_mul_of_nonneg_right (hs.W_two_add_le hq j) (by positivity)
          _ = _ := by rw [mul_pow, pow_add]; ring
    _ ≤ 8 * x^2 * (1/(1 - 2753/1000 * x)) + 3 * x + 1 := by
        rw [← mul_sum]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (geom_le (by positivity) h1 _)
          (by positivity)) le_rfl) le_rfl
    _ = _ := by ring

/-- The cost of a pair `(a, i)`, up to a constant, if `c` grows by one with every step. -/
noncomputable def pairWeight (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] (x : ℕ × ℕ) : ℝ :=
  (197/500)^x.1 * ((W c β x.2 : ℝ) * ((197/500)^2)^x.2)

theorem pairWeight_nonneg (x : ℕ × ℕ) : 0 ≤ pairWeight c β x := by
  unfold pairWeight
  positivity

/-- The double sums over `a` and `i` are at most the product of two simple ones. -/
theorem LowSeq.sum_pairs_le (hs : LowSeq c) (hq : Fintype.card β = 3) (s : Finset (ℕ × ℕ)) :
    ∑ x ∈ s, pairWeight c β x ≤ 29744/10000 := by
  unfold pairWeight
  calc _ ≤ ∑ x ∈ s.image Prod.fst ×ˢ s.image Prod.snd,
          (197/500 : ℝ)^x.1 * ((W c β x.2 : ℝ) * ((197/500)^2)^x.2) :=
        sum_le_sum_of_subset_of_nonneg subset_product fun _ _ _ => by positivity
    _ = (∑ a ∈ s.image Prod.fst, (197/500 : ℝ)^a) *
          ∑ i ∈ s.image Prod.snd, (W c β i : ℝ) * ((197/500)^2)^i := by
        rw [sum_product, sum_mul_sum]
    _ ≤ 1/(1 - 197/500) * (1 + 3 * (197/500)^2 +
          8 * ((197/500)^2)^2 / (1 - 2753/1000 * (197/500)^2)) :=
        mul_le_mul (geom_le (by norm_num) (by norm_num) _)
          (hs.sum_W_le hq (by norm_num) (by norm_num) _)
          (sum_nonneg fun _ _ => by positivity) (by norm_num)
    _ ≤ _ := by norm_num

/-- An exponent for each pair `(a, i)`: `w` for period 3, `u` for periods 4 and 5, `v` for the
longer ones. -/
def pairExp (w u v : ℕ) (x : ℕ × ℕ) : ℕ :=
  if x.1 + x.2 = 1 then w else if x.1 + x.2 ≤ 3 then u else v

theorem LowSeq.sum_pairExp_le (hs : LowSeq c) (hq : Fintype.card β = 3) {w u v : ℕ} (hw : w ≤ v)
    (hu : u ≤ v) {M : Finset (ℕ × ℕ)} (hM : (0, 0) ∉ M) :
    ∑ x ∈ M, (197/500 : ℝ)^(pairExp w u v x) * pairWeight c β x ≤
      (197/500)^v * (19744/10000) + ((197/500)^w - (197/500)^v) * (85971/100000) +
        ((197/500)^u - (197/500)^v) * (82332/100000) := by
  have hc := hs.matchSeq
  have w1 := (hs.first (β := β) hq).1
  have w2 : (W c β 2 : ℝ) ≤ 8 := by simpa using hs.W_two_add_le (β := β) hq 0
  have w3 : (W c β 3 : ℝ) ≤ 22024/1000 := by
    have h := hs.W_two_add_le (β := β) hq 1
    norm_num at h ⊢
    linarith
  have h1 : ∑ x ∈ M, pairWeight c β x ≤ 19744/10000 := by
    have h := hs.sum_pairs_le hq (insert (0, 0) M)
    rw [sum_insert hM] at h
    have h0 : pairWeight c β (0, 0) = 1 := by simp [pairWeight, W_zero hc]
    linarith
  have h2 : ∑ x ∈ M.filter (fun x => x.1 + x.2 = 1), pairWeight c β x ≤ 85971/100000 := by
    refine (sum_le_sum_of_subset_of_nonneg (t := {(1, 0), (0, 1)}) (fun x hx => ?_)
      fun x _ _ => pairWeight_nonneg x).trans ?_
    · obtain ⟨a, i⟩ := x
      have h := (mem_filter.mp hx).2
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h ⊢
      omega
    · rw [sum_insert (by simp), sum_singleton]
      simp only [pairWeight, W_zero hc, w1]
      norm_num
  have h3 : ∑ x ∈ M.filter (fun x => 2 ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ 3), pairWeight c β x ≤
      82332/100000 := by
    refine (sum_le_sum_of_subset_of_nonneg
      (t := {(2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3)}) (fun x hx => ?_)
      fun x _ _ => pairWeight_nonneg x).trans ?_
    · obtain ⟨a, i⟩ := x
      have h := (mem_filter.mp hx).2
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h ⊢
      omega
    · rw [sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_insert (by simp),
        sum_insert (by simp), sum_insert (by simp), sum_singleton]
      simp only [pairWeight, W_zero hc, w1]
      norm_num
      linarith
  have h4 : ∀ x ∈ M, (197/500 : ℝ)^(pairExp w u v x) * pairWeight c β x =
      (197/500)^v * pairWeight c β x +
      (if x.1 + x.2 = 1 then ((197/500)^w - (197/500)^v) * pairWeight c β x else 0) +
      (if 2 ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ 3 then ((197/500)^u - (197/500)^v) * pairWeight c β x
        else 0) := by
    rintro ⟨a, i⟩ hx
    have h0 : 1 ≤ a + i := by
      by_contra hn
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ i = 0 := by omega
      exact hM hx
    simp only [pairExp]
    by_cases g1 : a + i = 1
    · rw [ite_eq_left g1, ite_eq_left g1, ite_eq_right (by omega)]
      ring
    · by_cases g2 : a + i ≤ 3
      · rw [ite_eq_right g1, ite_eq_left g2, ite_eq_right g1, ite_eq_left ⟨by omega, g2⟩]
        ring
      · rw [ite_eq_right g1, ite_eq_right g2, ite_eq_right g1, ite_eq_right fun h => g2 h.2]
        ring
  have hle : ∀ {m : ℕ}, m ≤ v → (0:ℝ) ≤ (197/500)^m - (197/500)^v := fun hm =>
    sub_nonneg.mpr (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm)
  rw [sum_congr rfl h4, sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter,
    ← mul_sum, ← mul_sum]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (hle hw))) (mul_le_mul_of_nonneg_left h3 (hle hu))

/-! ## Words that complete a power -/

/-- Two different letters: the words after them are half of those that do not begin with a doubled
letter. -/
theorem two_mul_F_pair (hq : Fintype.card β = 3) {x y : β} (hxy : x ≠ y) (k : ℕ) :
    2 * F c [x, y] k + doubled c β k = W c β (k+1) := by
  have h1 : W c β (k+1) = ∑ a : β, F c [x, a] k := by
    rw [← F_single x (k+1), F_succ]
    rfl
  have h2 : ∀ a ∈ univ.erase x, F c [x, a] k = F c [x, y] k := by
    intro a ha
    have h3 := F_perm (c := c) (Equiv.swap a y) [x, a] k
    rw [List.map_cons, List.map_cons, List.map_nil, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (ne_of_mem_erase ha).symm hxy] at h3
    exact h3.symm
  rw [h1, ← add_sum_erase univ _ (mem_univ x), sum_congr rfl h2, sum_const,
    card_erase_of_mem (mem_univ x), card_univ, hq, F_pair, smul_eq_mul]
  omega

/-- Words after `y` that begin with `x y x`, as after a history that ends with `x y`. -/
theorem card_period_two (hs : LowSeq c) (hq : Fintype.card β = 3) (x y : β) (S : Finset (List β))
    (k : ℕ) (hS : ∀ v ∈ S, v.length = k + 3 ∧ Good c (y :: v) ∧
      v[0]? = some x ∧ v[1]? = some y ∧ v[2]? = some x) :
    S.card ≤ W c β k ∧ ∀ n, k = n + 1 → 2 * S.card ≤ W c β k + doubled c β n := by
  have form : ∀ v ∈ S, v = x :: y :: x :: v.drop 3 := by
    intro v hv
    obtain ⟨h1, -, h2, h3, h4⟩ := hS v hv
    match v, h1 with
    | a :: b :: d :: v', _ =>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h2 h3 h4
      rw [h2, h3, h4]
      rfl
  have hinj : Set.InjOn (List.drop 3) (S : Set (List β)) := by
    intro v hv w hw h
    rw [form v hv, form w hw, show v.drop 3 = w.drop 3 from h]
  have hgood : ∀ v ∈ S, Good c (y :: x :: y :: x :: v.drop 3) := by
    intro v hv
    rw [← form v hv]
    exact (hS v hv).2.1
  constructor
  · rw [← F_single x k]
    refine card_le_card_of_injOn (List.drop 3) (fun v hv => ?_) hinj
    exact mem_filter.mpr ⟨mem_wordsOf.mpr (by rw [List.length_drop, (hS v hv).1]; omega),
      Good.right (x := [y, x, y]) (by simpa using hgood v hv)⟩
  · rintro n rfl
    rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · simp
    have hxy : x ≠ y := by
      rintro rfl
      refine hgood v₀ hv₀ 0 1 ⟨one_pos, by simp [hs.one], fun i hi => ?_⟩
      rw [hs.one] at hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> rfl
    have h1 : S.card ≤ ∑ b ∈ univ.erase y, F c [x, b] n := by
      calc _ ≤ ((wordsOf β (n+1)).filter fun v => Good c (x :: v) ∧ v[0]? ≠ some y).card := by
            refine card_le_card_of_injOn (List.drop 3) (fun v hv => ?_) hinj
            refine mem_filter.mpr ⟨mem_wordsOf.mpr (by rw [List.length_drop, (hS v hv).1]; omega),
              Good.right (x := [y, x, y]) (by simpa using hgood v hv), fun h => ?_⟩
            have hl : 1 ≤ (v.drop 3).length := by rw [List.length_drop, (hS v hv).1]; omega
            refine hgood v hv 0 2 ⟨two_pos, ?_, fun i hi => ?_⟩
            · rw [hs.two]
              simp only [List.length_cons]
              omega
            · rw [hs.two] at hi
              have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
              rcases this with rfl | rfl | rfl
              · rfl
              · rfl
              · exact h.symm
        _ = ∑ b, ((wordsOf β n).filter fun v =>
              Good c (x :: b :: v) ∧ (b :: v)[0]? ≠ some y).card :=
            card_filter_cons (fun v => Good c (x :: v) ∧ v[0]? ≠ some y) n
        _ ≤ _ := by
            rw [← add_sum_erase univ _ (mem_univ y), filter_false_of_mem (by simp), card_empty,
              Nat.zero_add]
            exact sum_le_sum fun b _ => card_le_card fun v hv => by
              obtain ⟨h1, h2, -⟩ := mem_filter.mp hv
              exact mem_filter.mpr ⟨h1, h2⟩
    have h2 : W c β (n+1) = F c [x, y] n + ∑ b ∈ univ.erase y, F c [x, b] n := by
      rw [add_sum_erase univ (fun b => F c [x, b] n) (mem_univ y), ← F_single x (n+1), F_succ]
      rfl
    have h3 := two_mul_F_pair (c := c) hq hxy n
    omega

/-- The share of the words that complete a power of period 3 (with `c 3 ≥ w + 4`), 4 or 5 (with
`c p ≥ p + 1 + u`), or at least 6 (with `c p ≥ p + 1 + v`). -/
noncomputable def longRate (w u v : ℕ) : ℝ :=
  (197/500)^3 * ((197/500)^v * (19744/10000) + ((197/500)^w - (197/500)^v) * (85971/100000) +
    ((197/500)^u - (197/500)^v) * (82332/100000))

/-- The words that complete a power, except those of period 2. -/
theorem LowSeq.card_long_le (hs : LowSeq c) (hq : Fintype.card β = 3) {w u v : ℕ} (hw : w ≤ v)
    (hu : u ≤ v) (h3 : w + 4 ≤ c 3) (h4 : ∀ p, 4 ≤ p → p + 1 + u ≤ c p)
    (h6 : ∀ p, 6 ≤ p → p + 1 + v ≤ c p) {t : List β} {y : β} {S : Finset (List β)} {k : ℕ}
    (hS : ∀ v ∈ S, v.length = k ∧ Good c (y :: v) ∧
      ¬ (Power c (t ++ [y] ++ v) (t.length-1) 2 ∧ 1 ≤ t.length) ∧
      ∃ s p, Power c (t ++ [y] ++ v) s p ∧ s + 1 ≤ t.length ∧ t.length + 1 ≤ s + p) :
    (S.card : ℝ) ≤ longRate w u v * W c β k := by
  have hc := hs.matchSeq
  have hW : (0:ℝ) ≤ W c β k := by positivity
  refine (count_crossing_filter hc (fun x => x ≠ (0, 0)) (t ++ [y]) y S (e := 1) (k := k)
    (by simp) fun v hv => ?_).trans ?_
  · obtain ⟨h1, h2, hn, s, p, h3, h4, h5⟩ := hS v hv
    have hl : (t ++ [y]).length = t.length + 1 := by simp
    refine ⟨h1, h2, s, p, h3, by omega, by omega, fun h => hn ?_⟩
    simp only [hl, Prod.mk.injEq] at h
    obtain rfl : p = 2 := by omega
    obtain rfl : s = t.length - 1 := by omega
    exact ⟨h3, by omega⟩
  set M := (crossingPairs c 1 k).filter fun x => x ≠ (0, 0)
  calc _ ≤ ∑ x ∈ M, (197/500 : ℝ)^3 * ((197/500 : ℝ)^(pairExp w u v x) * pairWeight c β x) *
        W c β k := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨hx, hx0⟩ := mem_filter.mp hx
        have h7 := (mem_filter.mp hx).2
        have h8 : 3 + pairExp w u v x + x.1 + 2*x.2 ≤ x.2 + c (1+1+x.1+x.2) := by
          obtain ⟨a, i⟩ := x
          have h9 : 1 ≤ a + i := by
            by_contra hn
            obtain ⟨rfl, rfl⟩ : a = 0 ∧ i = 0 := by omega
            exact hx0 rfl
          simp only [pairExp]
          split_ifs with g1 g2
          · rw [show 1 + 1 + a + i = 3 by omega]
            omega
          · have := h4 (1+1+a+i) (by omega)
            omega
          · have := h6 (1+1+a+i) (by omega)
            omega
        have h5 : (197/500 : ℝ)^(x.2 + c (1+1+x.1+x.2)) ≤
            (197/500)^(3 + pairExp w u v x + x.1 + 2*x.2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h8
        have h9 : (W c β (k - (x.2 + c (1+1+x.1+x.2))) : ℝ) ≤
            (197/500)^(x.2 + c (1+1+x.1+x.2)) * W c β k :=
          ratio_of_step (by norm_num) (fun j _ => (hs.growth hq j).1) h7
        calc _ ≤ (W c β x.2 : ℝ) *
              ((197/500)^(3 + pairExp w u v x + x.1 + 2*x.2) * W c β k) :=
              mul_le_mul_of_nonneg_left
                (h9.trans (mul_le_mul_of_nonneg_right h5 hW)) (by positivity)
          _ = _ := by unfold pairWeight; rw [pow_add, pow_add, pow_add, pow_mul]; ring
    _ = (197/500 : ℝ)^3 * (∑ x ∈ M, (197/500 : ℝ)^(pairExp w u v x) * pairWeight c β x) *
          W c β k := by rw [mul_sum, sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hs.sum_pairExp_le hq hw hu (by simp [M])) (by norm_num)) hW

/-- All words that complete a power. The first summand is for period 2. -/
theorem LowSeq.crossingLe (hs : LowSeq c) (hq : Fintype.card β = 3) {w u v : ℕ} (hw : w ≤ v)
    (hu : u ≤ v) (h3 : w + 4 ≤ c 3) (h4 : ∀ p, 4 ≤ p → p + 1 + u ≤ c p)
    (h6 : ∀ p, 6 ≤ p → p + 1 + v ≤ c p) {κ : ℝ} (hκ0 : 1/16 ≤ κ)
    (hκ : 3953/100000 + longRate w u v ≤ κ) : CrossingLe c β κ := by
  intro t y S k hS
  have hc := hs.matchSeq
  have hW : (0:ℝ) ≤ W c β k := by positivity
  have hr : ∀ i ≤ k, (W c β (k-i) : ℝ) ≤ (197/500)^i * W c β k := fun i hi =>
    ratio_of_step (by norm_num) (fun j _ => (hs.growth hq j).1) hi
  -- the powers of period 2 that begin with the last two letters
  let S₀ := S.filter fun v => Power c (t ++ [y] ++ v) (t.length-1) 2 ∧ 1 ≤ t.length
  let S₁ := S.filter fun v => ¬ (Power c (t ++ [y] ++ v) (t.length-1) 2 ∧ 1 ≤ t.length)
  have h1 : (S₁.card : ℝ) ≤ longRate w u v * W c β k :=
    hs.card_long_le hq hw hu h3 h4 h6 (t := t) (y := y) fun v hv => by
      obtain ⟨hv, hn⟩ := mem_filter.mp hv
      obtain ⟨g1, g2, g3⟩ := hS v hv
      exact ⟨g1, g2, hn, g3⟩
  have h0 : (S₀.card : ℝ) ≤ 3953/100000 * W c β k ∨
      k = 3 ∧ S₀.card ≤ 1 := by
    rcases S₀.eq_empty_or_nonempty with he | ⟨v₀, hv₀⟩
    · left
      rw [he, card_empty, Nat.cast_zero]
      exact mul_nonneg (by norm_num) hW
    have ht := (mem_filter.mp hv₀).2.2
    have hk : 3 ≤ k := by
      have h2 := (mem_filter.mp hv₀).2.1.2.1
      rw [hs.two, List.length_append, List.length_append, List.length_singleton,
        (hS v₀ (mem_filter.mp hv₀).1).1] at h2
      omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k-3, by omega⟩
    obtain ⟨x, hx⟩ : ∃ x, t[t.length-1]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨h2, h3⟩ := card_period_two hs hq x y S₀ j fun v hv => by
      obtain ⟨hv, hP, -⟩ := mem_filter.mp hv
      obtain ⟨g1, g2, -⟩ := hS v hv
      have e0 := hP.2.2 0 (by rw [hs.two]; omega)
      have e1 := hP.2.2 1 (by rw [hs.two]; omega)
      have e2 := hP.2.2 2 (by rw [hs.two]; omega)
      have g : ∀ i, (t ++ [y] ++ v)[t.length + 1 + i]? = v[i]? := fun i => by
        rw [List.getElem?_append_right (by simp), List.length_append, List.length_singleton,
          Nat.add_sub_cancel_left]
      have g' : (t ++ [y] ++ v)[t.length]? = some y := by simp
      have g'' : (t ++ [y] ++ v)[t.length - 1]? = some x := by
        rw [List.append_assoc, List.getElem?_append_left (by omega), hx]
      have f0 : v[0]? = some x := by
        rw [← g 0, show t.length + 1 + 0 = t.length - 1 + 2 + 0 by omega, ← e0]
        exact g''
      have f1 : v[1]? = some y := by
        rw [← g 1, show t.length + 1 + 1 = t.length - 1 + 2 + 1 by omega, ← e1,
          show t.length - 1 + 1 = t.length by omega, g']
      refine ⟨g1, g2, f0, f1, ?_⟩
      rw [← g 2, show t.length + 1 + 2 = t.length - 1 + 2 + 2 by omega, ← e2,
        show t.length - 1 + 2 = t.length + 1 + 0 by omega, g 0, f0]
    have r3 := hr 3 (by omega)
    rw [Nat.add_sub_cancel] at r3
    rcases j with _ | n
    · right
      rw [W_zero hc] at h2
      exact ⟨rfl, h2⟩
    left
    have h4 : 2 * (S₀.card : ℝ) ≤ W c β (n+1) + doubled c β n := by exact_mod_cast h3 n rfl
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨w1, d0⟩ := hs.first (β := β) hq
      have w2 : 8 ≤ W c β 2 := by
        have h5 := (hs.growth hq (β := β) 1).1
        rw [w1] at h5
        by_contra hn
        have h6 : (W c β 2 : ℝ) ≤ 7 := by exact_mod_cast (show W c β 2 ≤ 7 by omega)
        change ((3:ℕ):ℝ) ≤ 197/500 * W c β 2 at h5
        norm_num at h5
        linarith
      have w2' : (8:ℝ) ≤ W c β 2 := by exact_mod_cast w2
      have r2 : (W c β 2 : ℝ) ≤ (197/500)^2 * W c β (0+1+3) := hr 2 (by omega)
      rw [Nat.zero_add, w1, d0] at h4
      norm_num at h4 r2 ⊢
      linarith
    · have h5 := (hs.growth hq (β := β) n).2.2 hn
      norm_num at r3 ⊢
      linarith
  have h2 : (S.card : ℝ) = S₀.card + S₁.card := by
    exact_mod_cast (card_filter_add_card_filter_not
      (s := S) (fun v => Power c (t ++ [y] ++ v) (t.length-1) 2 ∧ 1 ≤ t.length)).symm
  rcases h0 with h0 | ⟨rfl, h0⟩
  · have h5 := mul_le_mul_of_nonneg_right hκ hW
    linarith
  · -- three letters are left, and no other power fits
    have h3 : S₁.card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro v hv hn
      obtain ⟨g1, -, s, p, g2, g3, g4⟩ := hS v hv
      have g5 := g2.2.1
      have g6 := hc.add_sub_le le_rfl g2.1
      rw [hs.one] at g6
      rw [List.length_append, List.length_append, List.length_singleton, g1] at g5
      obtain rfl : p = 2 := by omega
      obtain rfl : s = t.length - 1 := by omega
      exact hn ⟨g2, by omega⟩
    have h4 := hr 3 le_rfl
    rw [Nat.sub_self, W_zero hc] at h4
    have h5 : (S₀.card : ℝ) ≤ 1 := by exact_mod_cast h0
    have h6 := mul_le_mul_of_nonneg_right hκ0 hW
    rw [h2, h3]
    norm_num at h4 ⊢
    linarith

theorem LowSeq.growthRate (hs : LowSeq c) (hq : Fintype.card β = 3) :
    GrowthRate c β (197/500) (1603/10000) :=
  have h : ∀ p, 1 ≤ p → p + 1 ≤ c p := fun p hp => by
    have := hs.matchSeq.add_sub_le le_rfl hp
    rw [hs.one] at this
    omega
  ⟨by norm_num, by norm_num, fun k => (hs.growth hq k).1,
    hs.crossingLe hq (w := 0) (u := 0) (v := 0) le_rfl le_rfl (h 3 (by omega))
      (fun p hp => h p (by omega)) (fun p hp => h p (by omega)) (by norm_num)
      (by norm_num [longRate])⟩

/-! ## The first payer, and the gap if `c N = N + 1` -/

/-- A bound for the costs `f` that a fresh edge takes over as second payer, if `t` is the smallest
period of these words minus the length of the letters behind the edge. -/
def Absorbed (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] (e k : ℕ) (f : ℝ) : Prop :=
  f ≤ 0 ∨ c e ≤ k ∧ ∃ t, e < t ∧ c e + (t - e) + 1 ≤ c t ∧
    f ≤ 606/1000 * (197/500)^(t-e) * W c β (k - c e)

theorem LowSeq.absorbed_mono (hs : LowSeq c) (hq : Fintype.card β = 3) {e N k : ℕ} {f : ℝ}
    (he : 1 ≤ e) (heN : e ≤ N) (h : Absorbed c β N k f) : Absorbed c β e k f := by
  rcases h with h | ⟨hk, t, h1, h2, h3⟩
  · exact Or.inl h
  have h4 := hs.matchSeq.add_sub_le he heN
  refine Or.inr ⟨by omega, t, by omega, by omega, h3.trans ?_⟩
  have h5 := (hs.growthRate hq (β := β)).ratio (k := k - c e) (i := c N - c e) (by omega)
  rw [show k - c e - (c N - c e) = k - c N by omega] at h5
  have h6 : (197/500 : ℝ)^(c N - c e) ≤ (197/500)^(N - e) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc _ ≤ 606/1000 * (197/500 : ℝ)^(t-N) * ((197/500)^(N-e) * W c β (k - c e)) :=
        mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_right h6 (by positivity)))
          (by positivity)
    _ = _ := by rw [show t - e = t - N + (N - e) by omega, pow_add]; ring

/-- The cost of a pair. If `c` grows by `s` more than the number of steps, the factor is
`(197/500) ^ s`. -/
theorem LowSeq.term_le (hs : LowSeq c) (hq : Fintype.card β = 3) {e k s : ℕ} (hk : c e ≤ k)
    {x : ℕ × ℕ} (hx : x ∈ crossingPairs c e k)
    (h : c e + (1 + x.1 + x.2) + s ≤ c (e+1+x.1+x.2)) :
    (W c β x.2 : ℝ) * W c β (k - (x.2 + c (e+1+x.1+x.2))) ≤
      197/500 * (197/500)^s * pairWeight c β x * W c β (k - c e) := by
  have h3 := (mem_filter.mp hx).2
  have h5 := (hs.growthRate hq (β := β)).ratio (k := k - c e)
    (i := x.2 + c (e+1+x.1+x.2) - c e) (by omega)
  rw [show k - c e - (x.2 + c (e+1+x.1+x.2) - c e) = k - (x.2 + c (e+1+x.1+x.2)) by omega] at h5
  have h6 : (197/500 : ℝ)^(x.2 + c (e+1+x.1+x.2) - c e) ≤ (197/500)^(1 + s + x.1 + 2*x.2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc _ ≤ (W c β x.2 : ℝ) * ((197/500)^(1 + s + x.1 + 2*x.2) * W c β (k - c e)) :=
        mul_le_mul_of_nonneg_left
          (h5.trans (mul_le_mul_of_nonneg_right h6 (by positivity))) (by positivity)
    _ = _ := by unfold pairWeight; rw [pow_add, pow_add, pow_add, pow_mul, pow_one]; ring

/-- The fee of the first payer, together with absorbed costs. If `c t` is large, the first payer
pays less for period `t`. -/
theorem LowSeq.crossing_add_le (hs : LowSeq c) (hq : Fintype.card β = 3) {e k : ℕ} {f : ℝ}
    (he : 1 ≤ e) (hk : c e ≤ k) (hf : Absorbed c β e k f) :
    crossing c β e k + f ≤ 1172/1000 * W c β (k - c e) := by
  have hc := hs.matchSeq
  have hW : (0:ℝ) ≤ W c β (k - c e) := by positivity
  have hstep : ∀ x : ℕ × ℕ, c e + (1 + x.1 + x.2) + 0 ≤ c (e+1+x.1+x.2) := fun x => by
    have := hc.add_sub_le he (show e ≤ e + 1 + x.1 + x.2 by omega)
    omega
  have hle : ∀ M ⊆ crossingPairs c e k,
      ∑ x ∈ M, (W c β x.2 : ℝ) * W c β (k - (x.2 + c (e+1+x.1+x.2))) ≤
        197/500 * (∑ x ∈ M, pairWeight c β x) * W c β (k - c e) := fun M hM => by
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun x hx => ?_
    simpa using hs.term_le hq hk (hM hx) (hstep x)
  unfold crossing
  rcases hf with hf | ⟨-, t, ht, hct, hf⟩
  · have h1 := mul_le_mul_of_nonneg_right (hs.sum_pairs_le hq (crossingPairs c e k)) hW
    have h2 := hle _ subset_rfl
    linarith
  · set x₀ : ℕ × ℕ := (t-e-1, 0) with hx₀
    have hwx : pairWeight c β x₀ = (197/500)^(t-e-1) := by simp [pairWeight, hx₀, W_zero hc]
    have hpow : (197/500 : ℝ)^(t-e) = 197/500 * pairWeight c β x₀ := by
      rw [hwx, ← pow_succ']
      congr 1
      omega
    have h1 := hs.sum_pairs_le (β := β) hq (insert x₀ ((crossingPairs c e k).erase x₀))
    rw [sum_insert (notMem_erase _ _)] at h1
    have h2 := hle _ (erase_subset x₀ (crossingPairs c e k))
    have h3 : ∑ x ∈ crossingPairs c e k,
        (W c β x.2 : ℝ) * W c β (k - (x.2 + c (e+1+x.1+x.2))) ≤
        ∑ x ∈ (crossingPairs c e k).erase x₀,
          (W c β x.2 : ℝ) * W c β (k - (x.2 + c (e+1+x.1+x.2))) +
        197/500 * (197/500) * pairWeight c β x₀ * W c β (k - c e) := by
      by_cases hx : x₀ ∈ crossingPairs c e k
      · rw [← sum_erase_add _ _ hx]
        have h4 := hs.term_le hq hk hx (s := 1) (by
          simp only [hx₀]
          rw [show e + 1 + (t-e-1) + 0 = t by omega]
          omega)
        rw [pow_one] at h4
        exact add_le_add le_rfl h4
      · rw [erase_eq_of_notMem hx]
        have := pairWeight_nonneg (c := c) (β := β) x₀
        exact le_add_of_nonneg_right (by positivity)
    rw [hpow] at hf
    have h4 := mul_le_mul_of_nonneg_right h1 hW
    rw [add_mul] at h4
    linarith

/-- A forbidden letter costs at most the share of the words that begin with a letter different from
the one before. -/
theorem LowSeq.F_pair_le (hs : LowSeq c) (hq : Fintype.card β = 3) (y a : β) (k : ℕ) :
    (F c [y, a] k : ℝ) ≤ 753/2000 * W c β (k+1) := by
  obtain ⟨-, h1, h2⟩ := hs.growth hq (β := β) k
  by_cases ha : y = a
  · rw [ha, F_pair]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨w1, d0⟩ := hs.first (β := β) hq
      rw [Nat.zero_add, w1, d0]
      norm_num
    · have h3 := h2 hk
      have h4 : (0:ℝ) ≤ W c β (k+1) := by positivity
      linarith
  · have h3 : 2 * (F c [y, a] k : ℝ) + doubled c β k = W c β (k+1) := by
      exact_mod_cast two_mul_F_pair (c := c) hq ha k
    linarith

theorem LowSeq.letterLe (hs : LowSeq c) (hq : Fintype.card β = 3) {h : List β} {P k : ℕ} :
    LetterLe c h P (753/2000) k :=
  ⟨by norm_num, fun y a n hn _ _ => by rw [hn]; exact hs.F_pair_le hq y a n⟩

omit [Inhabited β] in
/-- After `o S o` no word that begins with `p` is good, but after `S o` all continuations of `S o p`
remain. -/
theorem F_return {S p : List β} {o : β} (hpl : p.length + 1 = c (S.length+1))
    (hp : ∀ i, S.length + 1 ≤ i → i < S.length + 1 + p.length →
      (S ++ o :: p)[i]? = (S ++ o :: p)[i-(S.length+1)]?) {k : ℕ} (hk : c (S.length+1) ≤ k) :
    F c (o :: S ++ [o]) k + F c (S ++ o :: p) (k - c (S.length+1) + 1) ≤ F c (S ++ [o]) k := by
  have e1 : [o] ++ (S ++ [o]) ++ p = o :: (S ++ o :: p) := by simp
  have e2 : S ++ [o] ++ p = S ++ o :: p := by simp
  have h1 := F_drop (c := c) (x := [o]) (s := S ++ [o]) (p := p)
    (by rw [e1]; exact not_good_return_self hp rfl hpl) (k := k) (by omega)
  rw [e2, show k - p.length = k - c (S.length+1) + 1 by omega] at h1
  exact h1

theorem LowSeq.gap_return_zero (hs : LowSeq c) (hq : Fintype.card β = 3) {S : List β} {o : β}
    (hS : Good c S) (ho : o ∉ S) (hN : c (S.length+1) = S.length + 2) {k : ℕ} {f : ℝ}
    (hf : Absorbed c β (S.length+1) k f) :
    (F c (o :: S ++ [o]) k : ℝ) + (crossing c β (S.length+1) k + f) ≤ F c (S ++ [o]) k := by
  have hc := hs.matchSeq
  rcases Nat.lt_or_ge k (c (S.length+1)) with hk | hk
  · rw [crossing_eq_zero hc (by omega) hk.le]
    have h1 : (F c (o :: S ++ [o]) k : ℝ) ≤ F c (S ++ [o]) k := by
      exact_mod_cast F_append [o] (S ++ [o]) k
    have h2 := hf.resolve_right fun h => by omega
    linarith
  obtain ⟨p, hpl, hp, hw, -⟩ := exists_return hc hS ho
  have hL : p.length = S.length + 1 := by omega
  have hl : (S ++ o :: p).length = 2 * S.length + 2 := by simp; omega
  have h1 : (F c (o :: S ++ [o]) k : ℝ) + F c (S ++ o :: p) (k - c (S.length+1) + 1) ≤
      F c (S ++ [o]) k := by exact_mod_cast F_return hpl hp hk
  -- the last letter `o` has only one partner
  have h2 := F_lower hc (hs.growthRate hq) (h := S ++ o :: p) (by simp) hw {S.length+1}
    (fun _ => 1) (fun P d h3 h4 h5 h6 => by
      have h7 := h6 0 h4
      rw [hl] at h5 h7
      have h8 := (letter_iff hp ho rfl (i := 2 * S.length + 2 - 1 - 0) (by omega)).mpr
        ⟨2, by omega⟩
      rw [h8] at h7
      have h9 := (letter_iff hp ho rfl (by omega)).mp h7.symm
      have h10 : (S.length+1) ∣ 2 * S.length + 2 - 1 - 0 - P + 1 + P := ⟨2, by omega⟩
      obtain ⟨t, rfl⟩ := (Nat.dvd_add_right h9).mp h10
      have ht : t = 1 := by
        rcases t with _ | _ | t
        · omega
        · rfl
        · have := Nat.mul_le_mul_left (S.length+1) (show 2 ≤ t + 1 + 1 by omega)
          omega
      rw [ht, Nat.mul_one] at h5 ⊢
      exact ⟨mem_singleton_self _, by omega⟩)
    (fun _ => 753/2000) (k - c (S.length+1) + 1) (fun P _ => Or.inr ⟨rfl, hs.letterLe hq⟩)
    (K := 753/2000) (by simp)
  have h3 := (hs.growth hq (β := β) (k - c (S.length+1))).1
  have h4 := hs.crossing_add_le hq (by omega) hk hf
  linarith

end PowerFree
