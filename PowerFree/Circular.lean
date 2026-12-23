module

public import PowerFree.ListGrowth
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Circular words

One list of `q` letters is fixed for each of `n` places on a circle, and `c p ≥ p`. We cut the
circle and compare the words that are good on the circle with those that are good on the line.

If the numbers of good words on intervals grow at least by the factor `b` with each place, at both
ends, then an interval with `m` places fewer has at most the share `b ^ (-m)` of the words
(`pow_mul_line_le`). In a word that is good on the line but not on the circle, a power of some
period `p` goes across the cut. Its first or its last `c p` letters reach the cut and are determined
by the other letters, which form a good word on an interval (`card_across_le`). There are
`p + c p - 1` places for such a power, so at most the share `∑ p, (p + c p - 1) b ^ (-c p)` of the
words is lost (`circle_ge`). The last part has the numbers for `c p ≥ p`, `p + 1` and `2 p`.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (Path continuations mem_continuations)

variable {α : Type} {c : ℕ → ℕ} {L : ℕ → Finset α} {n q : ℕ} {b : ℝ}

/-! ## Words on intervals -/

/-- The good words of length `l` with letters from the lists `L i, L (i+1), …`. -/
noncomputable def line (c : ℕ → ℕ) (L : ℕ → Finset α) (i l : ℕ) : Finset (List α) :=
  (continuations (fun u => L (i + u.length)) [] l).filter fun w => Good c ([] ++ w)

theorem path_iff {f : ℕ → Finset α} {w : List α} :
    Path (fun u => f u.length) [] w ↔ ∀ j a, w[j]? = some a → a ∈ f j := by
  constructor
  · intro h j a hj
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
    have := h (w.take j) w[j] (w.drop (j+1)) (by simp)
    simpa [hlt.le] using this
  · rintro h u a v rfl
    exact h u.length a (by simp)

theorem mem_line {i l : ℕ} {w : List α} : w ∈ line c L i l ↔
    w.length = l ∧ (∀ j a, w[j]? = some a → a ∈ L (i+j)) ∧ Good c w := by
  unfold line
  rw [mem_filter, mem_continuations, path_iff (f := fun j => L (i+j)), and_assoc, List.nil_append]

/-- The same words, read from the right. -/
theorem card_line_reverse (i l k : ℕ) (hk : k ≤ l) :
    (line c L (i+(l-k)) k).card = countFrom c (fun u => L (i+l-1-u.length)) [] k := by
  refine card_bij (fun w _ => w.reverse) (fun w hw => ?_)
    (fun _ _ _ _ h => List.reverse_injective h) fun w hw => ⟨w.reverse, ?_, w.reverse_reverse⟩
  · obtain ⟨h1, h2, h3⟩ := mem_line.mp hw
    refine mem_filter.mpr ⟨mem_continuations.mpr ⟨by simpa using h1,
      (path_iff (f := fun j => L (i+l-1-j))).mpr fun j a hj => ?_⟩, by simpa using h3.reverse⟩
    have hlt : j < w.length := by simpa using (List.getElem?_eq_some_iff.mp hj).1
    rw [List.getElem?_reverse hlt] at hj
    have := h2 _ a hj
    rwa [show i + (l-k) + (w.length - 1 - j) = i + l - 1 - j by omega] at this
  · obtain ⟨h1, h2⟩ := mem_filter.mp hw
    obtain ⟨h3, h4⟩ := mem_continuations.mp h1
    refine mem_line.mpr ⟨by simpa using h3, fun j a hj => ?_, Good.reverse (by simpa using h2)⟩
    have hlt : j < w.length := by simpa using (List.getElem?_eq_some_iff.mp hj).1
    rw [List.getElem?_reverse hlt] at hj
    have := (path_iff (f := fun j => L (i+l-1-j))).mp h4 _ a hj
    rwa [show i + l - 1 - (w.length - 1 - j) = i + (l-k) + j by omega] at this

section Growth
variable (hL : ∀ i < n, (L i).card = q) (hb : 1 ≤ b)
  (hs : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p) → b + ∑ p ∈ s, (1/b)^(c p - 1) ≤ q)
  (hc : ∀ p, 1 ≤ p → 1 ≤ c p)
include hL hb hs hc

theorem line_right {i l : ℕ} (h : i + l < n) :
    b * (line c L i l).card ≤ (line c L i (l+1)).card :=
  countFrom_growth_nil hb hs hc l fun v hv => hL _ (by omega)

theorem line_left {i l : ℕ} (h : i + l < n) :
    b * (line c L (i+1) l).card ≤ (line c L i (l+1)).card := by
  have h1 := card_line_reverse (c := c) (L := L) i (l+1) l (Nat.le_succ l)
  have h2 := card_line_reverse (c := c) (L := L) i (l+1) (l+1) le_rfl
  rw [show l + 1 - l = 1 by omega] at h1
  rw [Nat.sub_self, Nat.add_zero] at h2
  rw [h1, h2]
  exact countFrom_growth_nil hb hs hc l fun v hv => hL _ (by omega)

/-- An interval with `m` places fewer has at most the share `b ^ (-m)` of the words. -/
theorem pow_mul_line_le {i m : ℕ} (hm : m ≤ n) (hi : i ≤ m) :
    b^m * (line c L i (n-m)).card ≤ (line c L 0 n).card := by
  have hb0 : 0 ≤ b := by linarith
  have right : ∀ d ≤ m - i, b^d * (line c L i (n-m)).card ≤ (line c L i (n-m+d)).card := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := line_right hL hb hs hc (i := i) (l := n-m+d) (by omega)
      have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) hb0
      rw [pow_succ', mul_assoc]
      exact h2.trans h1
  have left : ∀ d ≤ i, b^d * (line c L i (n-i)).card ≤ (line c L (i-d) (n-i+d)).card := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := line_left hL hb hs hc (i := i-(d+1)) (l := n-i+d) (by omega)
      have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) hb0
      rw [show i - (d+1) + 1 = i - d by omega] at h1
      rw [pow_succ', mul_assoc]
      exact h2.trans h1
  have h1 := right (m-i) le_rfl
  have h2 := left i le_rfl
  rw [show n - m + (m-i) = n - i by omega] at h1
  rw [Nat.sub_self, show n - i + i = n by omega] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hb0 i)
  rw [← mul_assoc, ← pow_add, show i + (m-i) = m by omega] at h3
  exact h3.trans h2

end Growth

/-! ## Powers across the cut -/

/-- The good words on the line with a power of period `p` on the circle that begins at the
place `t`. -/
noncomputable def across (c : ℕ → ℕ) (L : ℕ → Finset α) (n p t : ℕ) : Finset (List α) :=
  (line c L 0 n).filter fun w => ∀ j < c p, (w ++ w)[t+j]? = (w ++ w)[t+p+j]?

/-- The words in `across` are determined by their letters in an interval with `n - c p` places. -/
theorem across_agree {p t i : ℕ} (hp : 1 ≤ p) (hcp : p ≤ c p) (ht : t < n) (ht' : n < t + (p + c p))
    (hn : p + c p ≤ n)
    (hi : n ≤ t + c p ∧ i = t + c p - n ∨ t + c p < n ∧ i = t + (p + c p) - n)
    {w w' : List α} (hw : w ∈ across c L n p t) (hw' : w' ∈ across c L n p t)
    (h : ∀ k, i ≤ k → k < i + (n - c p) → w[k]? = w'[k]?) : w = w' := by
  obtain ⟨h1, h2⟩ := mem_filter.mp hw
  obtain ⟨h3, h4⟩ := mem_filter.mp hw'
  have hl := (mem_line.mp h1).1
  have hl' := (mem_line.mp h3).1
  have lo {k : ℕ} (hk : k < n) : (w ++ w)[k]? = w[k]? ∧ (w' ++ w')[k]? = w'[k]? :=
    ⟨List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)⟩
  have hi' {k : ℕ} (hk : n ≤ k) : (w ++ w)[k]? = w[k-n]? ∧ (w' ++ w')[k]? = w'[k-n]? :=
    ⟨by rw [List.getElem?_append_right (by omega), hl],
      by rw [List.getElem?_append_right (by omega), hl']⟩
  -- the letters of the power
  have key : ∀ j < p + c p, (w ++ w)[t+j]? = (w' ++ w')[t+j]? := by
    rcases hi with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
    · have down : ∀ d j, j + d = p + c p → 1 ≤ d → (w ++ w)[t+j]? = (w' ++ w')[t+j]? := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ih =>
        intro j hj hd
        rcases Nat.lt_or_ge j (c p) with hjc | hjc
        · rw [h2 j hjc, h4 j hjc, Nat.add_assoc, Nat.add_comm p j]
          exact ih (d-p) (by omega) (j+p) (by omega) (by omega)
        · rw [(hi' (by omega)).1, (hi' (by omega)).2]
          exact h _ (by omega) (by omega)
      exact fun j hj => down (p + c p - j) j (by omega) (by omega)
    · intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
      intro hj
      rcases Nat.lt_or_ge j p with hjp | hjp
      · rw [(lo (by omega)).1, (lo (by omega)).2]
        exact h _ (by omega) (by omega)
      · have h5 := h2 (j-p) (by omega)
        have h6 := h4 (j-p) (by omega)
        rw [show t + p + (j-p) = t + j by omega] at h5 h6
        rw [← h5, ← h6]
        exact ih (j-p) (by omega) (by omega)
  refine List.ext_getElem? fun k => ?_
  rcases Nat.lt_or_ge k n with hk | hk
  · by_cases h5 : i ≤ k ∧ k < i + (n - c p)
    · exact h k h5.1 h5.2
    · rcases Nat.lt_or_ge k t with hkt | hkt
      · have h6 := key (k+n-t) (by omega)
        rwa [show t + (k+n-t) = k + n by omega, (hi' (by omega)).1, (hi' (by omega)).2,
          Nat.add_sub_cancel] at h6
      · have h6 := key (k-t) (by omega)
        rwa [show t + (k-t) = k by omega, (lo hk).1, (lo hk).2] at h6
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem card_across_le {p t : ℕ} (hp : 1 ≤ p) (hcp : p ≤ c p) (ht : t < n) (ht' : n < t + (p + c p))
    (hn : p + c p ≤ n) :
    ∃ i ≤ c p, (across c L n p t).card ≤ (line c L i (n - c p)).card := by
  obtain ⟨i, hi⟩ : ∃ i, n ≤ t + c p ∧ i = t + c p - n ∨ t + c p < n ∧ i = t + (p + c p) - n := by
    rcases Nat.lt_or_ge (t + c p) n with h | h
    exacts [⟨_, .inr ⟨h, rfl⟩⟩, ⟨_, .inl ⟨h, rfl⟩⟩]
  refine ⟨i, by omega, card_le_card_of_injOn (fun w => (w.drop i).take (n - c p)) (fun w hw => ?_)
    fun w hw w' hw' h => across_agree hp hcp ht ht' hn hi hw hw' fun k hk1 hk2 => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := mem_line.mp (mem_filter.mp hw).1
    refine mem_line.mpr ⟨by simp; omega, fun j a hj => ?_, ?_⟩
    · have hlt : j < n - c p := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        simp at this
        omega
      rw [List.getElem?_take_of_lt hlt, List.getElem?_drop] at hj
      simpa using h2 _ a hj
    · rw [← List.take_append_drop i w] at h3
      have h4 := h3.right
      rw [← List.take_append_drop (n - c p) (w.drop i)] at h4
      exact h4.left
  · have h1 := congrArg (·[k-i]?) h
    simp only at h1
    rwa [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, List.getElem?_drop, show i + (k-i) = k by omega] at h1

/-- The words that are good on the circle: all factors of length at most `n` are good. -/
noncomputable def circle (c : ℕ → ℕ) (L : ℕ → Finset α) (n : ℕ) : Finset (List α) :=
  (line c L 0 n).filter fun w => ∀ v, v <:+: w ++ w → v.length ≤ w.length → Good c v

theorem line_subset : line c L 0 n ⊆ circle c L n ∪
    ((Icc 1 n).filter fun p => p + c p ≤ n).biUnion fun p =>
      (Ioo (n - (p + c p)) n).biUnion (across c L n p) := by
  intro w hw
  obtain ⟨hl, -, hg⟩ := mem_line.mp hw
  rw [mem_union]
  by_cases h : ∀ v, v <:+: w ++ w → v.length ≤ w.length → Good c v
  · exact .inl (mem_filter.mpr ⟨hw, h⟩)
  right
  push Not at h
  obtain ⟨v, ⟨x, y, hv⟩, hvl, hvg⟩ := h
  obtain ⟨s, p, hP⟩ := not_good hvg
  have hP0 := hP.1
  have hP2 := hP.2.1
  have hP' : Power c (w ++ w) (x.length + s) p := hP.congr fun i hi => by
    rw [← hv, List.append_assoc, List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega)]
    congr 1; omega
  obtain ⟨t, ht⟩ : ∃ t, t = x.length + s := ⟨_, rfl⟩
  rw [← ht] at hP'
  have h1 : t < n := by
    by_contra h1
    refine hg (t-n) p (hP'.congr fun i hi => ?_)
    rw [List.getElem?_append_right (by omega)]
    congr 1; omega
  have h2 : n < t + (p + c p) := by
    by_contra h2
    exact hg t p (hP'.congr fun i hi => (List.getElem?_append_left (by omega)).symm)
  exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr (by omega), by omega⟩,
    mem_biUnion.mpr ⟨t, mem_Ioo.mpr (by omega), mem_filter.mpr ⟨hw, hP'.2.2⟩⟩⟩

/-- **Circular words.** At least the share `θ` of the words that are good on the line is good on
the circle. -/
theorem circle_ge (hL : ∀ i < n, (L i).card = q) (hb : 1 ≤ b)
    (hs : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p) → b + ∑ p ∈ s, (1/b)^(c p - 1) ≤ q)
    (hc : ∀ p, 1 ≤ p → p ≤ c p) {θ : ℝ}
    (hθ : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p) →
      ∑ p ∈ s, ((p + c p - 1 : ℕ) : ℝ) * (1/b)^(c p) ≤ 1 - θ) :
    θ * (line c L 0 n).card ≤ (circle c L n).card := by
  have hb0 : 0 < b := by linarith
  let s := (Icc 1 n).filter fun p => p + c p ≤ n
  have h1 : ∀ p ∈ s, (((Ioo (n - (p + c p)) n).biUnion (across c L n p)).card : ℝ) ≤
      ((p + c p - 1 : ℕ) : ℝ) * (1/b)^(c p) * (line c L 0 n).card := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    have hp1 := (mem_Icc.mp hp1).1
    have h2 : ∀ t ∈ Ioo (n - (p + c p)) n,
        ((across c L n p t).card : ℝ) ≤ (1/b)^(c p) * (line c L 0 n).card := by
      intro t ht
      have ht := mem_Ioo.mp ht
      obtain ⟨i, hi, h3⟩ := card_across_le (L := L) hp1 (hc p hp1) ht.2 (by omega) hp2
      have h4 := pow_mul_line_le hL hb hs (fun p hp => hp.trans (hc p hp)) (m := c p) (by omega) hi
      have h5 : ((across c L n p t).card : ℝ) ≤ (line c L i (n - c p)).card := by exact_mod_cast h3
      refine h5.trans ?_
      rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀' (by positivity)]
      exact h4
    calc (((Ioo (n - (p + c p)) n).biUnion (across c L n p)).card : ℝ)
        ≤ ∑ t ∈ Ioo (n - (p + c p)) n, ((across c L n p t).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ _ := (sum_le_card_nsmul _ _ _ h2).trans (le_of_eq (by
          rw [Nat.card_Ioo, nsmul_eq_mul, show n - (n - (p + c p)) - 1 = p + c p - 1 by omega,
            mul_assoc]))
  have h2 : ((line c L 0 n).card : ℝ) ≤ (circle c L n).card +
      ∑ p ∈ s, (((Ioo (n - (p + c p)) n).biUnion (across c L n p)).card : ℝ) := by
    exact_mod_cast (card_le_card line_subset).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have h3 := sum_le_sum h1
  rw [← sum_mul] at h3
  have h4 := mul_le_mul_of_nonneg_right
    (hθ s fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).1)
    (Nat.cast_nonneg (α := ℝ) (line c L 0 n).card)
  linarith

/-! ## The numbers -/

theorem linear_geom_le {y u v : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) (hu : 0 ≤ u) (huv : 0 ≤ u + v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) :
    ∑ p ∈ s, (u*p + v) * y^p ≤ u * (y/(1-y)^2) + v * (1/(1-y)) - v := by
  have h2 : HasSum (fun p : ℕ => (u*p + v) * y^p) (u * (y/(1-y)^2) + v * (1-y)⁻¹) := by
    have h3 := ((hasSum_coe_mul_geometric_of_norm_lt_one (r := y)
      (by rwa [Real.norm_of_nonneg h0])).mul_left u).add
        ((hasSum_geometric_of_lt_one h0 h1).mul_left v)
    refine h3.congr_fun fun p => ?_
    ring
  have h4 := sum_le_hasSum (insert 0 s) (fun p hp => ?_) h2
  · rw [sum_insert fun h => absurd (hs 0 h) (by omega)] at h4
    simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, mul_one] at h4
    rw [one_div]
    linarith
  · have h5 : (1:ℝ) ≤ p := by
      have : p ≠ 0 := fun h => hp (h ▸ mem_insert_self 0 s)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    exact mul_nonneg (by nlinarith) (pow_nonneg h0 p)

/-- The terms decrease when `c p` grows. -/
theorem term_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) {p m k : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hk : m ≤ k) : ((p + k - 1 : ℕ) : ℝ) * x^k ≤ ((p + m - 1 : ℕ) : ℝ) * x^m := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    have h2 : ((p + (k+1) - 1 : ℕ) : ℝ) ≤ 2 * (p + k - 1 : ℕ) := by
      exact_mod_cast (by omega : p + (k+1) - 1 ≤ 2 * (p + k - 1))
    have h3 : (0:ℝ) ≤ (p + k - 1 : ℕ) := Nat.cast_nonneg _
    rw [pow_succ', ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0 k)
    nlinarith

section Numbers
variable {d : ℕ → ℕ} (hd : ∀ p, 1 ≤ p → 1 ≤ d p ∧ d p ≤ c p)
include hd

theorem sum_growth_le (hb : 1 ≤ b) (s : Finset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) :
    ∑ p ∈ s, (1/b)^(c p - 1) ≤ ∑ p ∈ s, (1/b)^(d p - 1) :=
  sum_le_sum fun p hp => pow_le_pow_of_le_one (by positivity)
    ((div_le_one (by linarith)).mpr hb) (Nat.sub_le_sub_right (hd p (hs p hp)).2 1)

theorem sum_across_le (hb : 2 ≤ b) (s : Finset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) :
    ∑ p ∈ s, ((p + c p - 1 : ℕ) : ℝ) * (1/b)^(c p) ≤
      ∑ p ∈ s, ((p + d p - 1 : ℕ) : ℝ) * (1/b)^(d p) :=
  sum_le_sum fun p hp => term_le (by positivity) (one_div_le_one_div_of_le (by norm_num) hb)
    (hs p hp) (hd p (hs p hp)).1 (hd p (hs p hp)).2

end Numbers

/-- Squares and higher exponents, `q ≥ 5`. -/
theorem circle_square (hL : ∀ i < n, (L i).card = q) (hq : 5 ≤ q) (hc : ∀ p, 1 ≤ p → p ≤ c p) :
    0.32 * (line c L 0 n).card ≤ ((circle c L n).card : ℝ) := by
  have hq' : (5:ℝ) ≤ q := by exact_mod_cast hq
  have hd : ∀ p, 1 ≤ p → 1 ≤ p ∧ p ≤ c p := fun p hp => ⟨hp, hc p hp⟩
  refine circle_ge (b := 3.61) hL (by norm_num) (fun s hs => ?_) hc fun s hs => ?_
  · have h1 := sum_growth_le hd (b := 3.61) (by norm_num) s hs
    have h2 := linear_geom_le (y := 1/3.61) (u := 0) (v := 3.61) (by norm_num) (by norm_num)
      le_rfl (by norm_num) s hs
    have h3 : ∑ p ∈ s, (1/3.61 : ℝ)^(p-1) = ∑ p ∈ s, (0*(p:ℝ) + 3.61) * (1/3.61)^p :=
      sum_congr rfl fun p hp => by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hs p hp)
        rw [Nat.add_sub_cancel, pow_succ]
        ring
    norm_num at h1 h2 h3 ⊢
    linarith
  · refine (sum_across_le hd (by norm_num) s hs).trans ?_
    have h2 := linear_geom_le (y := 1/3.61) (u := 2) (v := -1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) s hs
    have h3 : ∑ p ∈ s, ((p + p - 1 : ℕ) : ℝ) * (1/3.61)^p =
        ∑ p ∈ s, (2*(p:ℝ) + -1) * (1/3.61)^p := sum_congr rfl fun p hp => by
      have := hs p hp
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [h3]
    refine h2.trans ?_
    norm_num

/-- Exponents above 2, `q ≥ 4`. -/
theorem circle_overlap (hL : ∀ i < n, (L i).card = q) (hq : 4 ≤ q)
    (hc : ∀ p, 1 ≤ p → p + 1 ≤ c p) :
    0.7 * (line c L 0 n).card ≤ ((circle c L n).card : ℝ) := by
  have hq' : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hd : ∀ p, 1 ≤ p → 1 ≤ p + 1 ∧ p + 1 ≤ c p := fun p hp => ⟨by omega, hc p hp⟩
  refine circle_ge (b := 3.61) hL (by norm_num) (fun s hs => ?_)
    (fun p hp => (Nat.le_succ p).trans (hc p hp)) fun s hs => ?_
  · have h1 := sum_growth_le (d := (· + 1)) hd (b := 3.61) (by norm_num) s hs
    have h2 := linear_geom_le (y := 1/3.61) (u := 0) (v := 1) (by norm_num) (by norm_num)
      le_rfl (by norm_num) s hs
    simp only [Nat.add_sub_cancel] at h1
    simp only [zero_mul, zero_add, one_mul] at h2
    norm_num at h1 h2 ⊢
    linarith
  · refine (sum_across_le (d := (· + 1)) hd (by norm_num) s hs).trans ?_
    have h2 := linear_geom_le (y := 1/3.61) (u := 2/3.61) (v := 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) s hs
    have h3 : ∑ p ∈ s, ((p + (p + 1) - 1 : ℕ) : ℝ) * (1/3.61)^(p+1) =
        ∑ p ∈ s, (2/3.61*(p:ℝ) + 0) * (1/3.61)^p := sum_congr rfl fun p _ => by
      rw [show p + (p + 1) - 1 = 2*p by omega, pow_succ]
      push_cast
      ring
    rw [h3]
    refine h2.trans ?_
    norm_num

/-- Exponents from 3 on, `q ≥ 3`. -/
theorem circle_cube (hL : ∀ i < n, (L i).card = q) (hq : 3 ≤ q) (hc : ∀ p, 1 ≤ p → 2*p ≤ c p) :
    0.52 * (line c L 0 n).card ≤ ((circle c L n).card : ℝ) := by
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hd : ∀ p, 1 ≤ p → 1 ≤ 2*p ∧ 2*p ≤ c p := fun p hp => ⟨by omega, hc p hp⟩
  refine circle_ge (b := 2.53) hL (by norm_num) (fun s hs => ?_)
    (fun p hp => (by omega : p ≤ 2*p).trans (hc p hp)) fun s hs => ?_
  · have h1 := sum_growth_le hd (b := 2.53) (by norm_num) s hs
    have h2 := linear_geom_le (y := (1/2.53)^2) (u := 0) (v := 2.53) (by norm_num) (by norm_num)
      le_rfl (by norm_num) s hs
    have h3 : ∑ p ∈ s, (1/2.53 : ℝ)^(2*p-1) = ∑ p ∈ s, (0*(p:ℝ) + 2.53) * ((1/2.53)^2)^p :=
      sum_congr rfl fun p hp => by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hs p hp)
        rw [← pow_mul, show 2*(m+1) - 1 = 2*m + 1 by omega, show 2*(m+1) = 2*m + 1 + 1 by omega,
          pow_succ _ (2*m+1)]
        ring
    norm_num at h1 h2 h3 ⊢
    linarith
  · refine (sum_across_le hd (by norm_num) s hs).trans ?_
    have h2 := linear_geom_le (y := (1/2.53)^2) (u := 3) (v := -1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) s hs
    have h3 : ∑ p ∈ s, ((p + 2*p - 1 : ℕ) : ℝ) * (1/2.53)^(2*p) =
        ∑ p ∈ s, (3*(p:ℝ) + -1) * ((1/2.53)^2)^p := sum_congr rfl fun p hp => by
      have := hs p hp
      rw [Nat.cast_sub (by omega), pow_mul]
      push_cast
      ring
    rw [h3]
    refine h2.trans ?_
    norm_num

end PowerFree
