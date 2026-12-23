module

public import PowerFree.Basic

@[expose] public section

/-!
# A good word over two letters with a long run

Let `c p > 2 p`, so that all forbidden powers contain overlaps, that is `2 p + 1` letters with
period `p`. The Thue-Morse sequence `tm` has none (`tm_no_overlap`). It contains
`z y y z` at every multiple of 4. If this `y y` is replaced by a run of `c 1 ≥ 3` letters `y`, the
word is still good (`stretch_good`). A power that contains a `z` next to the run and has a period of
at most `c 1` would move this `z` into the run. In all other cases an overlap lies on one side of
the run.

* `exists_good_run`: good words of every length with a run of `c 1` letters at every place.
-/

namespace PowerFree

variable {α : Type} {c : ℕ → ℕ}

/-! ## The Thue-Morse sequence -/

/-- The parity of the number of binary digits 1. -/
def tm (n : ℕ) : Bool :=
  if n = 0 then false else xor (tm (n / 2)) (decide (n % 2 = 1))
termination_by n
decreasing_by omega

theorem tm_even (n : ℕ) : tm (2*n) = tm n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · rw [tm, ite_eq_right (by omega), show 2*n/2 = n by omega, show 2*n%2 = 0 by omega]
    simp

theorem tm_odd (n : ℕ) : tm (2*n+1) = !tm n := by
  rw [tm, ite_eq_right (by omega), show (2*n+1)/2 = n by omega, show (2*n+1)%2 = 1 by omega]
  simp

theorem tm_no_overlap (p : ℕ) (hp : 0 < p) (s : ℕ) : ¬ ∀ j ≤ p, tm (s+j) = tm (s+j+p) := by
  induction p using Nat.strong_induction_on generalizing s with
  | _ p ih =>
  intro h
  rcases Nat.even_or_odd' p with ⟨r, rfl | rfl⟩
  · refine ih r (by omega) (by omega) (s/2) fun j hj => ?_
    have h1 := h (2*j) (by omega)
    rcases Nat.even_or_odd' s with ⟨t, rfl | rfl⟩
    · rwa [← Nat.mul_add, ← Nat.mul_add, tm_even, tm_even, show t + j = 2*t/2 + j by omega] at h1
    · rw [show 2*t + 1 + 2*j = 2*(t+j) + 1 by omega,
        show 2*(t+j) + 1 + 2*r = 2*(t+j+r) + 1 by omega, tm_odd, tm_odd, Bool.not_inj_iff] at h1
      rwa [show (2*t+1)/2 = t by omega]
  · -- Neighbours differ, first at the even places, and by the period at all places.
    have even (i : ℕ) : tm (2*i+1) = !tm (2*i) := by rw [tm_odd, tm_even]
    have next (j : ℕ) (hj : j + 1 ≤ 2*r+1) : tm (s+j+1) = !tm (s+j) := by
      rcases Nat.even_or_odd' (s+j) with ⟨i, hi | hi⟩
      · rw [hi, even]
      · have h1 := h j (by omega)
        have h2 := h (j+1) hj
        rw [show s + (j+1) + (2*r+1) = 2*(i+r+1) + 1 by omega, even] at h2
        rw [show s + j + (2*r+1) = 2*(i+r+1) by omega] at h1
        rw [show s + j + 1 = s + (j+1) by omega, h2, h1]
    have all (j : ℕ) (hj : j ≤ 2*r+1) : tm (s+j) = xor (tm s) (decide (j % 2 = 1)) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [← Nat.add_assoc, next j hj, ih (by omega)]
        rcases Nat.mod_two_eq_zero_or_one j with h1 | h1
        · simp [h1, show (j+1) % 2 = 1 by omega]
        · simp [h1, show (j+1) % 2 = 0 by omega]
    have h1 := h 0 (by omega)
    rw [Nat.add_zero, all (2*r+1) le_rfl, show (2*r+1) % 2 = 1 by omega] at h1
    simp at h1

/-! ## A longer run -/

/-- The Thue-Morse sequence with the places `4 b + 1`, `4 b + 2` replaced by a run of length `d`
that begins at the place `b`. -/
def stretch (b d i : ℕ) : Bool :=
  if i < b then tm (3*b+1+i) else if i < b + d then !tm b else tm (4*b+3+i-(b+d))

section
variable {b d : ℕ} (hd : 3 ≤ d)
include hd

theorem stretch_left {i : ℕ} (hi : i < b + 2) : stretch b d i = tm (3*b+1+i) := by
  unfold stretch
  rcases (by omega : i < b ∨ i = b ∨ i = b + 1) with h | rfl | rfl
  · rw [ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show 3*i+1+i = 2*(2*i)+1 by omega, tm_odd, tm_even]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show 3*b+1+(b+1) = 2*(2*b+1) by omega, tm_even, tm_odd]

theorem stretch_right {i : ℕ} (hi : b + d ≤ i + 2) :
    stretch b d i = tm (4*b+3+i-(b+d)) := by
  unfold stretch
  rcases (by omega : b + d ≤ i ∨ i + 1 = b + d ∨ i + 2 = b + d) with h | h | h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show 4*b+3+i-(b+d) = 2*(2*b+1) by omega, tm_even, tm_odd]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show 4*b+3+i-(b+d) = 2*(2*b)+1 by omega, tm_odd, tm_even]

omit hd in
theorem stretch_run {i : ℕ} (h1 : b ≤ i) (h2 : i < b + d) : stretch b d i = !tm b := by
  rw [stretch, ite_eq_right (by omega), ite_eq_left h2]

theorem stretch_before (hb : 0 < b) : stretch b d (b-1) = tm b := by
  rw [stretch_left hd (by omega), show 3*b+1+(b-1) = 2*(2*b) by omega, tm_even, tm_even]

theorem stretch_after : stretch b d (b+d) = tm b := by
  rw [stretch_right hd (by omega), show 4*b+3+(b+d)-(b+d) = 2*(2*b+1)+1 by omega, tm_odd, tm_odd,
    Bool.not_not]

/-- No overlap ends before the third place of the run or begins after the third place from its
end. -/
theorem stretch_no_overlap {a p : ℕ} (hp : 0 < p) (ha : a + 2*p + 1 ≤ b + 2 ∨ b + d ≤ a + 2) :
    ¬ ∀ j ≤ p, stretch b d (a+j) = stretch b d (a+j+p) := by
  intro h
  rcases ha with ha | ha
  · refine tm_no_overlap p hp (3*b+1+a) fun j hj => ?_
    have h1 := h j hj
    rw [stretch_left hd (by omega), stretch_left hd (by omega)] at h1
    rwa [Nat.add_assoc _ a j, Nat.add_assoc _ (a+j) p]
  · refine tm_no_overlap p hp (4*b+3+a-(b+d)) fun j hj => ?_
    have h1 := h j hj
    rw [stretch_right hd (by omega), stretch_right hd (by omega)] at h1
    rwa [show 4*b+3+a-(b+d)+j = 4*b+3+(a+j)-(b+d) by omega,
      show 4*b+3+(a+j)-(b+d)+p = 4*b+3+(a+j+p)-(b+d) by omega]

end

/-- The stretched sequence has no forbidden powers. -/
theorem stretch_good (hc : ∀ p, 1 ≤ p → 2*p < c p) (h1 : ∀ p, 1 ≤ p → c 1 ≤ c p) (b : ℕ)
    {s p : ℕ} (hp : 0 < p) :
    ¬ ∀ i < c p, stretch b (c 1) (s+i) = stretch b (c 1) (s+p+i) := by
  intro h
  have hd : 3 ≤ c 1 := hc 1 le_rfl
  have h3 := hc p hp
  have h4 := h1 p hp
  have same {x : ℕ} (hx : s ≤ x) (hx' : x < s + c p) :
      stretch b (c 1) x = stretch b (c 1) (x+p) := by
    have := h (x-s) (by omega)
    rwa [show s + (x-s) = x by omega, show s + p + (x-s) = x + p by omega] at this
  have overlap {a : ℕ} (ha : s ≤ a) (ha' : a + p < s + c p)
      (hab : a + 2*p + 1 ≤ b + 2 ∨ b + c 1 ≤ a + 2) : False :=
    stretch_no_overlap hd hp hab fun j hj => same (by omega) (by omega)
  have triple {a : ℕ} (hab : a + 3 ≤ b + 2 ∨ b + c 1 ≤ a + 2)
      (ha : ∀ j < 3, stretch b (c 1) (a+j) = !tm b) : False :=
    stretch_no_overlap hd one_pos (by omega) fun j hj => by
      rw [ha j (by omega), Nat.add_assoc, ha (j+1) (by omega)]
  have before (hs : s < b) (hp' : p ≤ c 1) (hx : b - 1 < s + c p) : False := by
    have h5 := same (x := b-1) (by omega) hx
    rw [stretch_before hd (by omega), stretch_run (by omega) (by omega)] at h5
    simp at h5
  rcases Nat.lt_or_ge s b with hs | hs
  · rcases Nat.lt_or_ge (b + c 1) (s + p + c p) with he | he
    · -- The power goes beyond the run on both sides.
      rcases Nat.lt_or_ge (c 1) p with hp' | hp'
      · rcases Nat.lt_or_ge (s + c p) (b + 3) with h5 | h5
        · refine triple (a := b-p) (by omega) fun j hj => ?_
          rw [same (by omega) (by omega), stretch_run (by omega) (by omega)]
        · refine triple (a := b+p) (by omega) fun j hj => ?_
          rw [show b + p + j = b + j + p by omega, ← same (by omega) (by omega),
            stretch_run (by omega) (by omega)]
      · exact before hs hp' (by omega)
    · rcases Nat.lt_or_ge (b-1) (s + c p) with h5 | h5
      · exact before hs (by omega) h5
      · exact overlap le_rfl (by omega) (by omega)
  · rcases Nat.lt_or_ge (b + c 1) (s + p) with h5 | h5
    · exact overlap (a := s+p) (by omega) (by omega) (by omega)
    · have h6 := same (x := b + c 1 - p) (by omega) (by omega)
      rw [show b + c 1 - p + p = b + c 1 by omega, stretch_after hd,
        stretch_run (by omega) (by omega)] at h6
      simp at h6

/-- **A good word with a run.** For two letters `y` and `z` there is a good word with `b` letters
before a run of `c 1` letters `y`, then `z` and `k` more letters. -/
theorem exists_good_run (hc : ∀ p, 1 ≤ p → 2*p < c p) (h1 : ∀ p, 1 ≤ p → c 1 ≤ c p) {y z : α}
    (hyz : y ≠ z) (b k : ℕ) : ∃ t v : List α, t.length = b ∧ v.length = k ∧
      (∀ a ∈ t, a = y ∨ a = z) ∧ (∀ a ∈ v, a = y ∨ a = z) ∧
        Good c (t ++ List.replicate (c 1) y ++ [z] ++ v) := by
  let f (i : ℕ) : α := if stretch b (c 1) i = tm b then z else y
  have hf (i : ℕ) : f i = y ∨ f i = z := by
    simp only [f]
    split_ifs <;> simp
  have inj {i j : ℕ} (h : f i = f j) : stretch b (c 1) i = stretch b (c 1) j := by
    simp only [f] at h
    split_ifs at h with h2 h3 h3
    · rw [h2, h3]
    · exact absurd h.symm hyz
    · exact absurd h hyz
    · rw [Bool.eq_not.mpr h2, Bool.eq_not.mpr h3]
  refine ⟨(List.range b).map f, (List.range k).map fun i => f (b + c 1 + 1 + i), by simp, by simp,
    fun a ha => ?_, fun a ha => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    exact hf i
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    exact hf _
  have run : List.replicate (c 1) y = (List.range (c 1)).map fun i => f (b + i) := by
    refine (List.eq_replicate_iff.mpr ⟨by simp, fun a ha => ?_⟩).symm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    simp [f, stretch_run (b := b) (d := c 1) (by omega : b ≤ b + i)
      (by have := List.mem_range.mp hi; omega)]
  have after : [z] = [f (b + c 1)] := by simp [f, stretch_after (hc 1 le_rfl)]
  have e : (List.range b).map f ++ List.replicate (c 1) y ++ [z] ++
      (List.range k).map (fun i => f (b + c 1 + 1 + i)) =
        (List.range (b + c 1 + 1 + k)).map f := by
    rw [run, after, List.range_add, List.range_succ, List.range_add]
    simp [Function.comp_def]
  rw [e]
  rintro s p ⟨hp, hl, h⟩
  rw [List.length_map, List.length_range] at hl
  refine stretch_good hc h1 b (s := s) hp fun i hi => inj ?_
  have h2 := h i hi
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_range (by omega),
    List.getElem?_range (by omega)] at h2
  simpa using h2

end PowerFree
