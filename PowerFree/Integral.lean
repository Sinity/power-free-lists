module

public import PowerFree.SecondPayer

@[expose] public section

/-!
# Powers with an integral exponent

For `c p = m p` the good words are the words without a factor `u ⋯ u` of `m + 1` equal nonempty
blocks: cube-free words for `m = 2`.
-/

namespace PowerFree

variable {α : Type}

/-- A word of period `p` is a power of its first `p` letters. -/
theorem take_eq_flatten {v : List α} {p n : ℕ} (h : ∀ i < n * p, v[i]? = v[p+i]?) :
    v.take ((n+1) * p) = (List.replicate (n+1) (v.take p)).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (v.drop p).take ((n+1) * p) = v.take ((n+1) * p) := by
      apply List.ext_getElem?
      intro i
      rcases Nat.lt_or_ge i ((n+1) * p) with hi | hi
      · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, List.getElem?_drop, h i hi]
      · rw [List.getElem?_eq_none ((List.length_take_le _ _).trans hi),
          List.getElem?_eq_none ((List.length_take_le _ _).trans hi)]
    have h2 := ih fun i hi => h i (hi.trans_le (Nat.mul_le_mul_right p (Nat.le_succ n)))
    rw [List.replicate_succ, List.flatten_cons, ← h2, ← h1, ← List.take_add, Nat.add_mul (n+1),
      Nat.one_mul, Nat.add_comm p]

theorem good_mul_iff {m : ℕ} {w : List α} : Good (fun p => m * p) w ↔
    ∀ x u y, u ≠ [] → w ≠ x ++ (List.replicate (m+1) u).flatten ++ y := by
  constructor
  · rintro h x u y hu rfl
    have hl : (List.replicate m u).flatten.length = m * u.length := by simp
    refine Good.infix h 0 u.length ⟨List.length_pos_iff.mpr hu, ?_, fun i hi => ?_⟩
    · change 0 + u.length + m * u.length ≤ _
      rw [List.replicate_succ, List.flatten_cons, List.length_append, hl]
      omega
    · rw [Nat.zero_add, Nat.zero_add]
      conv_lhs => rw [List.replicate_succ', List.flatten_append, List.getElem?_append_left
        (by rw [hl]; exact hi)]
      rw [List.replicate_succ, List.flatten_cons, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
  · intro h s p hP
    have hl := hP.2.1
    have hp := hP.1
    simp only at hl
    refine h (w.take s) ((w.drop s).take p) ((w.drop s).drop ((m+1) * p)) ?_ ?_
    · rw [← List.length_pos_iff, List.length_take, List.length_drop]
      omega
    · rw [← take_eq_flatten fun i hi => ?_, List.append_assoc, List.take_append_drop,
        List.take_append_drop]
      rw [List.getElem?_drop, List.getElem?_drop, ← Nat.add_assoc]
      exact hP.2.2 i hi

end PowerFree
