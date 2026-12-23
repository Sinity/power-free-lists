module

public import PowerFree.TwoClass1
public import PowerFree.TwoClass2
public import PowerFree.TwoClass3
public import PowerFree.TwoClass4
public import PowerFree.TwoClass5
public import PowerFree.TwoClass6
public import PowerFree.TwoClass7
public import PowerFree.TwoRun

@[expose] public section

/-!
# Two letters and all exponents above 3

The seven classes cover all slopes from 2 to 3. From slope 3 on, that is for exponents from 4 on,
the theorem is `ExponentSeq.treeBound_two`.
-/

namespace PowerFree

variable {α : Type}

/-- Match sequences `⌊x p⌋ + 1` with `x ≥ 2`. -/
theorem twoSeq_floor {x : ℝ} (hx : 2 ≤ x) : TwoSeq (fun p => ⌊x*p⌋₊ + 1) α := by
  rcases le_or_gt 3 x with h3 | h3
  · exact (exponentSeq_floor (by linarith)).twoSeq h3
  rcases lt_or_ge x (9/4) with h | h1
  · exact (TwoClass1.toClass (near_floor hx (by norm_num; linarith) (by norm_num; linarith))).twoSeq
  rcases lt_or_ge x (7/3) with h | h1
  · exact (TwoClass2.toClass (near_floor hx (by norm_num; linarith) (by norm_num; linarith))).twoSeq
  rcases lt_or_ge x (5/2) with h | h1
  · exact (TwoClass3.toClass (near_floor hx (by norm_num; linarith) (by norm_num; linarith))).twoSeq
  rcases lt_or_ge x (8/3) with h | h1
  · exact (TwoClass4.toClass (near_floor hx (by norm_num; linarith) (by norm_num; linarith))).twoSeq
  rcases lt_or_ge x (11/4) with h | h1
  · exact (TwoClass5.toClass (near_floor hx (by norm_num; linarith) (by norm_num; linarith))).twoSeq
  rcases lt_or_ge x (14/5) with h | h1
  · exact (TwoClass6.toClass (near_floor hx (by norm_num; linarith) (by norm_num; linarith))).twoSeq
  · exact (TwoClass7.toClass (near_floor hx (by norm_num; linarith) (by norm_num; linarith))).twoSeq

/-- Match sequences `⌈x p⌉` with `x > 2`. -/
theorem twoSeq_ceil {x : ℝ} (hx : 2 < x) : TwoSeq (fun p => ⌈x*p⌉₊) α := by
  rcases le_or_gt 3 x with h3 | h3
  · exact (exponentSeq_ceil (by linarith)).twoSeq h3
  rcases le_or_gt x (9/4) with h | h1
  · exact (TwoClass1.toClass
      (near_ceil hx.le (by norm_num; linarith) (by norm_num; linarith))).twoSeq
  rcases le_or_gt x (7/3) with h | h1
  · exact (TwoClass2.toClass
      (near_ceil hx.le (by norm_num; linarith) (by norm_num; linarith))).twoSeq
  rcases le_or_gt x (5/2) with h | h1
  · exact (TwoClass3.toClass
      (near_ceil hx.le (by norm_num; linarith) (by norm_num; linarith))).twoSeq
  rcases le_or_gt x (8/3) with h | h1
  · exact (TwoClass4.toClass
      (near_ceil hx.le (by norm_num; linarith) (by norm_num; linarith))).twoSeq
  rcases le_or_gt x (11/4) with h | h1
  · exact (TwoClass5.toClass
      (near_ceil hx.le (by norm_num; linarith) (by norm_num; linarith))).twoSeq
  rcases le_or_gt x (14/5) with h | h1
  · exact (TwoClass6.toClass
      (near_ceil hx.le (by norm_num; linarith) (by norm_num; linarith))).twoSeq
  · exact (TwoClass7.toClass
      (near_ceil hx.le (by norm_num; linarith) (by norm_num; linarith))).twoSeq

end PowerFree
