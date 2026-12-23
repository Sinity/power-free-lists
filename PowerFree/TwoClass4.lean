module

public import PowerFree.TwoNear

@[expose] public section

/-!
# Two letters: slopes from 2 + 1/2 to 2 + 2/3
-/

namespace PowerFree.TwoClass4

theorem base : baseOk (least 1 2) = true := by decide +kernel

theorem growth : growthOk (least 1 2) 6 = true := by decide +kernel

theorem words : ∀ L ≤ 3, 1 ≤ L → gainsOk (least 1 2) 4 L = true := by decide +kernel

theorem ret1 : returnOk (least 1 2) 4 6 1 = true := by decide +kernel

theorem ret2 : returnOk (least 1 2) 4 6 2 = true := by decide +kernel

theorem ret3 : returnOk (least 1 2) 4 6 3 = true := by decide +kernel

theorem small1 : returnSmallOk (least 1 2) 1 = true := by decide +kernel

theorem small2 : returnSmallOk (least 1 2) 2 = true := by decide +kernel

theorem small3 : least 1 2 4 = 12 ∨ returnSmallOk (least 1 2) 3 = true := by decide +kernel

theorem old1 : oldOk (least 1 2) 4 6 1 = true := by decide +kernel

theorem old2 : oldOk (least 1 2) 4 6 2 = true := by decide +kernel

theorem toClass {c : ℕ → ℕ}
    (hc : Near c ((1 : ℕ) / (2 : ℕ)) ((2 : ℕ) / (3 : ℕ))) : Class c (least 1 2) 4 6 :=
  Accepted.toClass
    ⟨base, growth, words, ret1, ret2, ret3, small1, small2, small3, old1, old2⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) hc

end PowerFree.TwoClass4
