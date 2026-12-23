module

public import PowerFree.TwoNear

@[expose] public section

/-!
# Two letters: slopes from 2 + 2/3 to 2 + 3/4
-/

namespace PowerFree.TwoClass5

theorem base : baseOk (least 2 3) = true := by decide +kernel

theorem growth : growthOk (least 2 3) 6 = true := by decide +kernel

theorem words : ∀ L ≤ 3, 1 ≤ L → gainsOk (least 2 3) 4 L = true := by decide +kernel

theorem ret1 : returnOk (least 2 3) 4 6 1 = true := by decide +kernel

theorem ret2 : returnOk (least 2 3) 4 6 2 = true := by decide +kernel

theorem ret3 : returnOk (least 2 3) 4 6 3 = true := by decide +kernel

theorem small1 : returnSmallOk (least 2 3) 1 = true := by decide +kernel

theorem small2 : returnSmallOk (least 2 3) 2 = true := by decide +kernel

theorem small3 : least 2 3 4 = 12 ∨ returnSmallOk (least 2 3) 3 = true := by decide +kernel

theorem old1 : oldOk (least 2 3) 4 6 1 = true := by decide +kernel

theorem old2 : oldOk (least 2 3) 4 6 2 = true := by decide +kernel

theorem treeBound {α : Type} {c : ℕ → ℕ}
    (hc : Near c ((2 : ℕ) / (3 : ℕ)) ((3 : ℕ) / (4 : ℕ))) : TreeBound c (Fin 2) α :=
  Accepted.treeBound (K := 4) (Q := 6)
    ⟨base, growth, words, ret1, ret2, ret3, small1, small2, small3, old1, old2⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) hc

end PowerFree.TwoClass5
