module

public import PowerFree.TwoNear

@[expose] public section

/-!
# Two letters: slopes from 2 + 3/4 to 2 + 4/5
-/

namespace PowerFree.TwoClass6

theorem base : baseOk (least 3 4) = true := by decide +kernel

theorem growth : growthOk (least 3 4) 6 = true := by decide +kernel

theorem words : ∀ L ≤ 3, 1 ≤ L → gainsOk (least 3 4) 6 L = true := by decide +kernel

theorem ret1 : returnOk (least 3 4) 6 6 1 = true := by decide +kernel

theorem ret2 : returnOk (least 3 4) 6 6 2 = true := by decide +kernel

theorem ret3 : returnOk (least 3 4) 6 6 3 = true := by decide +kernel

theorem small1 : returnSmallOk (least 3 4) 1 = true := by decide +kernel

theorem small2 : returnSmallOk (least 3 4) 2 = true := by decide +kernel

theorem small3 : least 3 4 4 = 12 ∨ returnSmallOk (least 3 4) 3 = true := by decide +kernel

theorem old1 : oldOk (least 3 4) 6 6 1 = true := by decide +kernel

theorem old2 : oldOk (least 3 4) 6 6 2 = true := by decide +kernel

theorem treeBound {α : Type} {c : ℕ → ℕ}
    (hc : Near c ((3 : ℕ) / (4 : ℕ)) ((4 : ℕ) / (5 : ℕ))) : TreeBound c (Fin 2) α :=
  Accepted.treeBound (K := 6) (Q := 6)
    ⟨base, growth, words, ret1, ret2, ret3, small1, small2, small3, old1, old2⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) hc

end PowerFree.TwoClass6
