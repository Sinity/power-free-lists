module

public import PowerFree.TwoRate

@[expose] public section

/-!
# Two letters: the comparisons

The seven classes of match sequences, with the least sequence `c₀` of each class and the values that
all sequences of the class share, and the comparisons of fees with gaps. The kernel evaluates them.
-/

namespace PowerFree

open Finset

/-- `c₀ p` is the least integer above `(2 + a / b) p`. -/
def least (a b p : ℕ) : ℕ := 2 * p + a * p / b + 1

/-- `4 ^ n / 7 ^ n` times `a / b` in units of `10⁻⁹`, rounded up. -/
def part (a b n : ℕ) : ℕ := a * 4^n * 10^9 / (b * 7^n) + 1

/-- Lower bounds for the numbers of words of length up to 12 after a letter. -/
def fewWords : List ℕ := [1, 2, 4, 7, 13, 24, 43, 78, 141, 253, 455, 819, 1468]

/-- Bounds for lengths `k ≥ 4`. -/
def tableShort : Table where
  same n := part 1 2 (n-1)
  diff n := part 139 250 (n-1)
  one n := if n < 4 then part 139 250 n else if n < 12 then 10^9 / fewWords.getD n 1 + 1
    else unit 1 (n+1)

/-- Bounds for lengths `k ≥ 9`. -/
def tableLong : Table where
  same n := part 1 2 (n-1)
  diff n := part 139 250 (n-1)
  one n := if n < 9 then part 139 250 n else if n < 12 then 10^9 / fewWords.getD n 1 + 1
    else unit 1 (n+1)

/-- The share lost after `h`. -/
def lost (T : Table) (c₀ : ℕ → ℕ) (K Q : ℕ) (h : List (Fin 2)) : ℕ :=
  loss T c₀ K Q h (h.getD (h.length - 1) 0) + rate c₀ 1 (Q-2) 48 0

/-- `w` ends with a power for `c₀`. -/
def endsAny (c₀ : ℕ → ℕ) (w : List (Fin 2)) : Bool :=
  (List.range w.length).any fun i => ends c₀ (i+1) w

/-- The continuations of `h` by `k` letters without powers for `c₀`, if `h` without its last letter
has none. -/
def low (c₀ : ℕ → ℕ) : List (Fin 2) → ℕ → ℕ
  | h, 0 => if endsAny c₀ h then 0 else 1
  | h, k+1 => if endsAny c₀ h then 0 else low c₀ (h ++ [0]) k + low c₀ (h ++ [1]) k

/-- What the growth needs for short words. -/
def baseOk (c₀ : ℕ → ℕ) : Bool :=
  (List.range 9).all fun k =>
    decide (7 * low c₀ [0] k ≤ 4 * low c₀ [0] (k+1) ∧
      2 * low c₀ [0, 0] k ≤ low c₀ [0] (k+1) ∧
      (2 ≤ k → 2 * low c₀ [0, 0] k < low c₀ [0] (k+1)) ∧
      (3 ≤ k → 250 * low c₀ [0, 1] k ≤ 139 * low c₀ [0] (k+1)) ∧
      (4 ≤ k → 25 * low c₀ [0] (k+1) ≤ 48 * low c₀ [0] k))

/-- What the growth needs. -/
def growthOk (c₀ : ℕ → ℕ) (Q : ℕ) : Bool :=
  let x := lost tableLong c₀ 4 Q [0, 0]
  let y := lost tableLong c₀ 4 Q [0, 1]
  let z := lost tableShort c₀ 4 Q [0, 0, 0, 1]
  decide (x + y ≤ 250000000 ∧ x ≤ 201400000 ∧ 8 * y + z ≤ 10^9 ∧ 640000000 + z ≤ 10^9)

/-! ## The gaps -/

/-- `w ^ ∞`, cut after `n` letters. -/
def cyc (w : List (Fin 2)) (n : ℕ) : List (Fin 2) := ((List.replicate 12 w).flatten).take n

/-- No prefix of `w` ends with a power for `c₀`. -/
def fine (c₀ : ℕ → ℕ) (w : List (Fin 2)) : Bool :=
  (List.range w.length).all fun i => !endsAny c₀ (w.take (i+1))

/-- A prefix of `w` ends with a power of period at most `K`. -/
def spoiled (c₀ : ℕ → ℕ) (K : ℕ) (w : List (Fin 2)) : Bool :=
  (List.range w.length).any fun i => known c₀ K (w.take (i+1))

/-- The run of `L` letters `0`, and the new letter `1`. -/
def run (L : ℕ) : List (Fin 2) := List.replicate L 0 ++ [1]

/-- Words that can follow `run L` but not `1 :: run L`. -/
def gains (c₀ : ℕ → ℕ) (L : ℕ) : List (List (Fin 2)) :=
  if L = 3 ∧ c₀ 4 = 12 then
    if c₀ 5 = 15 then [cyc [1, 0, 0, 0, 1] 15]
    else [cyc [0, 1, 0, 0, 0, 1] 18, cyc [1, 1, 0, 0, 0, 1] 18]
  else
    let p := cyc (run L) (c₀ (L+1) - 1)
    (p ++ [0]) :: (p ++ [1]) :: if L ≤ 2 then [cyc (1 :: run L) (c₀ (L+2))] else []

/-- A lower bound for the share of the words that can follow `h`. -/
def worth (c₀ : ℕ → ℕ) (K Q : ℕ) (h : List (Fin 2)) : ℕ :=
  if fine c₀ h then 10^9 - lost tableShort c₀ K Q h else 0

/-- What a run of length `L` receives as second payer. -/
def received (c₀ : ℕ → ℕ) (L : ℕ) : ℕ :=
  if c₀ 4 = 12 then if L = 1 then unit 4 7 + unit 4 10 else if L = 2 then unit 4 6 else 0 else 0

/-- The fee at `run L`. -/
def feeAt (c₀ : ℕ → ℕ) (L : ℕ) : ℕ :=
  rate c₀ (L+1) (if L = 3 ∧ c₀ 4 = 12 then 3 else 0) 48 (c₀ (L+1)) + received c₀ L

/-- The exact form of the fee, for `k < 6` letters after the shortest power. -/
def feeSmall (c₀ : ℕ → ℕ) (N k : ℕ) : ℕ :=
  ∑ m ∈ range 3, ∑ r ∈ range (m+1), if r + c₀ (N+1+m) ≤ k + c₀ N then
    low c₀ [0] r * low c₀ [0] (k + c₀ N - (r + c₀ (N+1+m))) else 0

/-- The words that can follow `run L` but not `1 :: run L`, for small `k`. -/
def gainSmall (c₀ : ℕ → ℕ) (L k : ℕ) : ℕ :=
  ((gains c₀ L).map fun p => if fine c₀ (run L ++ p) && decide (p.length ≤ k + c₀ (L+1)) then
    low c₀ (run L ++ p) (k + c₀ (L+1) - p.length) else 0).sum

/-- Neither word begins with the other. -/
def apart (p q : List (Fin 2)) : Bool := !(p.isPrefixOf q) && !(q.isPrefixOf p)

/-- The words `gains` are as claimed. The bound on the lengths leaves at least 4 letters. -/
def gainsOk (c₀ : ℕ → ℕ) (K L : ℕ) : Bool :=
  decide ((gains c₀ L).Pairwise fun p q => apart p q = true) &&
    (gains c₀ L).all fun p => spoiled c₀ K (1 :: run L ++ p) &&
      decide (c₀ (L+1) ≤ p.length ∧
        p.length ≤ c₀ (L+1) + if L = 3 ∧ c₀ 4 = 12 then 6 else 3)

/-- The fee at `run L` is less than the gap to `1 :: run L`. -/
def returnOk (c₀ : ℕ → ℕ) (K Q L : ℕ) : Bool :=
  decide (feeAt c₀ L * 48^6 ≤ ((gains c₀ L).map fun p => worth c₀ K Q (run L ++ p) *
    (25^(p.length - c₀ (L+1)) * 48^(6 - (p.length - c₀ (L+1))))).sum)

/-- The same for few letters. -/
def returnSmallOk (c₀ : ℕ → ℕ) (L : ℕ) : Bool :=
  (List.range 7).all fun k => decide (k < 6 ∧ feeSmall c₀ (L+1) k ≤ gainSmall c₀ L k ∨
    feeAt c₀ L * low c₀ [0] k ≤ 10^9 * gainSmall c₀ L k)

/-- The fee at `run L` and what is lost by the exchange of `0` and `1`. -/
def oldFee (c₀ : ℕ → ℕ) (L : ℕ) : ℕ :=
  rate c₀ 1 0 (L-1) 3 + (feeAt c₀ L * 4^(c₀ (L+1) - 3) / 7^(c₀ (L+1) - 3) + 1)

/-- The fee at `run L` is less than the gap to a further letter `0`. -/
def oldOk (c₀ : ℕ → ℕ) (K Q L : ℕ) : Bool :=
  decide (oldFee c₀ L ≤ worth c₀ K Q (run L ++ [1, 1, 0])) &&
    (List.range 4).all fun k =>
      decide (oldFee c₀ L * low c₀ [0] k ≤ 10^9 * low c₀ (run L ++ [1, 1, 0]) k)

end PowerFree
