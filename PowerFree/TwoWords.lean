module

public import PowerFree.SecondPayer
public import PowerFree.Exponents
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Two letters: the words lost after a history

A history `h` with last letter `l` allows fewer continuations than `l` alone. The program `loss`
lists the words that complete a power with `h`. It knows only a lower bound `c₀` of the match
sequence `c` and the values `c p` for `p ≤ K`. `lossBound` turns the list into a lower bound for
the number of continuations. Everything is counted in natural numbers, with shares in units of
`10⁻⁹`.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (wordsOf mem_wordsOf Forced)

/-- What the computations know about `c`. -/
structure Known (c c₀ : ℕ → ℕ) (K : ℕ) : Prop where
  seq : MatchSeq c 2
  one : c 1 = 3
  le : ∀ p, 1 ≤ p → c₀ p ≤ c p
  eq : ∀ p, 1 ≤ p → p ≤ K → c p = c₀ p

/-! ## The program -/

/-- The next `n` letters after `h` with period `P`. -/
def ext (P : ℕ) : ℕ → List (Fin 2) → List (Fin 2)
  | 0, _ => []
  | n+1, h => h.getD (h.length - P) 0 :: ext P n (h ++ [h.getD (h.length - P) 0])

/-- `w` ends with a power of period `P`. -/
def ends (c₀ : ℕ → ℕ) (P : ℕ) (w : List (Fin 2)) : Bool :=
  decide (P + c₀ P ≤ w.length) &&
    (w.drop (w.length - c₀ P) == (w.drop (w.length - c₀ P - P)).take (c₀ P))

/-- `w` ends with a power of a period up to `K`. -/
def known (c₀ : ℕ → ℕ) (K : ℕ) (w : List (Fin 2)) : Bool :=
  (List.range K).any fun i => ends c₀ (i+1) w

/-- The word `p` need not be counted: either it cannot follow `l`, or `h` is spoiled before. -/
def skip (c₀ : ℕ → ℕ) (K : ℕ) (h : List (Fin 2)) (l : Fin 2) (p : List (Fin 2)) : Bool :=
  ((List.range p.length).any fun i => known c₀ K (l :: p.take (i+1))) ||
    (List.range (p.length - 1)).any fun i => known c₀ K (h ++ p.take (i+1))

/-- After `p` only one letter is possible. -/
def dead (c₀ : ℕ → ℕ) (K : ℕ) (l : Fin 2) (p : List (Fin 2)) : Bool :=
  known c₀ K (l :: (p ++ [0])) || known c₀ K (l :: (p ++ [1]))

/-- Upper bounds, in units of `10⁻⁹`, for the shares of the words that begin with `n` given letters.
The last two of these are equal (`same`) or different (`diff`), or only one letter can follow
(`one`). -/
structure Table where
  same : ℕ → ℕ
  diff : ℕ → ℕ
  one : ℕ → ℕ

/-- The share of the words that begin with `p`. -/
def share (T : Table) (c₀ : ℕ → ℕ) (K : ℕ) (h : List (Fin 2)) (l : Fin 2) (forced : Bool)
    (p : List (Fin 2)) : ℕ :=
  if p.length = 0 then 10^9
  else if skip c₀ K h l p then 0
  else if forced || dead c₀ K l p then T.one p.length
  else if (l :: p).getD p.length 0 = (l :: p).getD (p.length - 1) 0 then T.same p.length
  else T.diff p.length

/-- The number of matches at distance `P` at the end of `h`. -/
def matches' (h : List (Fin 2)) (P : ℕ) : ℕ :=
  ((List.range (h.length - P)).takeWhile fun i =>
    h.getD (h.length - 1 - i) 0 == h.getD (h.length - 1 - i - P) 0).length

/-- Sum over all words of length `m`. -/
def sumWords : ℕ → (List (Fin 2) → ℕ) → ℕ
  | 0, f => f []
  | m+1, f => sumWords m (fun x => f (0 :: x)) + sumWords m fun x => f (1 :: x)

/-- The shares of the words lost through periods below `Q`, and through visible periods. -/
def loss (T : Table) (c₀ : ℕ → ℕ) (K Q : ℕ) (h : List (Fin 2)) (l : Fin 2) : ℕ :=
  (∑ i ∈ range (h.length - 1), if matches' h (i+1) = 0 then 0 else
      share T c₀ K h l false (ext (i+1) (c₀ (i+1) - matches' h (i+1)) h)) +
    ∑ i ∈ range (Q - 2), ∑ m ∈ range (i+1), if h.length < i + 2 - m then 0 else
      sumWords m fun x =>
        share T c₀ K h l (decide (m = i)) (x ++ ext (i+2) (c₀ (i+2)) (h ++ x))

/-! ## Correctness of the program -/

variable {c c₀ : ℕ → ℕ} {K : ℕ}

theorem sum_wordsOf (m : ℕ) (f : List (Fin 2) → ℕ) :
    ∑ x ∈ wordsOf (Fin 2) m, f x = sumWords m f := by
  induction m generalizing f with
  | zero =>
    have : wordsOf (Fin 2) 0 = {[]} := by ext v; simp
    rw [this, sum_singleton, sumWords]
  | succ m ih =>
    have h : wordsOf (Fin 2) (m+1) = univ.biUnion fun a : Fin 2 =>
        (wordsOf (Fin 2) m).image (List.cons a) := by
      ext v
      simp only [mem_wordsOf, mem_biUnion, mem_univ, true_and, mem_image]
      constructor
      · intro h
        cases v with
        | nil => simp at h
        | cons a v => exact ⟨a, v, by simpa using h, rfl⟩
      · rintro ⟨a, v, h, rfl⟩
        simp [h]
    rw [h, sum_biUnion]
    · simp only [sum_image fun x _ y _ h => (List.cons.inj h).2, ih, Fin.sum_univ_two, sumWords]
    · intro a _ b _ hab
      refine disjoint_left.mpr fun v h1 h2 => hab ?_
      obtain ⟨x, -, rfl⟩ := mem_image.mp h1
      obtain ⟨y, -, h3⟩ := mem_image.mp h2
      exact (List.cons.inj h3).1.symm

theorem ext_length (P n : ℕ) (h : List (Fin 2)) : (ext P n h).length = n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp [ext, ih]

theorem getElem?_getD {h : List (Fin 2)} {i : ℕ} (hi : i < h.length) :
    h[i]? = some (h.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- Letters forced by the period `P` are those of `ext`. -/
theorem ext_prefix {P n : ℕ} {h v : List (Fin 2)} (hP : 1 ≤ P) (hPh : P ≤ h.length)
    (hn : n ≤ v.length) (hv : ∀ i < n, v[i]? = (h ++ v)[h.length + i - P]?) :
    ext P n h <+: v := by
  induction n generalizing h v with
  | zero => exact List.nil_prefix
  | succ n ih =>
    cases v with
    | nil => simp at hn
    | cons a v =>
      have h1 := hv 0 (by omega)
      have h0 := getElem?_getD (h := h) (i := h.length - P) (by omega)
      rw [show h.length + 0 - P = h.length - P by omega, List.getElem?_append_left (by omega),
        h0] at h1
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
      rw [ext, ← h1, List.cons_prefix_cons]
      refine ⟨rfl, ih (by simp; omega) (by simpa using hn) fun i hi => ?_⟩
      have h2 := hv (i+1) (by omega)
      rw [List.getElem?_cons_succ] at h2
      rw [h2, List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
      congr 1; omega

theorem ext_getElem? {P n : ℕ} {h : List (Fin 2)} (hP : 1 ≤ P) (hPh : P ≤ h.length) :
    ∀ i < n, (ext P n h)[i]? = (h ++ ext P n h)[h.length + i - P]? := by
  induction n generalizing h with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    have e : h ++ ext P (n+1) h =
        (h ++ [h.getD (h.length - P) 0]) ++ ext P n (h ++ [h.getD (h.length - P) 0]) := by
      simp [ext]
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · have h1 := getElem?_getD (h := h) (i := h.length - P) (by omega)
      rw [show h.length + 0 - P = h.length - P by omega, List.getElem?_append_left (by omega), h1,
        ext, List.getElem?_cons_zero]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
      have h1 := ih (h := h ++ [h.getD (h.length - P) 0]) (by simp; omega) j (by omega)
      rw [e, ext, List.getElem?_cons_succ, h1, List.length_append, List.length_singleton]
      congr 1; omega

theorem not_good_of_ends {P : ℕ} (hP : 1 ≤ P) (he : c P = c₀ P) {w : List (Fin 2)}
    (h : ends c₀ P w = true) : ¬ Good c w := by
  unfold ends at h
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  intro hg
  refine hg (w.length - c₀ P - P) P ⟨hP, by omega, fun i hi => ?_⟩
  rw [he] at hi
  have h3 := congrArg (fun l => l[i]?) h2
  simp only [List.getElem?_drop, List.getElem?_take_of_lt hi] at h3
  rw [← h3]
  congr 1; omega

theorem Known.not_good (hK : Known c c₀ K) {w : List (Fin 2)} (h : known c₀ K w = true) :
    ¬ Good c w := by
  unfold known at h
  rw [List.any_eq_true] at h
  obtain ⟨i, h1, h2⟩ := h
  have h3 := List.mem_range.mp h1
  exact not_good_of_ends (by omega) (hK.eq _ (by omega) (by omega)) h2

theorem le_matches {h : List (Fin 2)} {P t : ℕ} (ht : t ≤ h.length - P)
    (hm : ∀ i < t, h[h.length-1-i]? = h[h.length-1-i-P]?) : t ≤ matches' h P := by
  unfold matches'
  have h1 : List.range t <+: List.range (h.length - P) := by
    rw [List.prefix_iff_eq_take, List.length_range, List.take_range, min_eq_left ht]
  obtain ⟨r, hr⟩ := h1
  rw [← hr, List.takeWhile_append_of_pos, List.length_append, List.length_range]
  · omega
  · intro i hi
    have h2 := List.mem_range.mp hi
    have h3 := hm i h2
    rw [getElem?_getD (by omega), getElem?_getD (by omega)] at h3
    simpa using h3

/-! ## Counting the continuations with a given beginning -/

/-- The table is correct at length `k`. -/
structure Table.Valid (T : Table) (c : ℕ → ℕ) (k : ℕ) : Prop where
  same : ∀ n, 1 ≤ n → n ≤ k → ∀ x : Fin 2, 10^9 * F c [x, x] (k-n) ≤ T.same n * W c (Fin 2) k
  diff : ∀ n, 1 ≤ n → n ≤ k → ∀ x y : Fin 2, x ≠ y →
    10^9 * F c [x, y] (k-n) ≤ T.diff n * W c (Fin 2) k
  one : ∀ n, 1 ≤ n → n < k → ∀ x y : Fin 2, 10^9 * F c [x, y] (k-n-1) ≤ T.one n * W c (Fin 2) k
  last : 1 ≤ k → 10^9 ≤ T.one k * W c (Fin 2) k

theorem card_prefix_le {k : ℕ} {l : Fin 2} {p : List (Fin 2)} (S : Finset (List (Fin 2)))
    (hS : ∀ v ∈ S, v.length = k ∧ Good c (l :: v) ∧ p <+: v) :
    S.card ≤ F c (l :: p) (k - p.length) := by
  unfold F
  refine card_le_card_of_injOn (List.drop p.length) (fun v hv => ?_) fun v hv v' hv' he => ?_
  · obtain ⟨h1, h2, t, rfl⟩ := hS v hv
    rw [List.length_append] at h1
    simp only [List.drop_left, mem_coe, mem_filter, mem_wordsOf]
    exact ⟨by omega, by simpa using h2⟩
  · obtain ⟨-, -, t, rfl⟩ := hS v hv
    obtain ⟨-, -, t', rfl⟩ := hS v' hv'
    simp only [List.drop_left] at he
    rw [he]

theorem two_last {l : Fin 2} {p : List (Fin 2)} (hp : p.length ≠ 0) :
    ∃ t, l :: p = t ++ [(l :: p).getD (p.length - 1) 0, (l :: p).getD p.length 0] := by
  obtain ⟨p', y, rfl⟩ : ∃ p' y, p = p' ++ [y] := by
    rcases List.eq_nil_or_concat p with rfl | ⟨p', y, rfl⟩
    · simp at hp
    · exact ⟨p', y, by simp⟩
  rcases List.eq_nil_or_concat p' with rfl | ⟨q, x, rfl⟩
  · exact ⟨[], by simp⟩
  · refine ⟨l :: q, ?_⟩
    simp [List.getD_eq_getElem?_getD]

/-- The count behind `share`. If only one letter can follow `p`, it is `z`. -/
theorem card_share_le (hK : Known c c₀ K) {T : Table} {k : ℕ} (hT : T.Valid c k)
    {h : List (Fin 2)} {l : Fin 2} {forced : Bool} {p : List (Fin 2)}
    (S : Finset (List (Fin 2)))
    (hS : ∀ v ∈ S, v.length = k ∧ Good c (l :: v) ∧ p <+: v ∧
      ∀ i < p.length, Good c (h ++ p.take i))
    (hf : forced = true → ∃ z, ∀ v ∈ S, v ≠ p → p ++ [z] <+: v) :
    10^9 * S.card ≤ share T c₀ K h l forced p * W c (Fin 2) k := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp
  have hcard : S.card ≤ W c (Fin 2) k := by
    rw [← F_single l k]
    unfold F
    refine card_le_card fun v hv => mem_filter.mpr ⟨mem_wordsOf.mpr (hS v hv).1, ?_⟩
    simpa using (hS v hv).2.1
  unfold share
  split
  · exact Nat.mul_le_mul_left _ hcard
  rename_i hp
  obtain ⟨g1, g2, g3, g4⟩ := hS v₀ hv₀
  have hpk : p.length ≤ k := g1 ▸ g3.length_le
  have hskip : skip c₀ K h l p = false := by
    by_contra hn
    rw [Bool.not_eq_false] at hn
    unfold skip at hn
    rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hn
    rcases hn with ⟨i, -, h2⟩ | ⟨i, h1, h2⟩
    · refine hK.not_good h2 ?_
      obtain ⟨t, ht⟩ := (List.take_prefix (i+1) p).trans g3
      rw [← ht, ← List.cons_append] at g2
      exact g2.left
    · have := List.mem_range.mp h1
      exact hK.not_good h2 (g4 _ (by omega))
  rw [hskip]
  simp only [Bool.false_eq_true, ite_false]
  split
  · -- one letter only
    rename_i hd
    obtain ⟨z, hz⟩ : ∃ z, ∀ v ∈ S, v ≠ p → p ++ [z] <+: v := by
      rw [Bool.or_eq_true] at hd
      rcases hd with hd | hd
      · exact hf hd
      have key : ∀ b z : Fin 2, (∀ a : Fin 2, a ≠ b → a = z) →
          known c₀ K (l :: (p ++ [b])) = true → ∀ v ∈ S, v ≠ p → p ++ [z] <+: v := by
        intro b z hbz hb v hv hvp
        obtain ⟨-, k2, ⟨t, rfl⟩, -⟩ := hS v hv
        cases t with
        | nil => simp at hvp
        | cons a t =>
          have : a = z := by
            refine hbz a ?_
            rintro rfl
            refine hK.not_good hb ?_
            have e : l :: (p ++ a :: t) = l :: (p ++ [a]) ++ t := by simp
            rw [e] at k2
            exact k2.left
          exact ⟨t, by simp [this]⟩
      unfold dead at hd
      rw [Bool.or_eq_true] at hd
      rcases hd with hd | hd
      · exact ⟨1, key 0 1 (by decide) hd⟩
      · exact ⟨0, key 1 0 (by decide) hd⟩
    rcases Nat.eq_or_lt_of_le hpk with hk | hk
    · have h1 : S ⊆ {p} := by
        intro v hv
        obtain ⟨k1, -, k3, -⟩ := hS v hv
        exact mem_singleton.mpr (k3.eq_of_length (by omega)).symm
      have h2 := card_le_card h1
      rw [card_singleton] at h2
      have h3 := hT.last (by omega)
      rw [hk]
      omega
    · have h1 := card_prefix_le (c := c) (k := k) (l := l) (p := p ++ [z]) S fun v hv => by
        obtain ⟨k1, k2, -, -⟩ := hS v hv
        refine ⟨k1, k2, hz v hv ?_⟩
        rintro rfl
        omega
      obtain ⟨t, ht⟩ := two_last (l := l) (p := p ++ [z]) (by simp)
      rw [ht] at h1
      have h2 := h1.trans (F_append _ _ _)
      rw [List.length_append, List.length_singleton, ← Nat.sub_sub] at h2
      exact (Nat.mul_le_mul_left _ h2).trans (hT.one _ (by omega) hk _ _)
  · have h1 := card_prefix_le (c := c) (k := k) (l := l) (p := p) S fun v hv =>
      ⟨(hS v hv).1, (hS v hv).2.1, (hS v hv).2.2.1⟩
    obtain ⟨t, ht⟩ := two_last (l := l) (p := p) hp
    rw [ht] at h1
    have h2 := Nat.mul_le_mul_left (10^9) (h1.trans (F_append _ _ _))
    split
    · rename_i he
      rw [he] at h2
      exact h2.trans (hT.same _ (by omega) hpk _)
    · rename_i he
      exact h2.trans (hT.diff _ (by omega) hpk _ _ (Ne.symm he))

end PowerFree
