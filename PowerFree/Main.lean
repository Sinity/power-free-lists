module

public import PowerFree.Vertex

@[expose] public section

/-!
# Good words from lists

`account` adds the inequality for one vertex over the tree. It takes the payer of each word as an
argument, and needs only that all fees are covered. With the first payer alone this gives
`TreeBound` for match sequences without long words (`treeBound_of_not_dvd`). From `TreeBound` follow
the comparison below a given word (`countFrom_ge`) and for whole trees (`adaptive`); `constant`
shows that the bound is attained.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (wordsOf mem_wordsOf continuations mem_continuations Path path_snoc nodes mem_nodes
  suf suf_self Fresh below path_below)

variable {α : Type} {c : ℕ → ℕ} {μ : ℕ} {lam : ℝ}

/-- The number of continuations of `u` by `n` letters that follow `choices` and make a good
word. -/
noncomputable def countFrom (c : ℕ → ℕ) (choices : List α → Finset α) (u : List α) (n : ℕ) : ℕ :=
  ((continuations choices u n).filter fun v => Good c (u ++ v)).card

/-- Good vertices of depth `d`. -/
noncomputable def valid (c : ℕ → ℕ) (choices : List α → Finset α) (d : ℕ) : Finset (List α) :=
  (nodes choices d).filter (Good c)

variable {choices : List α → Finset α}

theorem sum_children (d : ℕ) (f : List α → ℝ) :
    ∑ u ∈ valid c choices d, ∑ a ∈ choices u, f (u ++ [a]) =
      ∑ w ∈ (nodes choices (d+1)).filter (fun w => Good c w.dropLast), f w := by
  rw [sum_sigma']
  apply sum_bij (fun (x : (_ : List α) × α) _ => x.1 ++ [x.2])
  · rintro ⟨u, a⟩ hx
    obtain ⟨h1, h2⟩ := mem_sigma.mp hx
    obtain ⟨h3, h4⟩ := mem_filter.mp h1
    obtain ⟨h5, h6⟩ := mem_nodes.mp h3
    simp only at h2 h4 h5 h6
    exact mem_filter.mpr ⟨mem_nodes.mpr ⟨by simp [h5], path_snoc.mpr ⟨h6, h2⟩⟩, by simpa using h4⟩
  · rintro ⟨u, a⟩ _ ⟨u', a'⟩ _ h
    simp only at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h2
    subst h1; subst h2; rfl
  · intro w hw
    obtain ⟨h1, h2⟩ := mem_filter.mp hw
    obtain ⟨h3, h4⟩ := mem_nodes.mp h1
    have hne : w ≠ [] := by rintro rfl; simp at h3
    have he := List.dropLast_append_getLast hne
    rw [← he] at h4
    obtain ⟨h5, h6⟩ := path_snoc.mp h4
    exact ⟨⟨w.dropLast, w.getLast hne⟩, mem_sigma.mpr ⟨mem_filter.mpr
      ⟨mem_nodes.mpr ⟨by simp [h3], h5⟩, h2⟩, h6⟩, he⟩
  · intro _ _; rfl

theorem good_of_parent {w p r : List α} (h : Good c w.dropLast) (he : w = p ++ r) (hr : r ≠ []) :
    Good c p := by
  rw [he, List.dropLast_append_of_ne_nil hr] at h
  exact h.left

/-! ## Accounting -/

section Account
variable (c) (β : Type) [Fintype β] [Inhabited β] (choices : List α → Finset α) (n : ℕ)

/-- Words with a good parent that end in a power which the potential does not see. -/
noncomputable def hidden : Finset (List α) :=
  ((range (n+1)).biUnion (nodes choices)).filter fun w =>
    Good c w.dropLast ∧ ¬ Good c w ∧ Good c (suf (Fintype.card β) w)

variable {c β choices n}

omit [Inhabited β] in
theorem mem_hidden {w : List α} : w ∈ hidden c β choices n ↔ w.length ≤ n ∧ Path choices [] w ∧
    Good c w.dropLast ∧ ¬ Good c w ∧ Good c (suf (Fintype.card β) w) := by
  unfold hidden
  simp only [mem_filter, mem_biUnion, mem_range, mem_nodes]
  constructor
  · rintro ⟨⟨d, h1, h2, h3⟩, h4⟩; exact ⟨by omega, h3, h4⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨w.length, by omega, rfl, h2⟩, h3⟩

omit [Inhabited β] in
theorem hidden_dec (hc : MatchSeq c μ) (hq : 1 ≤ Fintype.card β) {w : List α}
    (hw : w ∈ hidden c β choices n) : ∃ u z Y P, Dec c (Fintype.card β) w u z Y P := by
  obtain ⟨-, -, h1, h2, h3⟩ := mem_hidden.mp hw
  have hne : w ≠ [] := by
    rintro rfl
    exact h2 (good_of_length hc (by simp))
  have he := List.dropLast_append_getLast hne
  rw [← he] at h2 h3
  have h := exists_dec hc hq h1 h2 h3
  rwa [he] at h

local notation "qq" => Fintype.card β

/-- **Accounting**, from depth `m` on. The words of length at most `m` have at most `q` letters,
so no edge above depth `m` is fresh. Each hidden word is paid for at a fresh edge above it, and at
each fresh edge the sum of the costs is covered. -/
theorem account (hc : MatchSeq c μ) (hl : Constants qq μ lam) (hq : 1 ≤ qq) {m : ℕ} (hm : m ≤ n)
    (hchoices : ∀ u : List α, Path choices [] u → m ≤ u.length → u.length < n →
      (choices u).card = qq)
    (htop : ∀ u : List α, Path choices [] u → u.length ≤ m → u.toFinset.card ≤ qq)
    (pay : List α → List α)
    (hpay : ∀ w ∈ hidden c β choices n,
      ∃ t a r, pay w = t ++ [a] ∧ w = pay w ++ r ∧ r ≠ [] ∧ Fresh qq t a)
    (hfee : ∀ u a, Good c u → Fresh qq u a → Pays c β u (n - (u.length+1))
      (∑ w ∈ (hidden c β choices n).filter (fun w => pay w = u ++ [a]), cost c β n w)) :
    ∑ w ∈ valid c choices m, (Pot c β (n - m) w : ℝ) ≤ countFrom c choices [] n := by
  set Ω := hidden c β choices n with hΩ
  let fee : List α → ℝ := fun v => ∑ w ∈ Ω.filter (fun w => pay w = v), cost c β n w
  have hfee0 : ∀ v, 0 ≤ fee v := fun v => sum_nonneg fun w _ => cost_nonneg n w
  have hfresh : ∀ u a, ¬ Fresh qq u a → fee (u ++ [a]) ≤ 0 := by
    intro u a hf
    refine (sum_eq_zero fun w hw => ?_).le
    obtain ⟨h1, h2⟩ := mem_filter.mp hw
    obtain ⟨t, b, -, h3, -, -, h4⟩ := hpay w h1
    obtain ⟨rfl, h5⟩ := List.append_inj' (h2.symm.trans h3) rfl
    obtain rfl := (List.cons.inj h5).1
    exact absurd h4 hf
  -- one level
  let Φ : ℕ → ℝ := fun d => ∑ w ∈ valid c choices d, (Pot c β (n-d) w : ℝ)
  have hstep : ∀ d, m ≤ d → d < n → Φ d ≤ Φ (d+1) +
      ∑ w ∈ Ω.filter (fun w => w.length = d+1), cost c β n w -
      ∑ v ∈ valid c choices (d+1), fee v := by
    intro d hmd hdn
    have s1 : Φ d ≤ ∑ v ∈ valid c choices d, ∑ a ∈ choices v,
        ((Pot c β (n-(d+1)) (v ++ [a]) : ℝ) - fee (v ++ [a])) := by
      apply sum_le_sum
      intro v hv
      obtain ⟨h1, h2⟩ := mem_filter.mp hv
      obtain ⟨h3, h3'⟩ := mem_nodes.mp h1
      have h4 := vertex hc hl hq h2 (choices v) (hchoices v h3' (by omega) (by omega))
        (n-(d+1)) (fun a => fee (v ++ [a])) (hfresh v) (fun a hf => by
          have := hfee v a h2 hf
          rwa [h3] at this)
      rwa [show n - (d+1) + 1 = n - d by omega] at h4
    rw [sum_children d (fun w => (Pot c β (n-(d+1)) w : ℝ) - fee w)] at s1
    rw [← sum_filter_add_sum_filter_not _ (Good c)] at s1
    have s2 : ((nodes choices (d+1)).filter (fun w => Good c w.dropLast)).filter (Good c) =
        valid c choices (d+1) := by
      ext w
      simp only [valid, mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        have hne : w ≠ [] := by rintro rfl; have := (mem_nodes.mp h1).1; simp at this
        rw [← List.dropLast_append_getLast hne] at h2
        exact h2.left
    rw [s2, sum_sub_distrib] at s1
    have s3 : ∑ w ∈ ((nodes choices (d+1)).filter (fun w => Good c w.dropLast)).filter
          (fun w => ¬ Good c w), ((Pot c β (n-(d+1)) w : ℝ) - fee w) ≤
        ∑ w ∈ Ω.filter (fun w => w.length = d+1), cost c β n w := by
      calc _ ≤ ∑ w ∈ ((nodes choices (d+1)).filter (fun w => Good c w.dropLast)).filter
              (fun w => ¬ Good c w), (if w ∈ Ω then cost c β n w else 0) := by
            apply sum_le_sum
            intro w hw
            obtain ⟨h1, h2⟩ := mem_filter.mp hw
            obtain ⟨h3, h4⟩ := mem_filter.mp h1
            obtain ⟨h5, h6⟩ := mem_nodes.mp h3
            have h7 := hfee0 w
            split
            · have hne : w ≠ [] := by rintro rfl; simp at h5
              have : (Pot c β (n-(d+1)) w : ℝ) ≤ W c β (n-(d+1)) := by
                exact_mod_cast Pot_le_W hq hne _
              unfold cost; rw [h5]; linarith
            · rename_i h8
              have : Pot c β (n-(d+1)) w = 0 := by
                apply Pot_bad
                intro h9
                exact h8 (mem_hidden.mpr ⟨by omega, h6, h4, h2, h9⟩)
              rw [this]; simpa using h7
        _ = ∑ w ∈ (((nodes choices (d+1)).filter (fun w => Good c w.dropLast)).filter
              (fun w => ¬ Good c w)).filter (fun w => w ∈ Ω), cost c β n w := by
            rw [sum_filter (fun w => w ∈ Ω)]
        _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro w hw
              obtain ⟨h1, h2⟩ := mem_filter.mp hw
              have h3 := (mem_filter.mp (mem_filter.mp h1).1).1
              exact mem_filter.mpr ⟨h2, (mem_nodes.mp h3).1⟩
            · intro w _ _; exact cost_nonneg n w
    simp only [Φ]
    linarith
  have hsum : ∀ i, m ≤ i → i ≤ n → Φ m ≤ Φ i +
      ∑ d ∈ Ico m i, ∑ w ∈ Ω.filter (fun w => w.length = d+1), cost c β n w -
      ∑ d ∈ Ico m i, ∑ v ∈ valid c choices (d+1), fee v := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; simp
    | succ i hi ih =>
      intro hin
      have h1 := ih (by omega)
      have h2 := hstep i hi (by omega)
      rw [sum_Ico_succ_top hi, sum_Ico_succ_top hi]
      linarith
  -- all costs are paid
  have hbal : ∑ d ∈ Ico m n, ∑ w ∈ Ω.filter (fun w => w.length = d+1), cost c β n w ≤
      ∑ d ∈ Ico m n, ∑ v ∈ valid c choices (d+1), fee v := by
    have hlenpay : ∀ w ∈ Ω, (pay w).length - 1 ∈ Ico m n ∧
        pay w ∈ valid c choices ((pay w).length - 1 + 1) := by
      intro w hw
      obtain ⟨t, a, r, h1, h2, h3, hf⟩ := hpay w hw
      obtain ⟨h4, h5, h6, _⟩ := mem_hidden.mp hw
      have h7 := congrArg List.length h1
      have h8 := congrArg List.length h2
      have h9 := List.length_pos_iff.mpr h3
      simp only [List.length_append, List.length_singleton] at h7 h8
      have h10 : m < (pay w).length := by
        by_contra! h
        have := htop (pay w) (h5.prefix h2) h
        rw [h1] at this
        have := hf.lt_card
        omega
      exact ⟨mem_Ico.mpr (by omega), mem_filter.mpr ⟨mem_nodes.mpr ⟨by omega, h5.prefix h2⟩,
        good_of_parent h6 h2 h3⟩⟩
    have b1 : ∑ d ∈ Ico m n, ∑ w ∈ Ω.filter (fun w => w.length = d+1), cost c β n w ≤
        ∑ w ∈ Ω, cost c β n w := by
      rw [← sum_biUnion]
      · apply sum_le_sum_of_subset_of_nonneg
        · intro w hw
          obtain ⟨d, _, h⟩ := mem_biUnion.mp hw
          exact (mem_filter.mp h).1
        · intro w _ _; exact cost_nonneg n w
      · intro a _ b _ hab
        apply disjoint_left.mpr
        intro w h1 h2
        have h1 := (mem_filter.mp h1).2
        have h2 := (mem_filter.mp h2).2
        omega
    have b2 : ∑ d ∈ Ico m n, ∑ v ∈ valid c choices (d+1), fee v = ∑ w ∈ Ω, cost c β n w := by
      rw [← sum_biUnion]
      · apply sum_fiberwise_of_maps_to
        intro w hw
        obtain ⟨h1, h2⟩ := hlenpay w hw
        exact mem_biUnion.mpr ⟨_, h1, h2⟩
      · intro a _ b _ hab
        apply disjoint_left.mpr
        intro w h1 h2
        have h1 := (mem_nodes.mp (mem_filter.mp h1).1).1
        have h2 := (mem_nodes.mp (mem_filter.mp h2).1).1
        omega
    rw [b2]; exact b1
  have hfin := hsum n hm le_rfl
  have hnn : Φ n ≤ countFrom c choices [] n := by
    simp only [Φ, Nat.sub_self]
    calc _ ≤ ∑ w ∈ valid c choices n, (1:ℝ) := by
          apply sum_le_sum; intro w _
          have : Pot c β 0 w ≤ 1 := by
            unfold Pot; rw [F_zero]; split <;> simp
          exact_mod_cast this
      _ = _ := by
          rw [sum_const, nsmul_eq_mul, mul_one]
          simp only [countFrom, valid, nodes, List.nil_append]
  change Φ m ≤ _
  linarith

/-- The conclusion of the accounting, for all trees with letters in `α`. -/
def TreeBound (c : ℕ → ℕ) (β α : Type) [Fintype β] [Inhabited β] : Prop :=
  ∀ (choices : List α → Finset α) (n m : ℕ), m ≤ n →
    (∀ u : List α, Path choices [] u → m ≤ u.length → u.length < n →
      (choices u).card = Fintype.card β) →
    (∀ u : List α, Path choices [] u → u.length ≤ m → u.toFinset.card ≤ Fintype.card β) →
    ∑ w ∈ valid c choices m, (Pot c β (n - m) w : ℝ) ≤ countFrom c choices [] n

/-- The accounting with the first payer alone. No number `N ≥ c (q-1) + q - 1` divides `c N`. -/
theorem treeBound_of_not_dvd (hc : MatchSeq c μ) (hl : Constants qq μ lam) (hq : 3 ≤ qq)
    (hd : ∀ N, c (qq - 1) + (qq - 1) ≤ N → ¬ N ∣ c N) : TreeBound c β α := by
  intro choices n m hm hchoices htop
  rcases isEmpty_or_nonempty α with hα | hα
  · refine account hc hl (by omega) hm hchoices htop id (fun w hw => ?_)
      fun u a _ _ => isEmptyElim a
    obtain ⟨-, z, -⟩ := hidden_dec hc (by omega) hw
    exact isEmptyElim z
  have hdec : ∀ w ∈ hidden c β choices n, ∃ u z Y P, Dec c qq w u z Y P := fun w hw =>
    hidden_dec hc (by omega) hw
  choose! u z Y P hD using hdec
  refine account hc hl (by omega) hm hchoices htop (fun w => u w ++ [z w]) (fun w hw => ?_)
    fun u₀ a hu hf => ?_
  · obtain ⟨R, h1, h2, -⟩ := (hD w hw).eq
    have h3 := hc.lt (p := P w) (by have := (hD w hw).len; omega)
    refine ⟨u w, z w, Y w ++ R, rfl, by rw [List.append_assoc]; simpa using h1, fun h => ?_,
      (hD w hw).fresh⟩
    have := congrArg List.length h
    rw [List.length_append, List.length_nil] at this
    omega
  · have hfee := feeLe_crossing (β := β) (k := n - (u₀.length+1)) hc hl
      (show 1 ≤ (suf (qq-1) u₀).length + 1 by omega)
    have h1 := pays_of_return hc hl (by omega) hu hf hfee fun e o hS ho hcard _ =>
      gap_return hc hl hq hd hS ho hcard (by rwa [List.length_map])
    have h2 := first_le (β := β) hc (by omega) 0 (n := n) (u := u₀) (z := a)
      ((hidden c β choices n).filter fun w => u w ++ [z w] = u₀ ++ [a]) Y P (fun w hw => by
        obtain ⟨h3, h4⟩ := mem_filter.mp hw
        obtain ⟨h5, h6⟩ := List.append_inj' h4 rfl
        have h7 := hD w h3
        rw [h5, (List.cons.inj h6).1] at h7
        obtain ⟨h8, -, h9, -⟩ := mem_hidden.mp h3
        obtain ⟨R, k1, k2, -⟩ := h7.eq
        have k3 := hc.lt (p := P w) (by have := h7.len; omega)
        refine ⟨h7, h8, (good_of_parent (p := u₀ ++ a :: Y w) (r := R) h9 k1 ?_).right,
          h7.len.trans' (by omega)⟩
        rintro rfl
        rw [List.length_nil] at k2
        omega)
    simp only [Nat.zero_le, filter_true] at h2
    intro G o k1 e k2 b
    have := h1 G o k1 e k2 b
    unfold crossing at this
    linarith

/-- **Below a history.** If `h` is good and has at most `q` different letters, the tree below `h`
has at least as many good words as one alphabet of `q` letters allows after `h`. The map `e` names
the letters of `h` in that alphabet. -/
theorem countFrom_ge (hT : TreeBound c β α) {h : List α} (hh : Good c h) {e : α → β}
    (he : ∀ a ∈ h, ∀ b ∈ h, e a = e b → a = b) (k : ℕ)
    (hchoices : ∀ v : List α, v.length < k → (choices (h ++ v)).card = qq) :
    F c (h.map e) k ≤ countFrom c choices h k := by
  have hcard : h.toFinset.card ≤ qq := by
    rw [← card_image_of_injOn (f := e) (by
      intro a ha b hb hab
      exact he a (by simpa using ha) b (by simpa using hb) hab)]
    exact card_le_univ _
  have hroot {u : List α} (hu : Path (below h choices) [] u) (hl : h.length ≤ u.length) :
      ∃ v, u = h ++ v := by
    have h1 : u.take h.length <+: h := (path_below (by simp)).mp
      (hu.prefix (List.take_append_drop h.length u).symm)
    have h2 := h1.eq_of_length (by simp [hl])
    exact ⟨u.drop h.length, by conv_lhs => rw [← List.take_append_drop h.length u, h2]⟩
  have key := hT (below h choices) (h.length + k) h.length (by omega)
    (by
      intro u hu h1 h2
      obtain ⟨v, rfl⟩ := hroot hu h1
      rw [List.length_append] at h1 h2
      rw [below, ite_eq_right (by rw [List.length_append]; omega)]
      exact hchoices v (by omega))
    (fun u hu h1 => ((card_le_card fun a ha => by
      rw [List.mem_toFinset] at ha ⊢
      exact ((path_below h1).mp hu).subset ha)).trans hcard)
  have hv : valid c (below h choices) h.length = {h} := by
    ext w
    rw [valid, mem_filter, mem_nodes, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      exact ((path_below h1.le).mp h2).eq_of_length h1
    · rintro rfl
      exact ⟨⟨rfl, (path_below le_rfl).mpr (List.prefix_refl _)⟩, hh⟩
  rw [hv, sum_singleton, Nat.add_sub_cancel_left, Pot_eq (suf_self hcard) he] at key
  refine le_trans (by exact_mod_cast key) ?_
  unfold countFrom
  refine card_le_card_of_injOn (List.drop h.length) ?_ ?_
  · intro w hw
    obtain ⟨h1, h2⟩ := mem_filter.mp hw
    obtain ⟨h3, h4⟩ := mem_continuations.mp h1
    obtain ⟨v, rfl⟩ := hroot h4 (by omega)
    rw [List.length_append] at h3
    rw [List.drop_left]
    refine mem_filter.mpr ⟨mem_continuations.mpr ⟨by omega, fun v₁ a v₂ hv => ?_⟩,
      by simpa using h2⟩
    have := h4 (h ++ v₁) a v₂ (by rw [hv, List.append_assoc])
    rwa [List.nil_append, below, ite_eq_right (by rw [List.length_append]; omega)] at this
  · intro w hw w' hw' hww
    obtain ⟨h1, h2⟩ := mem_continuations.mp (mem_filter.mp hw).1
    obtain ⟨h3, h4⟩ := mem_continuations.mp (mem_filter.mp hw').1
    obtain ⟨v, rfl⟩ := hroot h2 (by omega)
    obtain ⟨v', rfl⟩ := hroot h4 (by omega)
    simpa using hww

end Account

/-! ## Statements -/

/-- The number of good words of length `n` over `q` letters. -/
noncomputable def wordCount (c : ℕ → ℕ) (q n : ℕ) : ℕ := F c ([] : List (Fin q)) n

/-- **Lists that depend on the whole past.** If `choices u` has `q` elements for every `u` shorter
than `n`, then at least as many words of length `n` obeying `choices` are good as there are good
words of length `n` over `q` letters. -/
theorem adaptive {q : ℕ} [NeZero q] (hc : MatchSeq c μ) (hT : TreeBound c (Fin q) α) (n : ℕ)
    (h : ∀ u : List α, u.length < n → (choices u).card = q) :
    wordCount c q n ≤ countFrom c choices [] n :=
  countFrom_ge (h := []) hT (good_of_length hc (by simp)) (e := fun _ => 0) (by simp) n
    (by simpa using h)

/-- The bound is attained by offering the same `q` letters every time. -/
theorem constant (c : ℕ → ℕ) (n : ℕ) (A : Finset α) :
    countFrom c (fun _ => A) [] n = wordCount c A.card n := by
  let e : ↥A ≃ Fin A.card := A.equivFin
  unfold countFrom wordCount F
  symm
  apply card_bij (fun v _ => v.map (fun b => (e.symm b).val))
  · intro v hv
    obtain ⟨h1, h2⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_continuations.mpr ⟨by simpa using h1, ?_⟩, ?_⟩
    · intro v₁ a v₂ h
      have : a ∈ v.map (fun b => (e.symm b).val) := by rw [h]; simp
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp this
      exact (e.symm b).property
    · rw [List.nil_append] at h2 ⊢
      exact (good_map (fun a _ b _ h => e.symm.injective (Subtype.ext h))).mpr h2
  · intro v _ v' _ h
    exact List.map_injective_iff.mpr (fun a b h => e.symm.injective (Subtype.ext h)) h
  · intro v hv
    obtain ⟨h1, h2⟩ := mem_filter.mp hv
    obtain ⟨h3, h4⟩ := mem_continuations.mp h1
    have h5 : ∀ a ∈ v, a ∈ A := by
      intro a ha
      obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
      exact h4 s a t rfl
    let w : List (Fin A.card) := v.attach.map fun a => e ⟨a.val, h5 a.val a.property⟩
    have hw : w.map (fun b => (e.symm b).val) = v := by
      simp only [w, List.map_map]
      conv_rhs => rw [← List.attach_map_subtype_val v]
      apply List.map_congr_left
      intro a _; simp
    refine ⟨w, mem_filter.mpr ⟨by simp [w, h3], ?_⟩, hw⟩
    rw [List.nil_append] at h2 ⊢
    rw [← hw] at h2
    exact (good_map (fun a _ b _ h => e.symm.injective (Subtype.ext h))).mp h2

end PowerFree
