module

public import PowerFree.Gap

@[expose] public section

/-!
# The potential at one vertex, and the first payer

`Pot c β k w` counts the good continuations by `k` letters of the last `q` different letters of
`w`, over an alphabet `β` of `q` letters. `vertex` bounds it by the sum over the children, minus
fees that satisfy `Pays`. `Dec` finds in a word `w` that ends in a power the last fresh letter of
its first period. `first_le` bounds the cost of all words that lead to the same fresh letter.
-/

namespace PowerFree

open Finset
open scoped Classical
open LargeLists (wordsOf mem_wordsOf Forced forced_agree suf suf_suffix suf_card suf_max suf_split
  suf_self suf_snoc_mem suf_snoc_fresh Fresh card_snoc exists_naming naming map_update
  naming_update exists_last_fresh)

variable {α : Type} {c : ℕ → ℕ} {μ : ℕ} {lam φ κ ω : ℝ}

/-! ## The potential -/

section Potential
variable (c) (β : Type) [Fintype β] [Inhabited β]

/-- The good continuations of the last `q` different letters of `w`. -/
noncomputable def Pot (k : ℕ) (w : List α) : ℕ :=
  F c ((suf (Fintype.card β) w).map (naming (β := β) w)) k

/-- The fee `f` at a fresh edge below `u` is covered: every old letter `b` is worse by at least
`f` than the new one, which takes the place of the oldest letter `o`. -/
def Pays (u : List α) (j : ℕ) (f : ℝ) : Prop :=
  ∀ (G : List α) (o : α), suf (Fintype.card β) u = G ++ o :: suf (Fintype.card β - 1) u →
    ∀ e : α → β, (∀ a ∈ suf (Fintype.card β) u, ∀ b ∈ suf (Fintype.card β) u, e a = e b → a = b) →
      ∀ b : β, (F c ((suf (Fintype.card β) u).map e ++ [b]) j : ℝ) + f ≤
        F c ((suf (Fintype.card β - 1) u).map e ++ [e o]) j

end Potential

variable {β : Type} [Fintype β] [Inhabited β]

theorem Pot_eq {w s : List α} (hs : suf (Fintype.card β) w = s) {e : α → β}
    (he : ∀ a ∈ s, ∀ b ∈ s, e a = e b → a = b) (k : ℕ) : Pot c β k w = F c (s.map e) k := by
  subst hs
  exact F_rename (exists_naming (β := β) (suf (Fintype.card β) w) (suf_card _ _)).choose_spec he k

theorem Pot_bad {w : List α} (h : ¬ Good c (suf (Fintype.card β) w)) (k : ℕ) :
    Pot c β k w = 0 := by
  apply F_bad
  rwa [good_map (e := naming (β := β) w)
    (exists_naming (β := β) (suf (Fintype.card β) w) (suf_card _ _)).choose_spec]

theorem Pot_le_W (hq : 1 ≤ Fintype.card β) {w : List α} (hw : w ≠ []) (k : ℕ) :
    Pot c β k w ≤ W c β k := by
  apply F_le_W
  obtain ⟨t, a, rfl⟩ : ∃ t a, w = t ++ [a] := ⟨_, _, (List.dropLast_append_getLast hw).symm⟩
  have := (suf_max (m := Fintype.card β) (s := [a]) (u := t ++ [a]) (List.suffix_append _ _)
    (by simpa using hq)).length_le
  intro h
  rw [List.map_eq_nil_iff] at h
  rw [h] at this
  simp at this

/-- **One vertex.** The children of a good vertex `u` have together at least its potential, even
after the fees are taken off. -/
theorem vertex (hold : OldLe c β) (hq : 1 ≤ Fintype.card β) {u : List α} (hu : Good c u)
    (C : Finset α) (hC : C.card = Fintype.card β) (j : ℕ) (fee : α → ℝ)
    (h0 : ∀ a, ¬ Fresh (Fintype.card β) u a → fee a ≤ 0)
    (h1 : ∀ a, Fresh (Fintype.card β) u a → Pays c β u j (fee a)) :
    (Pot c β (j+1) u : ℝ) ≤ ∑ a ∈ C, ((Pot c β j (u ++ [a]) : ℝ) - fee a) := by
  set q := Fintype.card β with hqdef
  set S := suf q u with hS
  obtain ⟨e, he⟩ := exists_naming (β := β) S (suf_card _ _)
  have hSg : Good c S := by
    obtain ⟨t, ht⟩ := suf_suffix q u
    rw [← ht] at hu
    exact hu.right
  rw [Pot_eq hS.symm he, F_succ, Nat.cast_sum]
  -- match the offered letters with the alphabet, common letters with themselves
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := ↥C) (t := (univ : Finset β))
    (by rw [Fintype.card_coe, hC, card_univ]) (s := univ.filter fun a : ↥C => a.val ∈ S)
    (f := fun a => e a.val) (subset_univ _) (by
      intro a ha b hb hab
      have ha' := (mem_filter.mp (mem_coe.mp ha)).2
      have hb' := (mem_filter.mp (mem_coe.mp hb)).2
      exact Subtype.ext (he _ ha' _ hb' hab))
  let φ : ↥C ≃ β := g.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x))
  have hφ : ∀ a : ↥C, a.val ∈ S → φ a = e a.val := fun a ha =>
    hg a (mem_filter.mpr ⟨mem_univ _, ha⟩)
  rw [← Equiv.sum_comp φ, ← sum_coe_sort C]
  apply sum_le_sum
  rintro ⟨a, haC⟩ _
  by_cases haS : a ∈ S
  · rw [hφ _ haS]
    have h2 := h0 a (fun h => h.2 haS)
    have h3 : suf q (u ++ [a]) = S ++ [a] := suf_snoc_mem haS
    have h4 : Pot c β j (u ++ [a]) = F c (S.map e ++ [e a]) j := by
      rw [Pot_eq h3 (e := e)]
      · simp
      · have : ∀ x ∈ S ++ [a], x ∈ S := by
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact h
          · rw [List.mem_singleton.mp h]; exact haS
        exact fun x hx y hy => he x (this x hx) y (this y hy)
    rw [h4]; simp only; linarith
  generalize φ ⟨a, haC⟩ = b
  simp only
  by_cases hcard : S.toFinset.card = q
  · -- a fresh letter
    have hf : Fresh q u a := ⟨hcard, haS⟩
    obtain ⟨G, o, k1, k2, k3, k4, k5⟩ := hf.split hq
    have hsub : ∀ x ∈ o :: suf (q-1) u, x ∈ S := fun x hx => by
      rw [hS, k1]; exact List.mem_append_right _ hx
    have h3 := suf_snoc_fresh hq hf
    have h4 : Pot c β j (u ++ [a]) = F c ((suf (q-1) u).map e ++ [e o]) j := by
      rw [Pot_eq h3 (naming_update k4 (e := e) (b := e o)
        (fun x hx y hy => he x (hsub x (by simp [hx])) y (hsub y (by simp [hy]))) ?_),
        map_update k4]
      intro h
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
      have := he x (hsub x (by simp [hx])) o (hsub o (by simp)) hxe
      exact k2 (this ▸ hx)
    rw [h4]
    have := h1 a hf G o k1 e he b
    linarith
  · -- fewer than `q` letters so far
    have h2 := h0 a (fun h => hcard h.1)
    have hcu : u.toFinset.card ≤ q := by
      by_contra hn
      obtain ⟨_, _, _, _, h⟩ := suf_split (m := q) (u := u) (by omega)
      exact hcard h
    have hSu : S = u := suf_self hcu
    have hlt : S.toFinset.card < q := lt_of_le_of_ne (suf_card _ _) hcard
    have h3 : suf q (u ++ [a]) = S ++ [a] := by
      rw [hSu]; apply suf_self
      rw [← hSu, card_snoc haS]; omega
    have key : (F c (S.map e ++ [b]) j : ℝ) ≤ Pot c β j (u ++ [a]) := by
      by_cases hb : b ∈ S.map e
      · obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ ∉ S.map e := by
          by_contra hn
          push Not at hn
          have h5 : (univ : Finset β) ⊆ S.toFinset.image e := by
            intro x _
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hn x)
            exact mem_image_of_mem _ (List.mem_toFinset.mpr hy)
          have := (card_le_card h5).trans card_image_le
          rw [card_univ] at this
          omega
        rw [Pot_eq h3 (naming_update haS he hb₀), map_update haS]
        exact_mod_cast hold _ _ _ ((good_map he).mpr hSg) hb₀ hb j
      · rw [Pot_eq h3 (naming_update haS he hb), map_update haS]
    linarith

omit [Inhabited β] in
/-- A fee is covered at a fresh edge if it is covered for the letters of the current word and for
the letter `o` that returns. -/
theorem pays_of_gaps (hq : 1 ≤ Fintype.card β) {u : List α} {a : α} (hu : Good c u)
    (hf : Fresh (Fintype.card β) u a) {j : ℕ} {f : ℝ}
    (hold : ∀ (S : List β) (y o : β), S.length = (suf (Fintype.card β - 1) u).length → Good c S →
      o ∉ S → y ∈ S → (F c (S ++ [y]) j : ℝ) + f ≤ F c (S ++ [o]) j)
    (hret : ∀ (e : α → β) (o : α), Good c ((suf (Fintype.card β - 1) u).map e) →
      e o ∉ (suf (Fintype.card β - 1) u).map e →
      ((suf (Fintype.card β - 1) u).map e).toFinset.card = Fintype.card β - 1 →
      (∀ x ∈ suf (Fintype.card β - 1) u, ∀ y ∈ suf (Fintype.card β - 1) u, e x = e y → x = y) →
      (F c (e o :: (suf (Fintype.card β - 1) u).map e ++ [e o]) j : ℝ) + f ≤
        F c ((suf (Fintype.card β - 1) u).map e ++ [e o]) j) :
    Pays c β u j f := by
  intro G o h1 e he b
  obtain ⟨G', o', h2, h3, h4, -, -⟩ := hf.split hq
  obtain ⟨-, h5⟩ := List.append_inj' (h1.symm.trans h2) (by simp)
  obtain rfl := (List.cons.inj h5).1
  set S := suf (Fintype.card β - 1) u with hS
  have hsub : ∀ x ∈ o :: S, x ∈ suf (Fintype.card β) u := fun x hx => by
    rw [h1]; exact List.mem_append_right _ hx
  have hinj : ∀ x ∈ S, ∀ y ∈ S, e x = e y → x = y := fun x hx y hy =>
    he x (hsub x (by simp [hx])) y (hsub y (by simp [hy]))
  have hSg : Good c S := by
    obtain ⟨t, ht⟩ := suf_suffix (Fintype.card β - 1) u
    rw [← ht] at hu
    exact hu.right
  have ho : e o ∉ S.map e := by
    intro h
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
    exact h3 (he x (hsub x (by simp [hx])) o (hsub o (by simp)) hxe ▸ hx)
  have hcard : (S.map e).toFinset.card = Fintype.card β - 1 := by
    rw [← h4, List.toFinset_map, card_image_of_injOn]
    intro x hx y hy
    exact hinj x (by simpa using hx) y (by simpa using hy)
  have hSg' : Good c (S.map e) := (good_map hinj).mpr hSg
  have := gap_all (G := G.map e) ho hcard
    (fun y hy => hold _ y _ (List.length_map _) hSg' ho hy) (hret e o hSg' ho hcard hinj) b
  rw [h1]
  simpa using this

/-- With the constants `Rates`, only the letter `o` that returns matters. -/
theorem pays_of_return (hc : MatchSeq c μ) (hl : Rates c β μ lam φ κ ω)
    (hq : 1 ≤ Fintype.card β) {u : List α} {a : α} (hu : Good c u)
    (hf : Fresh (Fintype.card β) u a) {j : ℕ} {f : ℝ}
    (hfee : FeeLe c β ω ((suf (Fintype.card β - 1) u).length + 1) j f)
    (hret : ∀ (e : α → β) (o : α), Good c ((suf (Fintype.card β - 1) u).map e) →
      e o ∉ (suf (Fintype.card β - 1) u).map e →
      ((suf (Fintype.card β - 1) u).map e).toFinset.card = Fintype.card β - 1 →
      (∀ x ∈ suf (Fintype.card β - 1) u, ∀ y ∈ suf (Fintype.card β - 1) u, e x = e y → x = y) →
      (F c (e o :: (suf (Fintype.card β - 1) u).map e ++ [e o]) j : ℝ) + f ≤
        F c ((suf (Fintype.card β - 1) u).map e ++ [e o]) j) :
    Pays c β u j f :=
  pays_of_gaps hq hu hf (fun _ _ _ hl' hS ho hy => gap_old hc hl hS ho hy (by rwa [hl'])) hret

/-! ## The first payer -/

/-- `w = u z Y R`, where `R` consists of the matched letters of a power of period `P`, and `z` is
the last fresh letter in the first period of this power. -/
structure Dec (c : ℕ → ℕ) (q : ℕ) (w u : List α) (z : α) (Y : List α) (P : ℕ) : Prop where
  eq : ∃ R : List α, w = u ++ z :: Y ++ R ∧ R.length = c P ∧ Forced (u ++ z :: Y) R P 0 (c P)
  fresh : Fresh q u z
  old : ∀ y ∈ Y, y ∈ suf (q-1) u ++ [z]
  len : (suf (q-1) u).length + 2 + Y.length ≤ P

theorem Dec.length {q P : ℕ} {w u Y : List α} {z : α} (h : Dec c q w u z Y P) :
    w.length = u.length + 1 + (Y.length + c P) := by
  obtain ⟨R, h1, h2, -⟩ := h.eq
  rw [h1]
  simp only [List.length_append, List.length_cons, h2]
  omega

theorem exists_dec (hc : MatchSeq c μ) {q : ℕ} (hq : 1 ≤ q) {w : List α} {a : α}
    (h1 : Good c w) (h2 : ¬ Good c (w ++ [a])) (h3 : Good c (suf q (w ++ [a]))) :
    ∃ u z Y P, Dec c q (w ++ [a]) u z Y P := by
  obtain ⟨s, P, hP⟩ := not_good h2
  have hl := hP.2.1
  have hP0 := hP.1
  have hcP := hc.lt hP0
  have hend : s + P + c P = (w ++ [a]).length := by
    by_contra hne
    rw [List.length_append, List.length_singleton] at hl hne
    exact h1 s P (hP.congr fun i hi => (List.getElem?_append_left (by omega)).symm)
  generalize w ++ [a] = v at *
  set X := (v.drop s).take P with hX
  have hXg : ∀ i < P, X[i]? = v[s+i]? := fun i hi => by
    rw [hX, List.getElem?_take_of_lt hi, List.getElem?_drop]
  have hXl : X.length = P := by
    rw [hX, List.length_take, List.length_drop]
    omega
  have hcard : q < X.toFinset.card := by
    by_contra hn
    -- every letter of the power occurs in its first period
    have h4 : ∀ i, s + i < v.length → ∃ i' < P, v[s+i]? = X[i']? := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        rcases Nat.lt_or_ge i P with h | h
        · exact ⟨i, h, (hXg i h).symm⟩
        · obtain ⟨i', h5, h6⟩ := ih (i-P) (by omega) (by omega)
          have h7 := hP.2.2 (i-P) (by omega)
          rw [show s + P + (i-P) = s + i by omega] at h7
          exact ⟨i', h5, h7.symm.trans h6⟩
    have h5 : (v.drop s).toFinset ⊆ X.toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
      rw [List.getElem?_drop] at hi
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hi
      obtain ⟨i', -, h6⟩ := h4 i hlt
      exact List.mem_iff_getElem?.mpr ⟨i', h6.symm.trans hi⟩
    obtain ⟨t, ht⟩ := suf_max (m := q) (List.drop_suffix s v)
      ((card_le_card h5).trans (by omega))
    rw [← ht] at h3
    refine h3.right 0 P (hP.congr fun i _ => ?_)
    rw [List.getElem?_drop, Nat.zero_add]
  obtain ⟨B, z, Y, hB, a1, a2, a3⟩ := exists_last_fresh hq (v.take s) X hcard
  have hBl : B.length + (Y.length + 1) = P := by
    rw [← hXl, hB, List.length_append, List.length_cons]
  have hhist : v.take s ++ B ++ z :: Y = v.take (s+P) := by
    rw [List.append_assoc, ← hB, hX, List.take_add]
  have hhl : (v.take s ++ B ++ z :: Y).length = s + P := by
    rw [hhist, List.length_take]
    omega
  refine ⟨v.take s ++ B, z, Y, P, ⟨v.drop (s+P), ?_, ?_, fun i _ hi => ?_⟩, a1, a2, by omega⟩
  · rw [hhist, List.take_append_drop]
  · rw [List.length_drop]
    omega
  · have h4 := hP.2.2 i hi
    rw [hhl, hhist, List.take_append_drop, List.getElem?_drop, ← h4]
    congr 1; omega

/-- A word is determined by its first payer, the letters `Y` and the period. -/
theorem Dec.unique {q q' P : ℕ} {w w' u Y : List α} {z : α} (h : Dec c q w u z Y P)
    (h' : Dec c q' w' u z Y P) : w = w' := by
  obtain ⟨R, a1, a2, a3⟩ := h.eq
  obtain ⟨R', b1, b2, b3⟩ := h'.eq
  have h3 := h.len
  have hR := forced_agree (by simp) (by omega) a3 b3 (by simp)
  rw [List.take_of_length_le a2.le, List.take_of_length_le b2.le] at hR
  rw [a1, b1, hR]

/-- Continuations left after a word `w` that ends in a power, in a tree of depth `n`. -/
noncomputable def cost (c : ℕ → ℕ) (β : Type) [Fintype β] [Inhabited β] (n : ℕ) (w : List α) : ℝ :=
  W c β (n - w.length)

theorem cost_nonneg (n : ℕ) (w : List α) : 0 ≤ cost c β n w := by unfold cost; positivity

omit [Fintype β] [Inhabited β] in
theorem map_inj_of_subset {Q l l' : List α} {e : α → β}
    (he : ∀ a ∈ Q, ∀ b ∈ Q, e a = e b → a = b) (h : ∀ a ∈ l, a ∈ Q) (h' : ∀ a ∈ l', a ∈ Q)
    (heq : l.map e = l'.map e) : l = l' := by
  induction l generalizing l' with
  | nil => simpa using heq.symm
  | cons a l ih =>
    cases l' with
    | nil => simp at heq
    | cons b l' =>
      simp only [List.map_cons, List.cons.injEq] at heq
      rw [he a (h a (by simp)) b (h' b (by simp)) heq.1,
        ih (fun x hx => h x (by simp [hx])) (fun x hx => h' x (by simp [hx])) heq.2]

/-- **The fee of the first payer.** All words that lead to the same fresh edge `u z` cost together
at most `crossing`, and less if their periods are at least `|S| + 2 + m`. -/
theorem first_le (hc : MatchSeq c μ) (hq : 1 ≤ Fintype.card β) (m : ℕ) {n : ℕ} {u : List α} {z : α}
    (Ω : Finset (List α)) (Y : List α → List α) (P : List α → ℕ)
    (h : ∀ w ∈ Ω, Dec c (Fintype.card β) w u z (Y w) (P w) ∧ w.length ≤ n ∧ Good c (z :: Y w) ∧
      (suf (Fintype.card β - 1) u).length + 2 + m ≤ P w) :
    ∑ w ∈ Ω, cost c β n w ≤
      ∑ x ∈ (crossingPairs c ((suf (Fintype.card β - 1) u).length + 1) (n - (u.length+1))).filter
          (fun x => m ≤ x.1 + x.2),
        (W c β x.2 : ℝ) * W c β (n - (u.length+1) -
          (x.2 + c ((suf (Fintype.card β - 1) u).length + 1 + 1 + x.1 + x.2))) := by
  set L := (suf (Fintype.card β - 1) u).length with hL
  set j := n - (u.length+1) with hj
  let key : List α → ℕ × ℕ := fun w => (P w - (L + 2 + (Y w).length), (Y w).length)
  have hPk : ∀ w ∈ Ω, L + 1 + 1 + (key w).1 + (key w).2 = P w := by
    intro w hw
    have := (h w hw).1.len
    simp only [key]
    omega
  have hmap : ∀ w ∈ Ω, key w ∈ (crossingPairs c (L+1) j).filter (fun x => m ≤ x.1 + x.2) := by
    intro w hw
    have h1 := (h w hw).1.length
    have h2 := (h w hw).2.1
    have h3 := hPk w hw
    have h4 := hc.lt (p := P w) (by omega)
    have h5 : (key w).2 = (Y w).length := rfl
    have h6 := (h w hw).2.2.2
    refine mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, ?_⟩, ?_⟩
    · omega
    · omega
    · rw [h3]; omega
    · omega
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum
  rintro ⟨d, r⟩ _
  have hcost : ∀ w ∈ Ω.filter (fun w => key w = (d, r)),
      cost c β n w = W c β (j - (r + c (L+1+1+d+r))) := by
    intro w hw
    obtain ⟨hw, hk⟩ := mem_filter.mp hw
    have h1 := (h w hw).1.length
    have h3 := hPk w hw
    have h5 : (Y w).length = r := congrArg Prod.snd hk
    rw [hk] at h3
    simp only at h3
    unfold cost
    rw [h3]
    congr 2
    omega
  rw [sum_congr rfl hcost, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  norm_cast
  obtain ⟨e, he⟩ := exists_naming (β := β) (suf (Fintype.card β - 1) u ++ [z]) (by
    have h1 := suf_card (Fintype.card β - 1) u
    have h2 : (suf (Fintype.card β - 1) u ++ [z]).toFinset.card ≤
        (suf (Fintype.card β - 1) u).toFinset.card + 1 := by
      rw [List.toFinset_append]; exact (card_union_le _ _).trans (by simp)
    omega)
  rw [← F_single (e z) r]
  apply card_le_card_of_injOn (fun w => (Y w).map e)
  · intro w hw
    obtain ⟨hw, hk⟩ := mem_filter.mp (mem_coe.mp hw)
    obtain ⟨h1, -, h2, -⟩ := h w hw
    simp only [mem_coe, mem_filter, mem_wordsOf, List.length_map]
    refine ⟨congrArg Prod.snd hk, ?_⟩
    rw [show [e z] ++ (Y w).map e = (z :: Y w).map e by simp, good_map]
    · exact h2
    · have h3 : ∀ a ∈ z :: Y w, a ∈ suf (Fintype.card β - 1) u ++ [z] := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · simp
        · exact h1.old a ha
      exact fun a ha b hb => he a (h3 a ha) b (h3 b hb)
  · intro w hw w' hw' heq
    obtain ⟨hw, hk⟩ := mem_filter.mp (mem_coe.mp hw)
    obtain ⟨hw', hk'⟩ := mem_filter.mp (mem_coe.mp hw')
    have h1 := (h w hw).1
    have h2 := (h w' hw').1
    have hY : Y w = Y w' :=
      map_inj_of_subset he h1.old h2.old heq
    have hP : P w = P w' := by
      rw [← hPk w hw, ← hPk w' hw', hk, hk']
    rw [← hY, ← hP] at h2
    exact h1.unique h2

end PowerFree
