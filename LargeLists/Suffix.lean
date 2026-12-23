module

public import LargeLists.Words

@[expose] public section

/-!
# The last different letters of a word

`suf m u` is the longest suffix of `u` with at most `m` different letters. A letter is `Fresh` if it
is not among the last `q` different letters.
-/

namespace LargeLists

open Finset
open scoped Classical

variable {α : Type}

/-- The longest suffix with at most `m` different letters. -/
noncomputable def suf (m : ℕ) : List α → List α
  | [] => []
  | a :: l => if (a :: l).toFinset.card ≤ m then a :: l else suf m l

theorem suf_suffix (m : ℕ) (u : List α) : suf m u <:+ u := by
  induction u with
  | nil => simp [suf]
  | cons a l ih =>
    unfold suf
    split
    · exact List.suffix_refl _
    · exact ih.trans (List.suffix_cons a l)

theorem suf_card (m : ℕ) (u : List α) : (suf m u).toFinset.card ≤ m := by
  induction u with
  | nil => simp [suf]
  | cons a l ih =>
    unfold suf
    split
    · assumption
    · exact ih

theorem suf_max {m : ℕ} {s u : List α} (h : s <:+ u) (hc : s.toFinset.card ≤ m) :
    s <:+ suf m u := by
  induction u with
  | nil => simpa [suf] using h
  | cons a l ih =>
    unfold suf
    split
    · exact h
    · rcases List.suffix_cons_iff.mp h with h1 | h1
      · subst h1; contradiction
      · exact ih h1

theorem suffix_antisymm {s t : List α} (h : s <:+ t) (h' : t <:+ s) : s = t :=
  h.eq_of_length (le_antisymm h.length_le h'.length_le)

theorem suf_self {m : ℕ} {u : List α} (h : u.toFinset.card ≤ m) : suf m u = u :=
  suffix_antisymm (suf_suffix m u) (suf_max (List.suffix_refl u) h)

theorem card_mono {s t : List α} (h : s <:+ t) : s.toFinset.card ≤ t.toFinset.card := by
  apply card_le_card
  intro a ha
  rw [List.mem_toFinset] at ha ⊢
  exact h.subset ha

theorem suf_unique {m : ℕ} {s u : List α} (h : s <:+ u) (hc : s.toFinset.card ≤ m)
    (hb : ∀ b, b :: s <:+ u → m < (b :: s).toFinset.card) : suf m u = s := by
  obtain ⟨c, hc'⟩ := suf_max h hc
  rcases List.eq_nil_or_concat c with rfl | ⟨c', b, rfl⟩
  · simpa using hc'.symm
  · exfalso
    have h1 : b :: s <:+ suf m u := ⟨c', by rw [← hc']; simp⟩
    have h2 := hb b (h1.trans (suf_suffix m u))
    have := card_mono h1
    have := suf_card m u
    omega

theorem suf_suf {m n : ℕ} (h : m ≤ n) (u : List α) : suf m (suf n u) = suf m u := by
  apply suffix_antisymm
  · exact suf_max ((suf_suffix _ _).trans (suf_suffix _ _)) (suf_card _ _)
  · exact suf_max (suf_max (suf_suffix _ _) ((suf_card _ _).trans h)) (suf_card _ _)

/-- The letter in front of `suf m u` is the letter whose last occurrence is oldest. -/
theorem suf_split {m : ℕ} {u : List α} (h : m < u.toFinset.card) :
    ∃ G o, u = G ++ o :: suf m u ∧ o ∉ suf m u ∧ (suf m u).toFinset.card = m := by
  obtain ⟨c, hc⟩ := suf_suffix m u
  rcases List.eq_nil_or_concat c with rfl | ⟨G, o, rfl⟩
  · exfalso
    have := suf_card m u
    rw [List.nil_append] at hc
    rw [hc] at this; omega
  have h1 : u = G ++ o :: suf m u := by conv_lhs => rw [← hc]
                                        simp
  have h2 : m < (o :: suf m u).toFinset.card := by
    by_contra hn
    have := (suf_max (m := m) (s := o :: suf m u) (u := u) ⟨G, h1.symm⟩ (by omega)).length_le
    simp at this
  have h3 := suf_card m u
  refine ⟨G, o, h1, ?_, ?_⟩
  · intro ho
    rw [List.toFinset_cons, insert_eq_of_mem (List.mem_toFinset.mpr ho)] at h2
    omega
  · rw [List.toFinset_cons] at h2
    have := card_insert_le o (suf m u).toFinset
    omega

theorem snoc_suffix {s u : List α} {c : α} : s ++ [c] <:+ u ++ [c] ↔ s <:+ u := by
  constructor
  · rintro ⟨t, ht⟩
    rw [← List.append_assoc] at ht
    exact ⟨t, List.append_cancel_right ht⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp⟩

theorem suf_snoc_mem {m : ℕ} {u : List α} {c : α} (h : c ∈ suf m u) :
    suf m (u ++ [c]) = suf m u ++ [c] := by
  have h1 : ∀ s : List α, c ∈ s → (s ++ [c]).toFinset = s.toFinset := by
    intro s hs; ext a; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
    constructor
    · rintro (h | rfl) <;> assumption
    · exact Or.inl
  apply suf_unique (snoc_suffix.mpr (suf_suffix m u))
  · rw [h1 _ h]; exact suf_card m u
  · intro b hb
    rw [← List.cons_append] at hb ⊢
    rw [h1 _ (List.mem_cons_of_mem _ h)]
    by_contra hn
    have := (suf_max (m := m) (snoc_suffix.mp hb) (by omega)).length_le
    simp at this

/-- `z` is a new letter after `u`: the last `q` distinct letters of `u` exist and exclude `z`. -/
def Fresh (q : ℕ) (u : List α) (z : α) : Prop :=
  (suf q u).toFinset.card = q ∧ z ∉ suf q u

theorem card_snoc {s : List α} {z : α} (h : z ∉ s) :
    (s ++ [z]).toFinset.card = s.toFinset.card + 1 := by
  have : (s ++ [z]).toFinset = insert z s.toFinset := by ext a; simp
  rw [this, card_insert_of_notMem (by simpa using h)]

theorem Fresh.lt_card {q : ℕ} {u : List α} {z : α} (h : Fresh q u z) :
    q < (u ++ [z]).toFinset.card := by
  have h1 := card_snoc h.2
  have h2 := card_mono (snoc_suffix.mpr (suf_suffix q u) : suf q u ++ [z] <:+ u ++ [z])
  have := h.1
  omega

theorem Fresh.split {q : ℕ} {u : List α} {z : α} (hq : 1 ≤ q) (h : Fresh q u z) :
    ∃ G o, suf q u = G ++ o :: suf (q-1) u ∧ o ∉ suf (q-1) u ∧ (suf (q-1) u).toFinset.card = q-1 ∧
      z ∉ suf (q-1) u ∧ z ≠ o := by
  obtain ⟨G, o, h1, h2, h3⟩ := suf_split (m := q-1) (u := suf q u) (by have := h.1; omega)
  rw [suf_suf (by omega)] at h1 h2 h3
  have h4 := h.2
  rw [h1] at h4
  simp only [List.mem_append, List.mem_cons, not_or] at h4
  exact ⟨G, o, h1, h2, h3, h4.2.2, h4.2.1⟩

theorem suf_snoc_fresh {q : ℕ} {u : List α} {z : α} (hq : 1 ≤ q) (h : Fresh q u z) :
    suf q (u ++ [z]) = suf (q-1) u ++ [z] := by
  obtain ⟨G, o, h1, h2, h3, h4, h5⟩ := h.split hq
  apply suf_unique (snoc_suffix.mpr (suf_suffix _ u))
  · rw [card_snoc h4]; omega
  · intro b hb
    rw [← List.cons_append] at hb ⊢
    have hb' := snoc_suffix.mp hb
    have h6 : (b :: suf (q-1) u).toFinset.card ≤ q := by
      rw [List.toFinset_cons]; have := card_insert_le b (suf (q-1) u).toFinset; omega
    have h7 : q - 1 < (b :: suf (q-1) u).toFinset.card := by
      by_contra hn
      have := (suf_max (m := q-1) hb' (by omega)).length_le
      simp at this
    have h8 : z ∉ b :: suf (q-1) u := fun hz => h.2 ((suf_max hb' h6).subset hz)
    rw [card_snoc h8]; omega

theorem suf_run {q : ℕ} {u : List α} {z : α} (hq : 1 ≤ q) (h : Fresh q u z) (Y : List α)
    (hY : ∀ y ∈ Y, y ∈ suf (q-1) u ++ [z]) : suf q (u ++ z :: Y) = suf (q-1) u ++ z :: Y := by
  induction Y using List.reverseRecOn with
  | nil => exact suf_snoc_fresh hq h
  | append_singleton Y c ih =>
    have ih := ih (fun y hy => hY y (by simp [hy]))
    have hc := hY c (by simp)
    have : c ∈ suf q (u ++ z :: Y) := by
      rw [ih]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      tauto
    have := suf_snoc_mem this
    rw [ih] at this
    simpa using this

theorem run_letters {q : ℕ} {u : List α} {z : α} (hq : 1 ≤ q) (h : Fresh q u z) (Y : List α)
    (hY : ∀ y ∈ Y, y ∈ suf (q-1) u ++ [z]) {c : α} (hc : c ∉ suf (q-1) u ++ [z]) :
    Fresh q (u ++ z :: Y) c := by
  obtain ⟨G, o, h1, h2, h3, h4, h5⟩ := h.split hq
  have h6 : (suf (q-1) u ++ z :: Y).toFinset = (suf (q-1) u ++ [z]).toFinset := by
    ext a
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr h
      · simpa using hY a h
    · tauto
  unfold Fresh
  rw [suf_run hq h Y hY]
  constructor
  · rw [h6, card_snoc h4]; omega
  · rw [← List.mem_toFinset, h6, List.mem_toFinset]; exact hc

/-- The last fresh letter of a history is determined. -/
theorem run_unique {q : ℕ} (hq : 1 ≤ q) {u u' E E' : List α} {z z' : α} (h : Fresh q u z)
    (hE : ∀ y ∈ E, y ∈ suf (q-1) u ++ [z]) (h' : Fresh q u' z')
    (he : u ++ z :: E = u' ++ z' :: E') : E.length ≤ E'.length := by
  by_contra hlt
  have h1 := congrArg List.length he
  simp only [List.length_append, List.length_cons] at h1
  have h2 : u ++ [z] <+: u' := by
    apply List.prefix_of_prefix_length_le (l₃ := u' ++ z' :: E')
    · rw [← he]; exact ⟨E, by simp⟩
    · exact List.prefix_append _ _
    · simp; omega
  obtain ⟨A, rfl⟩ := h2
  have h3 : E = A ++ z' :: E' := by
    have : u ++ z :: E = u ++ z :: (A ++ z' :: E') := by rw [he]; simp
    exact (List.cons.inj (List.append_cancel_left this)).2
  have h4 := suf_run hq h A (fun y hy => hE y (by rw [h3]; simp [hy]))
  apply h'.2
  rw [show u ++ [z] ++ A = u ++ z :: A by simp, h4]
  have := hE z' (by rw [h3]; simp)
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
  tauto

theorem exists_last_fresh {q : ℕ} (hq : 1 ≤ q) (p X : List α) (hX : q < X.toFinset.card) :
    ∃ B z Y, X = B ++ z :: Y ∧ Fresh q (p ++ B) z ∧
      (∀ y ∈ Y, y ∈ suf (q-1) (p ++ B) ++ [z]) ∧ (suf (q-1) (p ++ B)).length + 1 ≤ B.length := by
  induction X using List.reverseRecOn with
  | nil => simp at hX
  | append_singleton X c ih =>
    have hXc : (X ++ [c]).toFinset.card ≤ X.toFinset.card + 1 := by
      have : (X ++ [c]).toFinset = insert c X.toFinset := by ext a; simp
      rw [this]; exact card_insert_le _ _
    have hlen : (suf (q-1) (p ++ X)).length + 1 ≤ X.length := by
      by_contra hn
      have h1 : X <:+ suf (q-1) (p ++ X) :=
        List.suffix_of_suffix_length_le (List.suffix_append p X) (suf_suffix _ _) (by omega)
      have := card_mono h1
      have := suf_card (q-1) (p ++ X)
      omega
    by_cases h : q < X.toFinset.card
    · obtain ⟨B, z, Y, rfl, h1, h2, h3⟩ := ih h
      by_cases hc : c ∈ suf (q-1) (p ++ B) ++ [z]
      · refine ⟨B, z, Y ++ [c], by simp, h1, ?_, h3⟩
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact h2 y hy
        · rw [List.mem_singleton.mp hy]; exact hc
      · refine ⟨B ++ z :: Y, c, [], rfl, ?_, by simp, hlen⟩
        have := run_letters hq h1 Y h2 hc
        rwa [List.append_assoc] at this
    · refine ⟨X, c, [], rfl, ?_, by simp, hlen⟩
      have hc : c ∉ X := by
        intro hc
        have : (X ++ [c]).toFinset = X.toFinset := by
          ext a; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
          exact ⟨fun h => h.elim id (fun h => h ▸ hc), Or.inl⟩
        rw [this] at hX; omega
      have hs := suf_max (List.suffix_append p X) (show X.toFinset.card ≤ q by omega)
      have h1 := suf_card q (p ++ X)
      have h2 : X.toFinset = (suf q (p ++ X)).toFinset := by
        apply eq_of_subset_of_card_le
        · intro a ha; rw [List.mem_toFinset] at ha ⊢; exact hs.subset ha
        · omega
      exact ⟨by rw [← h2]; omega, by rw [← List.mem_toFinset, ← h2, List.mem_toFinset]; exact hc⟩

/-- The first letter outside a set `Q`, in a word that has one after `|B|` letters. -/
theorem first_out (Q : List α) (B S : List α) (o : α) (ho : o ∉ Q) :
    ∃ Z x R, B ++ o :: S = Z ++ x :: R ∧ (∀ a ∈ Z, a ∈ Q) ∧ x ∉ Q ∧ Z.length ≤ B.length := by
  induction B with
  | nil => exact ⟨[], o, S, rfl, by simp, ho, le_rfl⟩
  | cons b B ih =>
    by_cases hb : b ∈ Q
    · obtain ⟨Z, x, R, h1, h2, h3, h4⟩ := ih
      refine ⟨b :: Z, x, R, by simp [h1], ?_, h3, by simpa using h4⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hb
      · exact h2 a ha
    · exact ⟨[], b, B ++ o :: S, rfl, by simp, hb, by simp⟩

/-! ## Naming the last letters -/

variable {β : Type}

theorem naming_update {l : List α} {c : α} (hc : c ∉ l) {e : α → β} {b : β}
    (he : ∀ a ∈ l, ∀ a' ∈ l, e a = e a' → a = a') (hb : b ∉ l.map e) :
    ∀ a ∈ l ++ [c], ∀ a' ∈ l ++ [c],
      Function.update e c b a = Function.update e c b a' → a = a' := by
  have h1 : ∀ a ∈ l, Function.update e c b a = e a := fun a ha =>
    Function.update_of_ne (by rintro rfl; exact hc ha) _ _
  have h2 : ∀ a ∈ l, e a ≠ b := fun a ha h => hb (h ▸ List.mem_map_of_mem ha)
  intro a ha a' ha' h
  rw [List.mem_append, List.mem_singleton] at ha ha'
  rcases ha with ha | rfl <;> rcases ha' with ha' | rfl
  · rw [h1 a ha, h1 a' ha'] at h; exact he a ha a' ha' h
  · rw [h1 a ha, Function.update_self] at h; exact absurd h (h2 a ha)
  · rw [h1 a' ha', Function.update_self] at h; exact absurd h.symm (h2 a' ha')
  · rfl

variable [Fintype β] [Inhabited β]

/-- An injective naming of the last different letters of `w` by letters of `β`. -/
noncomputable def naming (w : List α) : α → β :=
  (exists_naming (β := β) (suf (Fintype.card β) w) (suf_card _ _)).choose

end LargeLists
