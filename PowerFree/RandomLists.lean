module

public import PowerFree.RandomAverage

@[expose] public section

/-!
# Independent letters

For independent letters the averaging needs one list for each position only. If the average is the
least possible, and only equal lists attain the least number, then every letter is uniform on the
same list: `uniform_of_le`.
-/

namespace PowerFree.Random

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {n q : ℕ}

/-- The sum of the products of the weights `r i (w i)` over the words `w` with the property `G`. -/
noncomputable def weight (G : (Fin n → α) → Prop) [DecidablePred G] (r : Fin n → α → ℝ) : ℝ :=
  ∑ w with G w, ∏ i, r i (w i)

/-- Weights at most one with the sum `q`. -/
structure Weights (q : ℕ) (p : α → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ p a
  le_one : ∀ a, p a ≤ 1
  sum_eq : ∑ a, p a = q

/-- The weights of a list. -/
def ind (S : Finset α) (a : α) : ℝ := if a ∈ S then 1 else 0

omit [Fintype α] in
lemma ind_injective : Function.Injective (ind : Finset α → α → ℝ) := by
  intro S T h
  ext a
  have := congrFun h a
  by_cases h1 : a ∈ S <;> by_cases h2 : a ∈ T <;> simp_all [ind]

lemma weights_ind {S : Finset α} (hS : #S = q) : Weights q (ind S) := by
  refine ⟨fun a => ?_, fun a => ?_, by simp [ind, hS]⟩ <;> unfold ind <;> split_ifs <;> norm_num

/-- The weight of the words is linear in the weights at each position. -/
lemma weight_update (G : (Fin n → α) → Prop) [DecidablePred G] (r : Fin n → α → ℝ) (i : Fin n)
    (p : α → ℝ) : weight G (Function.update r i p) =
      ∑ a, p a * weight G (Function.update r i (ind {a})) := by
  have h (p : α → ℝ) (w : Fin n → α) : ∏ j, Function.update r i p j (w j) =
      p (w i) * ∏ j ∈ univ.erase i, r j (w j) := by
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  simp only [weight, h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  simp [ind, eq_comm]

lemma sum_ind_mul (S : Finset α) (x : α → ℝ) : ∑ a, ind S a * x a = ∑ a ∈ S, x a := by
  simp [ind]

/-- Some list gives at most the average. If no list gives less, then a letter whose weight is not
zero is in such a list, and one whose weight is not one is outside such a list. -/
lemma exists_list {p x : α → ℝ} (hq : 0 < q) (hp : Weights q p) :
    (∃ S : Finset α, #S = q ∧ ∑ a ∈ S, x a ≤ ∑ a, p a * x a) ∧
    ((∀ S : Finset α, #S = q → ∑ a, p a * x a ≤ ∑ a ∈ S, x a) → ∀ b,
      (0 < p b → ∃ S : Finset α, #S = q ∧ b ∈ S ∧ ∑ a ∈ S, x a ≤ ∑ a, p a * x a) ∧
      (p b < 1 → ∃ S : Finset α, #S = q ∧ b ∉ S ∧ ∑ a ∈ S, x a ≤ ∑ a, p a * x a)) := by
  have hc : q ≤ Fintype.card α := by
    have : (q : ℝ) ≤ Fintype.card α := by
      rw [← hp.sum_eq]
      simpa using sum_le_sum fun a (_ : a ∈ univ) => hp.le_one a
    exact_mod_cast this
  obtain ⟨S, hS, hmin⟩ := exists_min_image (powersetCard q univ) (fun S => ∑ a ∈ S, x a)
    (powersetCard_nonempty.mpr (by simpa using hc))
  have hcard := (mem_powersetCard.mp hS).2
  have swap : ∀ c ∈ S, ∀ b ∉ S, #(insert b (S.erase c)) = q ∧
      ∑ a ∈ insert b (S.erase c), x a = x b + ∑ a ∈ S, x a - x c := by
    intro c hc b hb
    have hb' : b ∉ S.erase c := fun h => hb (mem_of_mem_erase h)
    rw [card_insert_of_notMem hb', card_erase_of_mem hc, sum_insert hb', ← add_sum_erase S x hc]
    exact ⟨by omega, by ring⟩
  have hout : ∀ c ∈ S, ∀ b ∉ S, x c ≤ x b := by
    intro c hc b hb
    have h := hmin _ (mem_powersetCard.mpr ⟨subset_univ _, (swap c hc b hb).1⟩)
    rw [(swap c hc b hb).2] at h
    linarith
  have key (t : ℝ) : ∑ a, p a * x a - ∑ a ∈ S, x a = ∑ a, (p a - ind S a) * (x a - t) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, sum_ind_mul, ← sum_mul, hp.sum_eq,
      (weights_ind hcard).sum_eq]
    ring
  have hterm (t : ℝ) (h1 : ∀ a ∈ S, x a ≤ t) (h2 : ∀ a ∉ S, t ≤ x a) (a : α) :
      0 ≤ (p a - ind S a) * (x a - t) := by
    by_cases ha : a ∈ S
    · exact mul_nonneg_of_nonpos_of_nonpos (by simpa [ind, ha] using hp.le_one a)
        (by linarith [h1 a ha])
    · exact mul_nonneg (by simpa [ind, ha] using hp.nonneg a) (by linarith [h2 a ha])
  obtain ⟨c, hcS, hmax⟩ := exists_max_image S x (card_pos.mp (by omega))
  have hle : ∑ a ∈ S, x a ≤ ∑ a, p a * x a := by
    have := sum_nonneg fun a (_ : a ∈ univ) => hterm (x c) hmax (hout c hcS) a
    rw [← key] at this
    linarith
  refine ⟨⟨S, hcard, hle⟩, fun hall b => ?_⟩
  have heq := (hall S hcard).antisymm hle
  have hzero (t : ℝ) (h1 : ∀ a ∈ S, x a ≤ t) (h2 : ∀ a ∉ S, t ≤ x a) :
      (p b - ind S b) * (x b - t) = 0 := by
    have h := key t
    rw [heq, sub_self] at h
    exact (sum_eq_zero_iff_of_nonneg fun a _ => hterm t h1 h2 a).mp h.symm b (mem_univ b)
  constructor <;> intro hb
  · by_cases hbS : b ∈ S
    · exact ⟨S, hcard, hbS, hle⟩
    · have h := hzero (x c) hmax (hout c hcS)
      have hx : x b = x c := by
        rcases mul_eq_zero.mp h with h | h
        · simp [ind, hbS] at h; linarith
        · linarith
      refine ⟨_, (swap c hcS b hbS).1, mem_insert_self _ _, ?_⟩
      rw [(swap c hcS b hbS).2]
      linarith
  · by_cases hbS : b ∈ S
    · obtain ⟨d, hd⟩ : ∃ d, d ∉ S := by
        by_contra! h
        have h1 : ∑ a, p a < ∑ a : α, (1 : ℝ) :=
          sum_lt_sum (fun a _ => hp.le_one a) ⟨b, mem_univ b, hb⟩
        rw [hp.sum_eq, ← hcard, eq_univ_iff_forall.mpr h] at h1
        simp at h1
      obtain ⟨d, hd, hdmin⟩ := exists_min_image Sᶜ x ⟨d, mem_compl.mpr hd⟩
      rw [mem_compl] at hd
      have h := hzero (x d) (fun a ha => hout a ha d hd) fun a ha => hdmin a (mem_compl.mpr ha)
      have hx : x b = x d := by
        rcases mul_eq_zero.mp h with h | h
        · simp [ind, hbS] at h; linarith
        · linarith
      refine ⟨_, (swap b hbS d hd).1, ?_, ?_⟩
      · rw [mem_insert, mem_erase]
        rintro (rfl | h)
        · exact hd hbS
        · exact h.1 rfl
      · rw [(swap b hbS d hd).2]
        linarith
    · exact ⟨S, hcard, hbS, hle⟩

variable {G : (Fin n → α) → Prop} [DecidablePred G] {r : Fin n → α → ℝ}

/-- The weights at the positions in `J` can be replaced by lists, without a larger total. -/
lemma exists_lists (hq : 0 < q) (hr : ∀ i, Weights q (r i)) (J : Finset (Fin n)) :
    ∃ L : Fin n → Finset α, (∀ i ∈ J, #(L i) = q) ∧
      weight G (fun i => if i ∈ J then ind (L i) else r i) ≤ weight G r := by
  induction J using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
  | insert i J hi ih =>
    obtain ⟨L, hL, hle⟩ := ih
    set r' : Fin n → α → ℝ := fun j => if j ∈ J then ind (L j) else r j
    have hself : Function.update r' i (r i) = r' := by
      rw [Function.update_eq_self_iff]
      simp [r', hi]
    obtain ⟨S, hS, hx⟩ := (exists_list (x := fun a => weight G (Function.update r' i (ind {a})))
      hq (hr i)).1
    rw [← sum_ind_mul, ← weight_update, ← weight_update, hself] at hx
    refine ⟨Function.update L i S, fun j hj => ?_, le_of_eq_of_le ?_ (hx.trans hle)⟩
    · rcases eq_or_ne j i with rfl | hne
      · simpa using hS
      · rw [Function.update_of_ne hne]
        exact hL j (mem_of_mem_insert_of_ne hj hne)
    · congr 1
      ext j : 1
      rcases eq_or_ne j i with rfl | hne
      · simp
      · simp [hne, r']

/-- If the weights have at most the least total that lists have, and only equal lists attain it,
then all weights belong to one list. -/
theorem uniform_of_le (hq : 0 < q) (hn : 2 ≤ n) (hr : ∀ i, Weights q (r i)) {T : ℝ}
    (hT : ∀ L : Fin n → Finset α, (∀ i, #(L i) = q) → T ≤ weight G fun i => ind (L i))
    (heq : ∀ L : Fin n → Finset α, (∀ i, #(L i) = q) → weight G (fun i => ind (L i)) = T →
      ∀ i j, L i = L j) (h : weight G r ≤ T) :
    ∃ S : Finset α, #S = q ∧ ∀ i, r i = ind S := by
  have low : ∀ r' : Fin n → α → ℝ, (∀ i, Weights q (r' i)) → T ≤ weight G r' := by
    intro r' hr'
    obtain ⟨L, hL, hle⟩ := exists_lists (G := G) hq hr' univ
    simp only [mem_univ, ite_true] at hle
    exact (hT L fun i => hL i (mem_univ i)).trans hle
  -- no weight lies strictly between zero and one
  have h01 : ∀ i a, r i a = 0 ∨ r i a = 1 := by
    intro i b
    by_contra! hne
    obtain ⟨L, hL, hle⟩ := exists_lists (G := G) hq hr (univ.erase i)
    set r' : Fin n → α → ℝ := fun j => if j ∈ univ.erase i then ind (L j) else r j
    have hself : Function.update r' i (r i) = r' := by
      rw [Function.update_eq_self_iff]
      simp [r']
    have hlist (S : Finset α) : Function.update r' i (ind S) =
        fun j => ind (Function.update L i S j) := by
      ext j : 1
      rcases eq_or_ne j i with rfl | hne
      · simp
      · simp [hne, r']
    have hcard {S : Finset α} (hS : #S = q) (j : Fin n) : #(Function.update L i S j) = q := by
      rcases eq_or_ne j i with rfl | hne
      · simpa using hS
      · rw [Function.update_of_ne hne]
        exact hL j (by simp [hne])
    have hx := (exists_list (x := fun a => weight G (Function.update r' i (ind {a}))) hq (hr i)).2
    have e1 (S : Finset α) : ∑ a ∈ S, weight G (Function.update r' i (ind {a})) =
        weight G (Function.update r' i (ind S)) := by rw [weight_update, sum_ind_mul]
    simp only [e1, ← weight_update, hself] at hx
    have hall := hx (fun S hS => by
      rw [hlist]
      exact (hle.trans h).trans (hT _ (hcard hS))) b
    obtain ⟨S, hS, hbS, h1⟩ := hall.1 (lt_of_le_of_ne ((hr i).nonneg b) hne.1.symm)
    obtain ⟨S', hS', hbS', h2⟩ := hall.2 (lt_of_le_of_ne ((hr i).le_one b) hne.2)
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      exact exists_ne i
    have same {S : Finset α} (hS : #S = q)
        (h1 : weight G (Function.update r' i (ind S)) ≤ weight G r') : S = L j := by
      rw [hlist] at h1
      have := heq _ (hcard hS) ((h1.trans (hle.trans h)).antisymm (hT _ (hcard hS))) i j
      rwa [Function.update_self, Function.update_of_ne hj] at this
    exact hbS' (same hS' h2 ▸ same hS h1 ▸ hbS)
  -- so every weight belongs to a list
  let L : Fin n → Finset α := fun i => {a | r i a = 1}
  have hL : ∀ i, r i = ind (L i) := by
    intro i
    ext a
    rcases h01 i a with h | h <;> simp [ind, L, h]
  have hcard : ∀ i, #(L i) = q := by
    intro i
    have := (hr i).sum_eq
    rw [hL i] at this
    simpa [ind] using this
  have h' := heq L hcard (by
    simp only [← hL]
    exact h.antisymm (low r hr))
  have i0 : Fin n := ⟨0, by omega⟩
  exact ⟨L i0, hcard i0, fun i => by rw [hL i, h' i i0]⟩

end PowerFree.Random
