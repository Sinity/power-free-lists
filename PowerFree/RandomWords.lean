module

public import PowerFree.RandomLists
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-!
# Random words

`prob_ge`: if no letter ever has conditional probability above `1 / q`, a random word has a property
at least with the probability that belongs to the least number of paths in a tree with `q` letters
after every word. `prob_eq_iff`: equality for independent letters.
-/

namespace PowerFree.Random

open Finset MeasureTheory ProbabilityTheory

variable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {X : ℕ → Ω → α} {n q T : ℕ}

/-- The word formed by the first `n` letters. -/
def word (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : List α := List.ofFn fun i : Fin n => X i ω

omit [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma word_succ (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : word X (n + 1) ω = word X n ω ++ [X n ω] := by
  rw [word, List.ofFn_succ_last]
  rfl

omit [IsProbabilityMeasure μ] in
lemma measurableSet_word (hX : ∀ i < n, Measurable (X i)) (P : List α → Prop) :
    MeasurableSet {ω | P (word X n ω)} := by
  have h : Measurable fun ω => fun i : Fin n => X i ω := Measurable.of_eval fun i => hX i i.2
  exact h (Set.toFinite {w : Fin n → α | P (List.ofFn w)}).measurableSet

/-- **Random letters.** If at least `T` paths in every tree with `q` letters after each word have
the property `G`, and no letter has conditional probability above `1 / q`, then the random word has
the property `G` with probability at least `T / q ^ n`. -/
theorem prob_ge (hq : 0 < q) (hX : ∀ i < n, Measurable (X i))
    (hle : ∀ i < n, ∀ u, μ {ω | word X i ω = u} ≠ 0 → ∀ a,
      μ[{ω | X i ω = a} | {ω | word X i ω = u}] ≤ (q : ENNReal)⁻¹)
    (G : List α → Prop) (hT : ∀ choices : List α → Finset α,
      (∀ u, u.length < n → #(choices u) = q) → T ≤ Set.ncard {w ∈ paths choices n | G w}) :
    (T : ℝ) / q ^ n ≤ μ.real {ω | G (word X n ω)} := by
  classical
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let m : List α → ℝ := fun u => μ.real {ω | word X u.length ω = u}
  let e : List α → ℝ := fun u => μ.real {ω | word X u.length ω = u ∧ G (word X n ω)}
  have hmeas {i : ℕ} (hi : i ≤ n) (P : List α → Prop) : MeasurableSet {ω | P (word X i ω)} :=
    measurableSet_word (fun j hj => hX j (hj.trans_le hi)) P
  have hword (u : List α) (a : α) (ω : Ω) : word X (u ++ [a]).length ω = u ++ [a] ↔
      word X u.length ω = u ∧ X u.length ω = a := by
    rw [List.length_append, List.length_singleton, word_succ,
      List.append_eq_append_iff_of_size_eq_left]
    · simp
    · simp [word]
  -- the next letter splits an event
  have split {i : ℕ} (hi : i < n) (s : Set Ω) (hs : MeasurableSet s) :
      ∑ a, μ.real {ω | ω ∈ s ∧ X i ω = a} = μ.real s := by
    rw [← measureReal_biUnion_finset]
    · congr 1
      ext ω
      simp
    · intro a _ b _ hab
      exact Set.disjoint_left.mpr fun ω h1 h2 => hab (h1.2.symm.trans h2.2)
    · exact fun a _ => hs.inter (hX i hi (measurableSet_singleton a))
  have hm : ∀ u : List α, u.length < n → ∑ a, m (u ++ [a]) = m u := by
    intro u hu
    simp only [m, hword]
    exact split hu _ (hmeas hu.le (· = u))
  have he : ∀ u : List α, u.length < n → ∑ a, e (u ++ [a]) = e u := by
    intro u hu
    simp only [e, hword]
    refine Eq.trans ?_ (split hu _ ((hmeas hu.le (· = u)).inter (hmeas le_rfl G)))
    refine sum_congr rfl fun a _ => ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    tauto
  have hmle : ∀ u : List α, u.length < n → ∀ a, q * m (u ++ [a]) ≤ m u := by
    intro u hu a
    simp only [m, hword]
    by_cases h0 : μ {ω | word X u.length ω = u} = 0
    · have hsub : {ω | word X u.length ω = u ∧ X u.length ω = a} ⊆ {ω | word X u.length ω = u} :=
        fun ω h => h.1
      have : μ.real {ω | word X u.length ω = u ∧ X u.length ω = a} = 0 := by
        rw [measureReal_def, measure_mono_null hsub h0, ENNReal.toReal_zero]
      rw [this, mul_zero]
      exact measureReal_nonneg
    · have h := hle _ hu u h0 a
      rw [cond_apply (hmeas hu.le (· = u)), ENNReal.inv_mul_le_iff h0 (measure_ne_top _ _)] at h
      have h' := ENNReal.toReal_mono (by finiteness) h
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h'
      calc _ ≤ q * (m u * (q : ℝ)⁻¹) := mul_le_mul_of_nonneg_left h' hq'.le
        _ = m u := by field_simp
  have h1 : m [] = 1 := by simp [m, word]
  have he1 : e [] = μ.real {ω | G (word X n ω)} := by simp [e, word]
  rw [div_le_iff₀ (by positivity), mul_comm, ← he1]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h2 := hT (fun _ => ∅) (by simp)
    have h3 : {w ∈ paths (fun _ : List α => ∅) 0 | G w} ⊆ {w | w = [] ∧ G []} := by
      rintro w ⟨⟨h, -⟩, hw⟩
      obtain rfl := List.length_eq_zero_iff.mp h
      exact ⟨rfl, hw⟩
    by_cases hG : G []
    · have h4 : T ≤ 1 := h2.trans ((Set.ncard_le_ncard h3 (by simp [hG])).trans (by simp [hG]))
      have h5 : e [] = 1 := by simp [e, word, hG]
      rw [h5, pow_zero, one_mul]
      exact_mod_cast h4
    · have h4 : T ≤ 0 := h2.trans ((Set.ncard_le_ncard h3 (by simp [hG])).trans (by simp [hG]))
      rw [Nat.le_zero.mp h4]
      simp [e, word, hG]
  · have hc : q ≤ Fintype.card α := by
      have h : ∑ a, (q : ℝ) * m ([] ++ [a]) ≤ ∑ _a : α, m [] :=
        sum_le_sum fun a _ => hmle [] hn a
      rw [← mul_sum, hm [] hn, h1, mul_one, sum_const, nsmul_eq_mul, mul_one, card_univ] at h
      exact_mod_cast h
    obtain ⟨choices, h2, h3⟩ := exists_choices hq hc n G m e (fun _ => measureReal_nonneg) hm
      hmle he (fun u hu hG => by
        refine measureReal_mono fun ω (hω : word X u.length ω = u) => ⟨hω, ?_⟩
        rwa [← hu, hω]) fun _ => measureReal_nonneg
    rw [h1, one_mul] at h3
    exact le_trans (by exact_mod_cast hT choices fun u _ => h2 u) h3

/-- The number of words with the property `G` whose letters are in the lists. -/
noncomputable def listCount (G : List α → Prop) (L : Fin n → Finset α) : ℕ :=
  Set.ncard {w : Fin n → α | (∀ i, w i ∈ L i) ∧ G (List.ofFn w)}

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Words from lists, one for each position, as paths in a tree. -/
lemma listCount_eq (G : List α → Prop) (L : ℕ → Finset α) :
    listCount G (fun i : Fin n => L i) =
        Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ G w} ∧
      listCount G (fun i : Fin n => L i) = Set.ncard {w ∈ paths (fun u => L u.length) n | G w} := by
  have h1 : {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ G w} =
      List.ofFn '' {w : Fin n → α | (∀ i : Fin n, w i ∈ L i) ∧ G (List.ofFn w)} := by
    ext w
    constructor
    · rintro ⟨rfl, h2, h3⟩
      exact ⟨w.get, ⟨fun i => h2 i _ (by simp), by rwa [List.ofFn_get]⟩, List.ofFn_get w⟩
    · rintro ⟨w, ⟨h2, h3⟩, rfl⟩
      refine ⟨by simp, fun i a h => ?_, h3⟩
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
      simpa using h2 ⟨i, by simpa using hi⟩
  have h2 : {w ∈ paths (fun u => L u.length) n | G w} =
      {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ G w} := by
    ext w
    constructor
    · rintro ⟨⟨h2, h3⟩, h4⟩
      refine ⟨h2, fun i a hi => ?_, h4⟩
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
      have := h3 (w.take i) w[i] (w.drop (i + 1)) (by simp)
      simpa [hlt.le] using this
    · rintro ⟨h2, h3, h4⟩
      refine ⟨⟨h2, ?_⟩, h4⟩
      rintro u a v rfl
      exact h3 u.length a (by simp)
  have h3 : listCount G (fun i : Fin n => L i) =
      Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ G w} := by
    rw [h1, Set.ncard_image_of_injective _ List.ofFn_injective, listCount]
  exact ⟨h3, by rw [h2, h3]⟩

/-- **Equality for independent letters.** If the least number `T` of words from lists is attained by
equal lists only, then independent letters attain the least probability only if they are uniform on
one list. -/
theorem prob_eq_iff [DecidableEq α] (hq : 0 < q) (hn : 2 ≤ n) (hX : ∀ i < n, Measurable (X i))
    (hind : iIndepFun (fun i : Fin n => X i) μ)
    (hle : ∀ i < n, ∀ a, μ.real {ω | X i ω = a} ≤ 1 / q)
    (G : List α → Prop)
    (hT : ∀ choices : List α → Finset α,
      (∀ u, u.length < n → #(choices u) = q) → T ≤ Set.ncard {w ∈ paths choices n | G w})
    (heq : ∀ L : ℕ → Finset α, (∀ i < n, #(L i) = q) →
      (Set.ncard {w | w.length = n ∧ (∀ i a, w[i]? = some a → a ∈ L i) ∧ G w} = T ↔
        ∀ i < n, L i = L 0)) :
    μ.real {ω | G (word X n ω)} = T / q ^ n ↔ ∃ S : Finset α, #S = q ∧
      ∀ i < n, ∀ a, μ.real {ω | X i ω = a} = if a ∈ S then 1 / (q : ℝ) else 0 := by
  classical
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ext_list (L : Fin n → Finset α) : ∃ L' : ℕ → Finset α, L = fun i : Fin n => L' i :=
    ⟨fun i => if h : i < n then L ⟨i, h⟩ else ∅, by ext1 i; simp⟩
  have hT' : ∀ L : Fin n → Finset α, (∀ i, #(L i) = q) → T ≤ listCount G L := by
    intro L hL
    obtain ⟨L, rfl⟩ := ext_list L
    rw [(listCount_eq G L).2]
    exact hT _ fun u hu => hL ⟨_, hu⟩
  have heq' : ∀ L : Fin n → Finset α, (∀ i, #(L i) = q) →
      (listCount G L = T ↔ ∀ i j, L i = L j) := by
    intro L hL
    obtain ⟨L, rfl⟩ := ext_list L
    rw [(listCount_eq G L).1, heq L fun i hi => hL ⟨i, hi⟩]
    exact ⟨fun h i j => (h i i.2).trans (h j j.2).symm, fun h i hi => h ⟨i, hi⟩ ⟨0, by omega⟩⟩
  let r : Fin n → α → ℝ := fun i a => q * μ.real {ω | X i ω = a}
  have hmeas (i : Fin n) (a : α) : MeasurableSet {ω | X i ω = a} :=
    hX i i.2 (measurableSet_singleton a)
  have hr : ∀ i, Weights q (r i) := by
    refine fun i => ⟨fun a => mul_nonneg hq'.le measureReal_nonneg, fun a => ?_, ?_⟩
    · calc _ ≤ q * (1 / q : ℝ) := mul_le_mul_of_nonneg_left (hle i i.2 a) hq'.le
        _ = 1 := by field_simp
    · rw [← mul_sum, ← measureReal_biUnion_finset]
      · have : ⋃ a ∈ (univ : Finset α), {ω | X i ω = a} = Set.univ := by ext; simp
        rw [this, probReal_univ, mul_one]
      · intro a _ b _ hab
        exact Set.disjoint_left.mpr fun ω h1 h2 => hab (h1.symm.trans h2)
      · exact fun a _ => hmeas i a
  have hprob : weight (fun w => G (List.ofFn w)) r = q ^ n * μ.real {ω | G (word X n ω)} := by
    have h1 : {ω | G (word X n ω)} =
        ⋃ w ∈ (univ.filter fun w : Fin n → α => G (List.ofFn w)),
          ⋂ i : Fin n, {ω | X i ω = w i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_filter, mem_univ, true_and, Set.mem_iUnion, Set.mem_iInter,
        exists_prop]
      constructor
      · exact fun h => ⟨fun i => X i ω, h, fun i => rfl⟩
      · rintro ⟨w, h, hw⟩
        rwa [word, show (fun i : Fin n => X i ω) = w from funext hw]
    rw [h1, measureReal_biUnion_finset, weight, mul_sum]
    · refine sum_congr rfl fun w _ => ?_
      have h2 := hind.meas_iInter (s := fun i : Fin n => {ω | X i ω = w i})
        fun i => ⟨{w i}, measurableSet_singleton _, rfl⟩
      rw [measureReal_def, h2, ENNReal.toReal_prod, prod_mul_distrib, prod_const, card_univ,
        Fintype.card_fin]
      rfl
    · intro v _ w _ hvw
      refine Set.disjoint_left.mpr fun ω h1 h2 => hvw (funext fun i => ?_)
      exact (Set.mem_iInter.mp h1 i).symm.trans (Set.mem_iInter.mp h2 i)
    · exact fun w _ => MeasurableSet.iInter fun i => hmeas i (w i)
  have hcount (L : Fin n → Finset α) :
      weight (fun w => G (List.ofFn w)) (fun i => ind (L i)) = listCount G L := by
    have : {w : Fin n → α | (∀ i, w i ∈ L i) ∧ G (List.ofFn w)} =
        ((univ.filter fun w : Fin n → α => G (List.ofFn w)).filter fun w => ∀ i, w i ∈ L i) := by
      ext w
      simp [and_comm]
    rw [listCount, this, Set.ncard_coe_finset, card_filter, Nat.cast_sum, weight]
    refine sum_congr rfl fun w _ => ?_
    simp [ind, prod_ite_zero]
  have hiff : (∃ S : Finset α, #S = q ∧ ∀ i, r i = ind S) ↔ ∃ S : Finset α, #S = q ∧
      ∀ i < n, ∀ a, μ.real {ω | X i ω = a} = if a ∈ S then 1 / (q : ℝ) else 0 := by
    refine exists_congr fun S => and_congr_right fun _ => ⟨fun h i hi a => ?_, fun h i => ?_⟩
    · have := congrFun (h ⟨i, hi⟩) a
      simp only [r, ind] at this
      split_ifs at this ⊢
      · rw [eq_div_iff hq'.ne', mul_comm, this]
      · exact (mul_eq_zero.mp this).resolve_left hq'.ne'
    · ext a
      simp only [r, ind, h i i.2 a]
      split_ifs
      · field_simp
      · exact mul_zero _
  rw [← hiff, eq_div_iff (by positivity), mul_comm, ← hprob]
  constructor
  · intro h
    refine uniform_of_le hq hn hr (fun L hL => ?_) (fun L hL h' => ?_) h.le
    · rw [hcount]
      exact_mod_cast hT' L hL
    · rw [hcount] at h'
      exact (heq' L hL).mp (by exact_mod_cast h')
  · rintro ⟨S, hS, h⟩
    rw [funext h, hcount, (heq' (fun _ => S) fun _ => hS).mpr fun _ _ => rfl]

end PowerFree.Random
