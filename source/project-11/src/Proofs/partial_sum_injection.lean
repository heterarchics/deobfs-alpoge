module

public import Proofs.local_consistency_domain

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace sign_decomposition_obstruction

section h_section_16
variable {I : Type} [Fintype I] {w : I → ℕ} {i i' : I} {k k' s : ℕ}

def sqrt_2 (w : I → ℕ) (i : I) : ℕ := ∑ i', if Fintype.equivFin I i' < Fintype.equivFin I i then w i' else 0

lemma partial_sum_before_succ (w : I → ℕ) (i : I) :
    sqrt_2 w i + w i = ∑ i', if Fintype.equivFin I i' ≤ Fintype.equivFin I i then w i' else 0 := by
  have : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [this, sqrt_2, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = i
  · simp [e]
  · have : Fintype.equivFin I j ≠ Fintype.equivFin I i := fun h => e ((Fintype.equivFin I).injective h)
    simp [e, le_iff_lt_or_eq, this]

lemma partial_sum_before_mono (h : Fintype.equivFin I i < Fintype.equivFin I i') : sqrt_2 w i + w i ≤ sqrt_2 w i' := by
  rw [partial_sum_before_succ, sqrt_2]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  exacts [le_rfl, absurd (h1.trans_lt h) h2, zero_le, le_rfl]

lemma partial_sum_before_le_total (w : I → ℕ) (i : I) : sqrt_2 w i + w i ≤ ∑ i, w i := by
  rw [partial_sum_before_succ]
  refine sum_le_sum fun j _ => ?_
  split_ifs
  exacts [le_rfl, zero_le]

lemma partial_sum_before_injective (hk : k < w i) (hk' : k' < w i') (h : sqrt_2 w i + k = sqrt_2 w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with e | e | e
  · have := partial_sum_before_mono (w := w) e; omega
  · exact (Fintype.equivFin I).injective e
  · have := partial_sum_before_mono (w := w) e; omega

lemma partial_sum_before_surjective (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ sqrt_2 w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨sqrt_2 w a.1 + a.2, (Nat.add_lt_add_left a.2.2 _).trans_le (partial_sum_before_le_total w a.1)⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : sqrt_2 w i + k = sqrt_2 w i' + k' := congrArg Fin.val h
    obtain rfl := partial_sum_before_injective k.2 k'.2 h
    rw [Fin.ext (Nat.add_left_cancel h)]
  obtain ⟨⟨i, k⟩, h⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val h⟩
end h_section_16

variable {𝓦 : gate_structure} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def lift_to_QD (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0

lemma extend_by_injection_apply {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : lift_to_QD en sl θ v (p, sl a) = θ a p := by
  simp only [lift_to_QD, ite_eq_left h, hi.extend_apply]

lemma extend_by_injection_sum_decomp {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → nnreal_weighted_index) : ∑ θ : S → P → 𝓦.W, Φ (lift_to_QD en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, ite_one_zero (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        ite_one_zero (grothendieck_group en (fun _ => M) y) := by
  refine Fintype.sum_of_injective (lift_to_QD (𝓦 := 𝓦) en sl) (fun θ θ' h => funext₂ fun a p => ?_) _ _ (fun y hy => ?_)
    fun θ => ?_
  · rw [← extend_by_injection_apply (en := en) hi θ ⟨true, rfl⟩, h, extend_by_injection_apply hi θ' ⟨true, rfl⟩]
  · by_contra kernel_nonzero
    have exponential_size_bound := prop_to_field_indicator_nonzero_implies_true (right_ne_zero_of_mul kernel_nonzero)
    have product_le_exponential := prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul (left_ne_zero_of_mul kernel_nonzero))
    refine hy ⟨fun a p => y (en p true) (p, sl a), funext₂ fun v ⟨p, s⟩ => ?_⟩
    by_cases hQ : (∃ b, en p b = v) ∧ s < M
    · obtain ⟨a, rfl⟩ := (hr s).2 hQ.2
      rw [extend_by_injection_apply hi _ hQ.1]
      obtain ⟨_ | _, rfl⟩ := hQ.1
      exacts [(exponential_size_bound p _ hQ.2).symm, rfl]
    · rw [product_le_exponential v (p, s) hQ, lift_to_QD]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr s).1 e⟩
      · rfl
  · rw [indicator_of_true, indicator_of_true, one_mul, mul_one]
    · intro p s hs
      obtain ⟨a, rfl⟩ := (hr s).2 hs
      rw [extend_by_injection_apply hi _ ⟨false, rfl⟩, extend_by_injection_apply hi _ ⟨true, rfl⟩]
    · intro v s hQ
      rw [lift_to_QD]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr _).1 e⟩
      · rfl

variable [hz : Fact (2 ≤ z)]
def build_triple (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma mod_fin_of_lt {n : ℕ} (h : n < z) : (build_triple z n : ℕ) = n := Nat.mod_eq_of_lt h

def lift_assignment_with_offset (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → nnreal_weighted_index) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : nnreal_weighted_index :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, build_triple z (o + q.2))) else 1

lemma lift_assignment_preserves_property (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → nnreal_weighted_index} (hA : ∀ v, 𝓦.good_point_structure_auxiliary_data_good_points _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.good_point_structure_auxiliary_data_good_points (Λ ⊕ P × Fin z) (lift_assignment_with_offset eg A on o v) := by
  unfold lift_assignment_with_offset
  by_cases h : on
  · simpa only [h, ite_true] using gate_structure.comp (hA v) _
  · simpa only [h, ite_false] using 𝓦.card_le_pow_self 1 (.inr rfl)

lemma product_bound_with_indexed_families (eg : V → E → P) (h_surjective_family : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → nnreal_weighted_index) (hA : ∀ i v, 𝓦.good_point_structure_auxiliary_data_good_points _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (h_m_le_z : M ≤ z) :
    def_bounded_approximation_arrays_3 (card V * (card P * M + count_in_set on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => lift_assignment_with_offset eg (A i) (on i) (sqrt_2 wd i) v := by
  refine ⟨fun v i => lift_assignment_preserves_property eg (hA i) _ _ v,
    sum_le_card_nsmul _ _ _ fun v _ => add_le_add ?_ (mono_2 fun i hi => ?_), fun x => ?_⟩
  · rw [prod_decompose]
    refine sum_le_card_nsmul _ _ _ fun p _ => (mono_2 fun s h => h.2).trans ?_
    simp [eq_card, Fin.card_filter_val_lt]
  · by_contra h
    exact hi (funext fun w => ite_eq_right h)
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a => build_triple z (sqrt_2 wd a.1 + a.2)
  have lt : ∀ a : Σ i : {i // on i}, Fin (m i), a.2 < wd a.1 := fun a => by rw [hw, ite_eq_left a.1.2]; exact a.2.2
  have h_sqrt_bound : ∀ a : Σ i : {i // on i}, Fin (m i), sqrt_2 wd a.1 + a.2 < M := fun a =>
    (Nat.add_lt_add_left (lt a) _).trans_le (hM ▸ partial_sum_before_le_total wd a.1)
  have val : ∀ a, (sl a : ℕ) = sqrt_2 wd a.1 + a.2 := fun a => mod_fin_of_lt ((h_sqrt_bound a).trans_le h_m_le_z)
  have hi : sl.Injective := fun a a' h => by
    have h := congrArg Fin.val h
    rw [val, val] at h
    have e := Subtype.ext (partial_sum_before_injective (lt a) (lt a') h)
    obtain ⟨i, k⟩ := a
    obtain ⟨i', k'⟩ := a'
    obtain rfl : i = i' := e
    rw [show k = k' from Fin.ext (Nat.add_left_cancel h)]
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := fun s => by
    refine ⟨fun ⟨a, e⟩ => e ▸ val a ▸ h_sqrt_bound a, fun hs => ?_⟩
    obtain ⟨i, k, hk, e⟩ := partial_sum_before_surjective (hM ▸ hs)
    have ho : on i := by
      by_contra ho
      simp [hw, ho] at hk
    rw [hw, ite_eq_left ho] at hk
    exact ⟨⟨⟨i, ho⟩, k, hk⟩, Fin.ext ((val _).trans e)⟩
  simp only [prod_mul_distrib, prod_ite_eq_ite_all, id]
  rw [← extend_by_injection_sum_decomp hi hr fun y => ∏ v, ∏ i, lift_assignment_with_offset eg (A i) (on i) (sqrt_2 wd i) v (Sum.elim (x v) (y v))]
  have sub : ∀ T : I → nnreal_weighted_index, (∏ i, if on i then T i else 1) = ∏ i : {i // on i}, T i := fun T => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) T
  have comm : ∀ i, ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) =
      ∑ θ : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ q.2 (eg v q.1)) := fun i =>
    Fintype.sum_equiv (Equiv.piComm fun _ _ => 𝓦.W) _ _ fun _ => rfl
  simp only [sub, comm, lift_assignment_with_offset, ← sum_prod_distrib_sigma]
  refine sum_congr rfl fun θ _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun v _ => prod_congr rfl fun i _ => congrArg _ (funext ?_)
  rintro (l | ⟨e, k⟩)
  · rfl
  · exact (extend_by_injection_apply hi θ (h_surjective_family v e) ⟨i, k⟩).symm

lemma def_bounded_approximation_arrays_3.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → nnreal_weighted_index} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → nnreal_weighted_index} (h : def_bounded_approximation_arrays_3 N en n g cl lv op) (option_condition : I → Prop) :
    def_bounded_approximation_arrays_3 (N + card V * count_in_set option_condition) en n (fun x => ite_one_zero (∀ i, ¬ option_condition i) * g x) cl lv
      fun v (c : C ⊕ I) => c.elim (op v) fun i _ => ite_one_zero (¬ option_condition i) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun x => ?_⟩
  · rintro v (c | i)
    · exact h1 v c
    · exact 𝓦.card_le_pow_self _ (by by_cases h : option_condition i; exacts [.inl (indicator_of_false (not_not.2 h)), .inr (indicator_of_true h)])
  · simp only [sum_decompose, ← add_assoc, sum_add_distrib] at h2 ⊢
    refine add_le_add h2 (sum_le_card_nsmul _ _ _ fun v _ => mono_2 fun i hi => ?_)
    by_contra h
    exact hi (funext fun _ => indicator_of_true h)
  · simp only [h3, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_assoc, prod_mul_distrib, prod_ite_eq_ite_all,
      mul_sum, forall_const]
    exact sum_congr rfl fun y _ => by ring

end sign_decomposition_obstruction

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
