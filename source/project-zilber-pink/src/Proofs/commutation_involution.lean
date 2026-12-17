module

public import Proofs.local_consistency_domain

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace transition_step_involution
variable {D X Λ C auxiliary_structure_hypotheses_transcendence_flatness_framework W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ)
  (m : D → X → ℕ)
  (st : X → Λ → Option (Option auxiliary_structure_hypotheses_transcendence_flatness_framework)) (op : X → C → (Λ → W) → p_adic_condition)

def involution_perm (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma encode_decode_left_inverse_transition_step_involution (k : D) (b : Bool) (o : X) : involution_perm π k b (perm_cond_apply π k b o) = o := by
  cases b <;> simp [involution_perm, perm_cond_apply]
lemma decode_encode_left_inverse (k : D) (b : Bool) (v : X) : perm_cond_apply π k b (involution_perm π k b v) = v := by
  cases b <;> simp [involution_perm, perm_cond_apply]

def step_function_transition_step_involution (auxiliary_structure_hypotheses_transcendence_flatness_framework : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) :
    Option (Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, involution_perm π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def bounded_indicator_function (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → p_adic_condition :=
  if i.2.2 < t then fun w => lift_equiv (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def transition_step (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (auxiliary_structure_hypotheses_transcendence_flatness_framework ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => step_function_transition_step_involution π auxiliary_structure_hypotheses_transcendence_flatness_framework v i (m i.1 (involution_perm π i.1 i.2.1 v))
def commutation_relation_construction (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → p_adic_condition :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => bounded_indicator_function cl W i (m i.1 (involution_perm π i.1 i.2.1 v))

lemma relation_agreement_iff_mu (v i) (t : D × X × Fin z) (b : Bool) : transition_step π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (perm_cond_apply π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  obtain ⟨k', o, j'⟩ := t
  rcases i with i | ⟨k, c, j⟩ <;> simp [transition_step, step_function_transition_step_involution]
  constructor
  · rintro ⟨h, ⟨rfl, rfl, rfl⟩, rfl⟩
    simp [decode_encode_left_inverse, h]
  · rintro ⟨h, rfl, rfl, rfl, rfl⟩
    simp [encode_decode_left_inverse_transition_step_involution, h]

lemma step_no_output_iff_threshold (t : D × X × Fin z) :
    (∀ b v i, transition_step π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 := by
  simp only [ne_eq, relation_agreement_iff_mu, not_and]
  exact ⟨fun h hp => h true _ _ hp rfl, fun h _ _ _ hp _ => h hp⟩

lemma step_unique_or_absent (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), transition_step π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, transition_step π m st v i ≠ some (some (.inr (t, b))) := by
  by_cases h : t.2.2 < m t.1 t.2.1 <;> simp [ExistsUnique, relation_agreement_iff_mu, h]

lemma lift_unique_preimage_to_sum {o : auxiliary_structure_hypotheses_transcendence_flatness_framework} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), transition_step π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨⟨v, i⟩, hp, hu⟩ := h
  refine ⟨(v, .inl i), by simp [transition_step, hp], ?_⟩
  rintro ⟨v', i' | i'⟩ h' <;> simp [transition_step, step_function_transition_step_involution] at h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (v', i') h')
  rfl

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma sum_bound_by_m :
    ∑ v, count_in_set (fun i : D × Bool × Fin z => i.2.2 < m i.1 (involution_perm π i.1 i.2.1 v)) ≤
      2 * ∑ k, ∑ o, m k o := by
  simp only [count_product_decomposition]
  simp only [eq_card, Fin.card_filter_val_lt]
  refine (sum_le_sum fun v _ => sum_le_sum fun k _ => sum_le_sum fun b _ =>
    Nat.min_le_right _ _).trans_eq ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm, Fintype.sum_bool, Equiv.sum_comp (involution_perm π k true) (m k),
    Equiv.sum_comp (involution_perm π k false) (m k), two_mul]

private lemma count_decomposition_bound {A : Type} [Fintype A] {p : X × (A ⊕ D × Bool × Fin z) → Prop} {q : X → A → Prop}
    (h1 : ∀ v a, p (v, .inl a) → q v a)
    (h2 : ∀ v i, p (v, .inr i) → i.2.2 < m i.1 (involution_perm π i.1 i.2.1 v)) :
    count_in_set p ≤ ∑ v, count_in_set (q v) + 2 * ∑ k, ∑ o, m k o :=
  (count_product_decomposition p).trans_le ((sum_le_sum fun v _ => (count_sum_decomposition _).trans_le
    (add_le_add (count_monotonicity (h1 v)) (count_monotonicity (h2 v)))).trans
      (by rw [sum_add_distrib]; exact Nat.add_le_add_left (sum_bound_by_m π m) _))

lemma B_bound : count_in_set (fun p : X × _ => transition_step (z := z) π m st p.1 p.2 ≠ none) +
    count_in_set (fun p : X × _ => commutation_relation_construction π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (count_in_set (st v · ≠ none) + count_in_set (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  refine le_trans (add_le_add (count_decomposition_bound π m (q := fun v => (st v · ≠ none)) ?_ ?_)
    (count_decomposition_bound π m (q := fun v => (op v · ≠ 1)) ?_ ?_)) (by rw [sum_add_distrib]; omega)
  all_goals (intro v a h; contrapose h; simp_all [transition_step, commutation_relation_construction, step_function_transition_step_involution, bounded_indicator_function, funext_iff])

lemma nested_some_count_bound :
    count_in_set (fun p : X × _ => ∃ t, transition_step (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans (count_decomposition_bound π m (q := fun _ (_ : Λ) => False) ?_ ?_) (by simp)
  all_goals (rintro v a ⟨t, h⟩; by_contra h'; simp_all [transition_step, step_function_transition_step_involution])

variable [Fintype W] [Zero W]
lemma span_power (x : auxiliary_structure_hypotheses_transcendence_flatness_framework → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, lift_equiv (∀ i, truncation_cone_approximation (Sum.elim x fun t => y t.1) (transition_step π m st v i) (w i)) *
      ∏ c, commutation_relation_construction π cl m op v c w =
      ∑ w, lift_equiv (∀ i, truncation_cone_approximation x (st v i) (w i)) * (∏ c, op v c w) *
        lift_equiv (∀ k b (j : Fin z), j < m k (involution_perm π k b v) → w (cl k b j) = y (k, involution_perm π k b v, j)) := by
  simp only [sum_split_sum_type_circuit_complexity_encoding_2]
  refine sum_congr rfl fun u _ => ?_
  have hS : ∀ u', (∀ i, truncation_cone_approximation (Sum.elim x fun t => y t.1) (transition_step π m st v i) (Sum.elim u u' i)) ↔
      (u' = fun n => if n.2.2 < m n.1 (involution_perm π n.1 n.2.1 v) then y (n.1, involution_perm π n.1 n.2.1 v, n.2.2)
        else 0) ∧ ∀ i, truncation_cone_approximation x (st v i) (u i) := by
    intro u'
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, transition_step, funext_iff]
    rw [and_comm]
    refine and_congr (forall_congr' fun n => ?_) (forall_congr' fun i => ?_)
    · simp only [step_function_transition_step_involution]
      split_ifs <;> simp [truncation_cone_approximation]
    · rcases st v i with _ | _ | o <;> simp [truncation_cone_approximation]
  simp only [hS, ← prop_to_field_indicator_mul, mul_assoc, indicator_delta_right, Fintype.prod_sum_type]
  simp only [commutation_relation_construction, Sum.elim_inl, Sum.elim_inr, bounded_indicator_function, ite_apply, Pi.one_apply, ← indicator_prod_eq_forall,
    Fintype.prod_prod_type]
  congr! with k b j
  split_ifs with h <;> simp [h]

lemma sum_constraint_equivalence (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (lift_equiv ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (involution_perm π k b v) → a v (cl k b j) = y (k, involution_perm π k b v, j)) : p_adic_condition) =
      lift_equiv (∀ k o (j : Fin z), j < m k o →
        a (perm_cond_apply π k false o) (cl k false j) = a (perm_cond_apply π k true o) (cl k true j)) := by
  refine sum_indicator_unique_exists (fun y ⟨_, hy⟩ k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a (perm_cond_apply π t.1 false t.2.1) (cl t.1 false t.2.2) else 0,
      ⟨fun t ht => if_neg ht, fun v k b j hj => ?_⟩, fun y' ⟨h0, hy'⟩ => funext fun ⟨k, o, j⟩ => ?_⟩
  · rw [hy _ k false j, hy _ k true j, encode_decode_left_inverse_transition_step_involution, encode_decode_left_inverse_transition_step_involution] <;> rwa [encode_decode_left_inverse_transition_step_involution]
  · cases b <;> simp only [if_pos hj, decode_encode_left_inverse, h k _ j hj]
  · dsimp only
    split_ifs with hj
    · rw [hy' _ k false j, encode_decode_left_inverse_transition_step_involution]
      rwa [encode_decode_left_inverse_transition_step_involution]
    · exact h0 _ hj

lemma tensor_table_evaluate (x : auxiliary_structure_hypotheses_transcendence_flatness_framework → W) :
    ∑ a : X → Λ → W, (∏ v, lift_equiv (∀ i, truncation_cone_approximation x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      lift_equiv (∀ k o (j : Fin z), j < m k o →
        a (perm_cond_apply π k false o) (cl k false j) = a (perm_cond_apply π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W,
      lift_equiv (∀ t, (∀ b v i, transition_step π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, lift_equiv (∀ i, truncation_cone_approximation (Sum.elim x fun t => y t.1) (transition_step π m st v i) (w i)) *
        ∏ c, commutation_relation_construction π cl m op v c w := by
  simp only [span_power, step_no_output_iff_threshold, ← sum_prod_distrib_finite, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [prod_mul_distrib, indicator_prod_eq_forall]
  rw [← sum_constraint_equivalence π cl m a, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← prop_to_field_indicator_mul]
  ring

end transition_step_involution

lemma cauchy_schwarz_m_bound {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (D × X))) (f := fun p => (m p.1 p.2 : ℝ))
  simp only [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul] at this
  have := le_of_sq_le_sq ((this.trans (by rw [mul_comm (card D : ℝ)]; gcongr)).trans h')
    (by positivity)
  rw [le_div_iff₀' (by positivity)] at this
  exact_mod_cast this

lemma main_hypotheses_bundle_automorphic_transfer_framework_2.extend_to_power_of_two {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : main_hypotheses_bundle_automorphic_transfer_framework_2 m S ν) (h1 : m ≤ 2 ^ e)
    (h2 : S ≤ 2 ^ e) :
    computable_with_card_bound e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b,
    degree_monotone_circuit_complexity_encoding (V₀ := Val.multiplicative_map_preserves_nilpotent) c h2⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
