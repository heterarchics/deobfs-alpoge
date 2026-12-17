module
public import Proofs.additive_comb_sieve
public import Proofs.outer_measure_properties
public import Proofs.event_probability_bounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem field_reduction_single {q : ℕ} [NeZero q] {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) {Δ : Type} {Z : product_finite_type → Δ}
    (hXZ : Indep X Z) (infinite_place_coefficient_data : Δ → ℤ) {b : ℝ} (hκ : ∀ c, |(infinite_place_coefficient_data c : ℝ)| ≤ b) (m : ℕ) [NeZero m] :
    ∃ E : product_finite_type → ZMod m, uniform_random_variable E ∧ Indep E Z ∧ probability_x (fun ω => E ω ≠ slice_by_fixed_q m (lift_vec_to_O X) ω) ≤ (m : ℝ) / q ∧
      probability_x (fun ω => E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod m) ≠ slice_by_fixed_q m (lift_vec_to_O (shift_label X (infinite_place_coefficient_data ∘ Z))) ω) ≤ (m : ℝ) / q + b / q := by
  obtain ⟨E₀, h_disjoint_surj_4⟩ := v_mod_p_reduction (m := m) hX
  obtain ⟨E, trunc_error_bound, h_eisenstein_data, h_coord_pair⟩ := sieve_projection_bounds.exists_uniform_disagreeing (V := slice_by_fixed_q m (lift_vec_to_O X)) hXZ
    (fun ω ω' h => by simp only [slice_by_fixed_q, lift_vec_to_O, h]) h_disjoint_surj_4.unit_interval_measure
  have h_indep_29 : Indep E Z := modular_update_probability.indep_of_measurable_right (Y := E) h_eisenstein_data (fun ω ω' h => congrArg Prod.fst h)
  have hE : probability_x (fun ω => E ω ≠ slice_by_fixed_q m (lift_vec_to_O X) ω) ≤ (m : ℝ) / q := le_trans h_coord_pair h_disjoint_surj_4.2
  refine ⟨E, trunc_error_bound, h_indep_29, hE, ?_⟩
  have hw := entropy_decomposition_determinant.probabilistic_independence_bounds.exceptional_set_degree_bound hX (modular_update_probability.indep_of_measurable_left (Y := infinite_place_coefficient_data ∘ Z) hXZ (fun ω ω' h => by simp only [Function.comp_apply, h]))
    (fun ω => hκ (Z ω))
  refine le_trans (modular_update_probability.measure_subadditivity_union (B := fun ω => E ω ≠ slice_by_fixed_q m (lift_vec_to_O X) ω)
    (C := fun ω => lift_vec_to_O (shift_label X (infinite_place_coefficient_data ∘ Z)) ω ≠ lift_vec_to_O X ω + (infinite_place_coefficient_data ∘ Z) ω) ?_) (add_le_add hE hw)
  intro ω hB hC hA
  apply hA
  push_neg at hB hC
  simp only [slice_by_fixed_q] at hB ⊢
  rw [hB, hC, Int.cast_add, Function.comp_apply]

theorem field_reduction_pair {q q' : ℕ} [NeZero q] [NeZero q'] {X : product_finite_type → ZMod q} {Y' : product_finite_type → ZMod q'}
    (hXY : uniform_random_variable (shifted_pair X Y')) (m : ℕ) [NeZero m] :
    ∃ E h_field_reduction : product_finite_type → ZMod m, uniform_random_variable (shifted_pair E h_field_reduction) ∧ probability_x (fun ω => E ω ≠ slice_by_fixed_q m (lift_vec_to_O X) ω) ≤ (m : ℝ) / q ∧
      probability_x (fun ω => h_field_reduction ω ≠ slice_by_fixed_q m (lift_vec_to_O Y') ω) ≤ (m : ℝ) / q' ∧
      probability_x (fun ω => E ω + h_field_reduction ω ≠ slice_by_fixed_q m (lift_vec_to_O (shift_label X (lift_vec_to_O Y'))) ω) ≤ (m : ℝ) / q + (m : ℝ) / q' + (q' : ℝ) / q := by
  obtain ⟨hX, hY, h_prob_indep⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hXY
  obtain ⟨F₀, hF₀⟩ := v_mod_p_reduction (m := m) hY
  obtain ⟨h_field_reduction, h_prob_bound_11, h_fourth_component_2, equidistributed_minimizing⟩ := sieve_projection_bounds.exists_uniform_disagreeing (V := slice_by_fixed_q m (lift_vec_to_O Y')) h_prob_indep.symm
    (fun ω ω' h => by simp only [slice_by_fixed_q, lift_vec_to_O, h]) hF₀.unit_interval_measure
  obtain ⟨E₀, h_disjoint_surj_4⟩ := v_mod_p_reduction (m := m) hX
  obtain ⟨E, trunc_error_bound, h_eisenstein_data, h_coord_pair⟩ := sieve_projection_bounds.exists_uniform_disagreeing (V := slice_by_fixed_q m (lift_vec_to_O X)) h_fourth_component_2.symm
    (fun ω ω' h => by simp only [slice_by_fixed_q, lift_vec_to_O, h]) h_disjoint_surj_4.unit_interval_measure
  have hind : Indep E h_field_reduction :=
    modular_update_probability.indep_of_measurable_left (Y := h_field_reduction) (modular_update_probability.indep_of_measurable_right (Y := E) h_eisenstein_data (fun ω ω' h => congrArg Prod.fst h))
      (fun ω ω' h => congrArg Prod.fst h)
  have hE : probability_x (fun ω => E ω ≠ slice_by_fixed_q m (lift_vec_to_O X) ω) ≤ (m : ℝ) / q := le_trans h_coord_pair h_disjoint_surj_4.2
  have h_winding_integral : probability_x (fun ω => h_field_reduction ω ≠ slice_by_fixed_q m (lift_vec_to_O Y') ω) ≤ (m : ℝ) / q' := le_trans equidistributed_minimizing hF₀.2
  refine ⟨E, h_field_reduction, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨trunc_error_bound, h_prob_bound_11, hind⟩, hE, h_winding_integral, ?_⟩
  have hw := entropy_decomposition_determinant.probabilistic_independence_bounds.exceptional_set_degree_bound hX (modular_update_probability.indep_of_measurable_left (Y := lift_vec_to_O Y') h_prob_indep (fun ω ω' h => by simp only [lift_vec_to_O, h]))
    (fun ω => by rw [abs_of_nonneg (sieve_projection_bounds.zmod_lift_nonneg Y' ω)]; exact sieve_projection_bounds.zmod_lift_le_q Y' ω)
  have h2 : probability_x (fun ω => h_field_reduction ω ≠ slice_by_fixed_q m (lift_vec_to_O Y') ω ∨ lift_vec_to_O (shift_label X (lift_vec_to_O Y')) ω ≠ lift_vec_to_O X ω + lift_vec_to_O Y' ω) ≤
      (m : ℝ) / q' + (q' : ℝ) / q :=
    le_trans (modular_update_probability.measure_subadditivity_union (fun ω h1 h2 h => h.elim h1 h2)) (add_le_add h_winding_integral hw)
  refine le_trans (modular_update_probability.measure_subadditivity_union (B := fun ω => E ω ≠ slice_by_fixed_q m (lift_vec_to_O X) ω)
    (C := fun ω => h_field_reduction ω ≠ slice_by_fixed_q m (lift_vec_to_O Y') ω ∨ lift_vec_to_O (shift_label X (lift_vec_to_O Y')) ω ≠ lift_vec_to_O X ω + lift_vec_to_O Y' ω) ?_) ?_
  · intro ω hB hC hA
    apply hA
    push_neg at hB hC
    simp only [slice_by_fixed_q] at hB hC ⊢
    rw [hB, hC.1, hC.2, Int.cast_add]
  · linarith

end additive_combinatorics_sieve
