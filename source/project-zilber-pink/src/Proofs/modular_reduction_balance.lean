module
public import Proofs.exceptional_set_density_sieve
public import Proofs.outer_measure_properties
public import Proofs.event_probability_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem field_reduction_single {q : ℕ} [NeZero q] {X : saturation_set → ZMod q} (hX : proper_analytic_action_data X) {Δ : Type} {Z : saturation_set → Δ}
    (hXZ : Indep X Z) (infinite_place_coefficient_data : Δ → ℤ) {b : ℝ} (hκ : ∀ c, |(infinite_place_coefficient_data c : ℝ)| ≤ b) (m : ℕ) [NeZero m] :
    ∃ E : saturation_set → ZMod m, proper_analytic_action_data E ∧ Indep E Z ∧ probability_x (fun ω => E ω ≠ real_span_lie m (inv_apply_2 X) ω) ≤ (m : ℝ) / q ∧
      probability_x (fun ω => E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod m) ≠ real_span_lie m (inv_apply_2 (coprimality_of_Z_up X (infinite_place_coefficient_data ∘ Z))) ω) ≤ (m : ℝ) / q + b / q := by
  obtain ⟨E₀, h_disjoint_surj_3⟩ := v_mod_p_reduction (m := m) hX
  obtain ⟨E, trunc_error_bound_2, h_eisenstein_data, h_coord_pair⟩ := sieve_projection_bounds.exists_uniform_disagreeing (V := real_span_lie m (inv_apply_2 X)) hXZ
    (fun ω ω' h => by simp only [real_span_lie, inv_apply_2, h]) h_disjoint_surj_3.equiv_extension_preserves_injectivity
  have h_indep_15 : Indep E Z := modular_update_probability.indep_of_measurable_right (Y := E) h_eisenstein_data (fun ω ω' h => congrArg Prod.fst h)
  have hE : probability_x (fun ω => E ω ≠ real_span_lie m (inv_apply_2 X) ω) ≤ (m : ℝ) / q := le_trans h_coord_pair h_disjoint_surj_3.2
  refine ⟨E, trunc_error_bound_2, h_indep_15, hE, ?_⟩
  have hw := entropy_decomposition_determinant.probabilistic_independence_bounds.exceptional_set_degree_bound hX (modular_update_probability.indep_of_measurable_left (Y := infinite_place_coefficient_data ∘ Z) hXZ (fun ω ω' h => by simp only [Function.comp_apply, h]))
    (fun ω => hκ (Z ω))
  refine le_trans (modular_update_probability.measure_subadditivity_union (B := fun ω => E ω ≠ real_span_lie m (inv_apply_2 X) ω)
    (C := fun ω => inv_apply_2 (coprimality_of_Z_up X (infinite_place_coefficient_data ∘ Z)) ω ≠ inv_apply_2 X ω + (infinite_place_coefficient_data ∘ Z) ω) ?_) (add_le_add hE hw)
  intro ω hB hC hA
  apply hA
  push_neg at hB hC
  simp only [real_span_lie] at hB ⊢
  rw [hB, hC, Int.cast_add, Function.comp_apply]

theorem field_reduction_pair {q q' : ℕ} [NeZero q] [NeZero q'] {X : saturation_set → ZMod q} {Y' : saturation_set → ZMod q'}
    (hXY : proper_analytic_action_data (pair_height_add X Y')) (m : ℕ) [NeZero m] :
    ∃ E h_field_reduction : saturation_set → ZMod m, proper_analytic_action_data (pair_height_add E h_field_reduction) ∧ probability_x (fun ω => E ω ≠ real_span_lie m (inv_apply_2 X) ω) ≤ (m : ℝ) / q ∧
      probability_x (fun ω => h_field_reduction ω ≠ real_span_lie m (inv_apply_2 Y') ω) ≤ (m : ℝ) / q' ∧
      probability_x (fun ω => E ω + h_field_reduction ω ≠ real_span_lie m (inv_apply_2 (coprimality_of_Z_up X (inv_apply_2 Y'))) ω) ≤ (m : ℝ) / q + (m : ℝ) / q' + (q' : ℝ) / q := by
  obtain ⟨hX, hY, h_prob_indep⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hXY
  obtain ⟨F₀, hF₀⟩ := v_mod_p_reduction (m := m) hY
  obtain ⟨h_field_reduction, h_prob_bound_8, h_fourth_component_3, equidistributed_minimizing⟩ := sieve_projection_bounds.exists_uniform_disagreeing (V := real_span_lie m (inv_apply_2 Y')) h_prob_indep.symm
    (fun ω ω' h => by simp only [real_span_lie, inv_apply_2, h]) hF₀.equiv_extension_preserves_injectivity
  obtain ⟨E₀, h_disjoint_surj_3⟩ := v_mod_p_reduction (m := m) hX
  obtain ⟨E, trunc_error_bound_2, h_eisenstein_data, h_coord_pair⟩ := sieve_projection_bounds.exists_uniform_disagreeing (V := real_span_lie m (inv_apply_2 X)) h_fourth_component_3.symm
    (fun ω ω' h => by simp only [real_span_lie, inv_apply_2, h]) h_disjoint_surj_3.equiv_extension_preserves_injectivity
  have hind : Indep E h_field_reduction :=
    modular_update_probability.indep_of_measurable_left (Y := h_field_reduction) (modular_update_probability.indep_of_measurable_right (Y := E) h_eisenstein_data (fun ω ω' h => congrArg Prod.fst h))
      (fun ω ω' h => congrArg Prod.fst h)
  have hE : probability_x (fun ω => E ω ≠ real_span_lie m (inv_apply_2 X) ω) ≤ (m : ℝ) / q := le_trans h_coord_pair h_disjoint_surj_3.2
  have h_winding_integral : probability_x (fun ω => h_field_reduction ω ≠ real_span_lie m (inv_apply_2 Y') ω) ≤ (m : ℝ) / q' := le_trans equidistributed_minimizing hF₀.2
  refine ⟨E, h_field_reduction, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨trunc_error_bound_2, h_prob_bound_8, hind⟩, hE, h_winding_integral, ?_⟩
  have hw := entropy_decomposition_determinant.probabilistic_independence_bounds.exceptional_set_degree_bound hX (modular_update_probability.indep_of_measurable_left (Y := inv_apply_2 Y') h_prob_indep (fun ω ω' h => by simp only [inv_apply_2, h]))
    (fun ω => by rw [abs_of_nonneg (sieve_projection_bounds.zmod_lift_nonneg Y' ω)]; exact sieve_projection_bounds.zmod_lift_le_q Y' ω)
  have h2 : probability_x (fun ω => h_field_reduction ω ≠ real_span_lie m (inv_apply_2 Y') ω ∨ inv_apply_2 (coprimality_of_Z_up X (inv_apply_2 Y')) ω ≠ inv_apply_2 X ω + inv_apply_2 Y' ω) ≤
      (m : ℝ) / q' + (q' : ℝ) / q :=
    le_trans (modular_update_probability.measure_subadditivity_union (fun ω h1 h2 h => h.elim h1 h2)) (add_le_add h_winding_integral hw)
  refine le_trans (modular_update_probability.measure_subadditivity_union (B := fun ω => E ω ≠ real_span_lie m (inv_apply_2 X) ω)
    (C := fun ω => h_field_reduction ω ≠ real_span_lie m (inv_apply_2 Y') ω ∨ inv_apply_2 (coprimality_of_Z_up X (inv_apply_2 Y')) ω ≠ inv_apply_2 X ω + inv_apply_2 Y' ω) ?_) ?_
  · intro ω hB hC hA
    apply hA
    push_neg at hB hC
    simp only [real_span_lie] at hB hC ⊢
    rw [hB, hC.1, hC.2, Int.cast_add]
  · linarith

end additive_combinatorics_sieve
