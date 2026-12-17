module
public import Proofs.minor_divisibility_lifting

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra TensorProduct

theorem prior_hypotheses_imply_form_formula : prior_hypotheses_implies_form_formula := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ h_lambda_decay hμ s z hz E j l
  set v := graded_component_map_valuation_ring_division_transfer B F.coord F.origin F.order s
  set p : span_power B F.coord (F.order + 2) :=
    ⟨_, π.graded_localization.field_preserves_ideal_up_to_power F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system E j F.origin s.2⟩
  have boolean_component_weight : ((v : normalized_weyl_element B F.coord) : K) = (s : K) / F.coord F.origin ^ F.order := rfl
  have key : π.graded_localization.minor π.base • graded_component_map_valuation_ring_division_transfer B F.coord F.origin _ p =
      ∑ i, π.iterate_residue E j i • 𝒟.derivation_family i v := by
    apply Subtype.ext
    have hw := h_lambda_decay.2.2.2.2.2.2
    simp only [Algebra.smul_def, framed_variety_data.iterate_residue, map_mul, mul_assoc]
    push_cast
    simp only [hw]
    rw [← (hF B K _ _ g F.coord π.graded_localization π.injective).1 π.base E j]
    simp [graded_component_map_valuation_ring_division_transfer, p, boolean_component_weight, mul_div_cancel_left₀ _ (pow_ne_zero _ (F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system _))]
  rw [hμ.2 E j l (𝒟.derivation_map_descent_data_morphisms_pole_submodules z) ((1 : T) ⊗ₜ[B] p)]
  · simp [linear_map_tensor_base_change, p, Algebra.algebraMap_eq_smul_one]
  · have hd : ∀ i, (𝒟.derivation_map_descent_data_morphisms_pole_submodules z : Fin g → T ⊗[B] normalized_weyl_element B F.coord) i =
        (1 : T) ⊗ₜ[B] 𝒟.derivation_family i v := fun i => by
      change 𝒟.field i z = _
      rw [hz, ← h_lambda_decay.2.1, 𝒟.field_red_commutes, h_lambda_decay.2.1]
    simp only [hd, base_change_linear_map, LinearMap.baseChange_tmul, algebraMap_smul, ← tmul_smul,
      ← tmul_sum, key]

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
