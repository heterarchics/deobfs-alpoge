module
public import Proofs.composed_algebra_map

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d : ℕ} {Ω : Type}

theorem reduced_family_structure.existence_bilinear_inverse (hs : s.admissible_data_condition_linear_recurrence_and_polynomial_bounds) (V : reduced_family_structure hT s d Ω) {U h_coefficient_2 q computable_inv_computable_function_closure_2 : V.admissible_family_coefficient_space}
    (hU : U * h_coefficient_2 = 1) (hq : q * computable_inv_computable_function_closure_2 = 1) :
    ∃ b : coefficient_data s V.admissible_family_coefficient_space, b.U = U ∧ b.h_coefficient_2 = h_coefficient_2 ∧ b.q = q ∧ b.computable_inv_computable_function_closure_2 = computable_inv_computable_function_closure_2 ∧
      ∀ o, (V.C o).ring_aut_extension_structure (V.f o) (b.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)) := by
  classical
  obtain ⟨x, y, morphism_data_spectral_diophantine_framework, t, W, construction_bound, h_branch, spectral_diophantine_witness, hG, hπ, complex_sign_to_zmod2, height_of_finite_family_nonneg, h_bound_99, w_continuous_on, h_valuation_data⟩ := V.core_existence_with_valuation_data hs
  let b₀ : coefficient_data s V.admissible_family_coefficient_space := ⟨x, y, morphism_data_spectral_diophantine_framework, U, h_coefficient_2, q, computable_inv_computable_function_closure_2, 0, 0, 0, 0⟩
  choose Uc D hD hUc using V.derivative_divisibility_result b₀ hG hπ h_branch
  choose l hl using fun η => bounded_subring_linear_recurrence_and_polynomial_bounds.exists_polynomial_with_predicate (D η) (hD η)
  have key : ∀ η, b₀.eqn_poly (s.vertex_projection η) ∣
      (Polynomial.C (Polynomial.C (b₀.aux_diameter_fn η)) * b₀.auxiliary_polynomial_pair η * Uc η) *
        (derivative (b₀.eqn_poly (s.vertex_projection η)) ^ s.σ.degree_param_map_ring_hom_group * Polynomial.C (derivative (b₀.branch_polynomial_map η))) -
      Polynomial.C (Polynomial.C (b₀.aux_diameter_fn η)) * b₀.auxiliary_polynomial_pair η * Polynomial.C ((D η).comp (b₀.shifted_branch_polynomial η)) :=
    fun η => by
      have := (hUc η).mul_left (Polynomial.C (Polynomial.C (b₀.aux_diameter_fn η)) * b₀.auxiliary_polynomial_pair η)
      convert this using 1
      ring
  let b : coefficient_data s V.admissible_family_coefficient_space := ⟨x, y, morphism_data_spectral_diophantine_framework, U, h_coefficient_2, q, computable_inv_computable_function_closure_2,
    fun η => Polynomial.C (Polynomial.C (b₀.aux_diameter_fn η)) * b₀.auxiliary_polynomial_pair η * Uc η, D, l, fun η => (D η).natDegree⟩
  have h_analytic_at_7 : b.validity_conditions_ring_homomorphism_compatibility := ⟨construction_bound, h_branch, spectral_diophantine_witness, hU, hq, hl, key⟩
  refine ⟨b, rfl, rfl, rfl, rfl, fun o => ⟨h_analytic_at_7.map (V.gen_element_of_index_schanuel_main_existence o), fun c => ?_, ?_, ?_, fun c i => ?_,
    ⟨t o, height_of_finite_family_nonneg o, fun c c' j => ?_⟩⟩⟩
  · exact (coefficient_data.map_compatible_with_ring_homomorphism_compatibility_2 _ _ c).trans (hG c o)
  · exact (tower_data_linear_recurrence_and_polynomial_bounds.map_tree_polynomial_construction_2 _ _).trans (hπ o)
  · exact funext fun i => complex_sign_to_zmod2 o i
  · have h := h_valuation_data o c (s.basis i) fun ⟨l, hl⟩ => hs.ne l i hl
    rw [s.wt_basis_eq_index, h_bound_99] at h
    rw [coefficient_data.map_compatible_with_ring_homomorphism_compatibility_3]
    exact h
  · have h := h_valuation_data o c (s.σ.s c' j) fun ⟨l, hl⟩ => hs.exists_independent_single_family.ne c' j l hl
    rw [s.σ.weight_eq_four, w_continuous_on] at h
    rw [coefficient_data.map_compatible_with_ring_homomorphism_compatibility_3]
    exact h

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
