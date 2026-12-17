import Proofs.abelian_surface_height
import Proofs.abelian_divisibility_base
import Proofs.bounded_height_abelian_variety
import Proofs.numberfield_matrix_spectrum

namespace bounded_height_framework.gaussian_theta_transformations

theorem conditional_pair_conclusion (hD : derivative_ratios_are_polynomial_gaussian_theta_transformations_3)
    (hT : transcendence_degree_bound_gaussian_theta_transformations_2) (hG : nonvanishing_jacobian_implies_ideal_generation) (left_kernel_of_one_minus_eps : ideal_generation_implies_analytic_structure)
    (hK : analytic_structure_implies_division_gaussian_theta_transformations_2) (hO : division_property_implies_main_result_gaussian_theta_transformations_3)
    (real_valued_module : conditional_result_a) (h_conditional_b : conditional_result_b) :
    epsilon_height_bound_conjecture ∧ existence_module_element_real_valued :=
  ⟨main_result_epsilon_height_bound, existence_module_element_real_valued_from_eight_hypotheses hD hT hG left_kernel_of_one_minus_eps hK hO real_valued_module h_conditional_b⟩

theorem conditional_pair_conclusion_alt (hD : derivative_ratios_are_polynomial_gaussian_theta_transformations_3)
    (hT : transcendence_degree_bound_gaussian_theta_transformations_2) (hG : nonvanishing_jacobian_implies_ideal_generation) (left_kernel_of_one_minus_eps : ideal_generation_implies_analytic_structure)
    (hK : analytic_structure_implies_division_gaussian_theta_transformations_2) (hO : division_property_implies_main_result_gaussian_theta_transformations_3)
    (real_valued_module : conditional_result_a) (h_conditional_b : conditional_result_b) :
    uniform_log_discriminant_bound ∧ existence_module_element_real_valued :=
  ⟨main_result_uniform_log_discriminant, existence_module_element_real_valued_from_eight_hypotheses hD hT hG left_kernel_of_one_minus_eps hK hO real_valued_module h_conditional_b⟩

theorem conditional_triple_conclusion (hD : derivative_ratios_are_polynomial_gaussian_theta_transformations_3)
    (hT : transcendence_degree_bound_gaussian_theta_transformations_2) (hG : nonvanishing_jacobian_implies_ideal_generation) (left_kernel_of_one_minus_eps : ideal_generation_implies_analytic_structure)
    (hK : analytic_structure_implies_division_gaussian_theta_transformations_2) (hO : division_property_implies_main_result_gaussian_theta_transformations_3)
    (real_valued_module : conditional_result_a) (h_conditional_b : conditional_result_b)
    (hS : prop_imp_smul_scaling_to_shift) : abelian_surface_height_bound_gaussian_theta_transformations_2 ∧ existence_of_bounded_height_element ∧ uniqueness_of_height_for_abelian_variety :=
  ⟨abelian_surface_height_bound_theorem, existence_of_bounded_height_element_from_nine_hypotheses hD hT hG left_kernel_of_one_minus_eps hK hO real_valued_module h_conditional_b hS,
    uniqueness_of_height_for_abelian_variety_from_nine_hypotheses hD hT hG left_kernel_of_one_minus_eps hK hO real_valued_module h_conditional_b hS⟩


theorem unconditional_pair_conclusion : epsilon_height_bound_conjecture ∧ existence_module_element_real_valued :=
  ⟨main_result_epsilon_height_bound, existence_module_element_real_valued_holds⟩

theorem unconditional_pair_conclusion_alt : uniform_log_discriminant_bound ∧ existence_module_element_real_valued :=
  ⟨main_result_uniform_log_discriminant, existence_module_element_real_valued_holds⟩

theorem unconditional_triple_conclusion :
    abelian_surface_height_bound_gaussian_theta_transformations_2 ∧ existence_of_bounded_height_element ∧ uniqueness_of_height_for_abelian_variety :=
  ⟨abelian_surface_height_bound_theorem, existence_of_bounded_height_element_holds, uniqueness_of_height_for_abelian_variety_holds⟩


open Module NumberField IsDedekindDomain in
theorem exists_number_field_with_module_of_dim_g (g : ℕ) :
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : geometrically_integral_proper_over_spec K)
      (S : Finset (HeightOneSpectrum (𝓞 K))),
      A.dim = g ∧ A.is_abelian_variety ∧ ∀ w ∉ S, A.galois_triviality_on_torsion w := by
  obtain ⟨K, hK, A, σ, Ω, S, hd, sym_implies, hT, hS⟩ := matrix_quadratic_forms.existence_numberfield_matrix_spectrum g
  exact ⟨K, hK, A, S, hd, ⟨σ, Ω, sym_implies, hT⟩, hS⟩

end bounded_height_framework.gaussian_theta_transformations
