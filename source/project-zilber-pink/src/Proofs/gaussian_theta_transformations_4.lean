module
public import Proofs.gaussian_theta_ideals

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations

theorem main_result_gaussian_theta_transformations_8 (hAn : extended_ideal_properties) (h_zero_monomial : zero_set_of_analytic_nonzero_fn_is_null)
    (diff_implies_prime : implies_prime_ideal) (h_transcendence : chain_to_transcendence_degree_gaussian_theta_transformations_2)
    (hQP : theta_quasi_periodicity_gaussian_theta_transformations_3) (theta_deriv_indep : theta_derivative_linear_independence_gaussian_theta_transformations) (homog_poly_span_dim : homogeneous_poly_span_dim_bound_gaussian_theta_transformations_3)
    (prime_ideal_preserved : prime_ideal_preserved_under_embedding_gaussian_theta_transformations_2) (q_exists : prime_ideal_equality_from_independence_gaussian_theta_transformations_2) (main_thm_gauss_theta_8 : main_theorem_gaussian_theta_transformations_8)
    (h_nonzero_degree_zero : g_zero) (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) :
    algebraic_independence_property_gaussian_theta_transformations g M hM := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact h_nonzero_degree_zero M hM
  · exact main_thm_gauss_theta_8 hAn h_zero_monomial (diff_implies_prime hAn) (h_transcendence hAn hQP theta_deriv_indep homog_poly_span_dim) prime_ideal_preserved q_exists g M hM hg
      (Nat.le_of_dvd hM h2) h2

theorem main_result_gaussian_theta_transformations_9 (hAn : extended_ideal_properties) (h_zero_monomial : zero_set_of_analytic_nonzero_fn_is_null)
    (diff_implies_prime : implies_prime_ideal) (h_transcendence : chain_to_transcendence_degree_gaussian_theta_transformations_2)
    (hQP : theta_quasi_periodicity_gaussian_theta_transformations_3) (theta_deriv_indep : theta_derivative_linear_independence_gaussian_theta_transformations) (homog_poly_span_dim : homogeneous_poly_span_dim_bound_gaussian_theta_transformations_3)
    (prime_ideal_preserved : prime_ideal_preserved_under_embedding_gaussian_theta_transformations_2) (q_exists : prime_ideal_equality_from_independence_gaussian_theta_transformations_2) (main_thm_gauss_theta_8 : main_theorem_gaussian_theta_transformations_8)
    (h_nonzero_degree_zero : g_zero) (hRI : uniform_bound_implies_gaussian_theta_transformations)
    (ideal_containment_hyp : ideal_containment_for_large_multiples_gaussian_theta_transformations_3) : algebraic_dependence_from_ae_linear_relation_gaussian_theta_transformations_2 :=
  hRI (fun _ => ⟨2, two_pos, fun M hM eval_homogeneous_division_equivalence =>
    main_result_gaussian_theta_transformations_8 hAn h_zero_monomial diff_implies_prime h_transcendence hQP theta_deriv_indep homog_poly_span_dim prime_ideal_preserved q_exists main_thm_gauss_theta_8 h_nonzero_degree_zero
      _ M hM eval_homogeneous_division_equivalence⟩) ideal_containment_hyp

theorem main_result_gaussian_theta_transformations_10 (hAn : extended_ideal_properties) (h_zero_monomial : zero_set_of_analytic_nonzero_fn_is_null)
    (diff_implies_prime : implies_prime_ideal) (h_transcendence : chain_to_transcendence_degree_gaussian_theta_transformations_2)
    (hQP : theta_quasi_periodicity_gaussian_theta_transformations_3) (theta_deriv_indep : theta_derivative_linear_independence_gaussian_theta_transformations) (homog_poly_span_dim : homogeneous_poly_span_dim_bound_gaussian_theta_transformations_3)
    (prime_ideal_preserved : prime_ideal_preserved_under_embedding_gaussian_theta_transformations_2) (q_exists : prime_ideal_equality_from_independence_gaussian_theta_transformations_2) (main_thm_gauss_theta_8 : main_theorem_gaussian_theta_transformations_8)
    (h_nonzero_degree_zero : g_zero) (h_theta_transform : main_implication_conjecture_gaussian_theta_transformations_3)
    (h_prime_gauss : prime_implies_gaussian_theta_transformations) (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) :
    range_membership_from_ae_constancy g M hM :=
  h_theta_transform hAn h_zero_monomial g M hM
    (main_result_gaussian_theta_transformations_8 hAn h_zero_monomial diff_implies_prime h_transcendence hQP theta_deriv_indep homog_poly_span_dim prime_ideal_preserved q_exists main_thm_gauss_theta_8 h_nonzero_degree_zero
      g M hM h2)
    (h_prime_gauss (diff_implies_prime hAn) g M hM)

end bounded_height_framework.gaussian_theta_transformations
