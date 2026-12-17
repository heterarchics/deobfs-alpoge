module
public import Proofs.sieve_squarefree_values
public import Proofs.squarefree_value_density_5
public import Proofs.primorial_coprime_bound
public import Proofs.primorial_prime_density
public import Proofs.prime_log_sum_sieve
public import Proofs.bezout_clearing_denominators
public import Proofs.moebius_kfree_counting
public import Proofs.squarefree_poly_eval
public import Proofs.moebius_counting_function
public import Proofs.moebius_coefficient_bound
public import Proofs.smooth_divisor_existence
public import Proofs.ring_integer_height_axioms
public import Proofs.resultant_coefficient_bound
public import Proofs.resultant_homogenization
public import Proofs.resultant_degree_density
public import Proofs.polynomial_homogenization_3
public import Proofs.rational_height_formula
public import Proofs.iterated_eval_base_case_bundle
public import Proofs.squarefree_factor
public import Proofs.bivariate_height_bound
public import Proofs.homogenized_eval_formula
public import Proofs.homogenized_polynomial_degree
public import Proofs.homogenization_degree_bounds
public import Proofs.local_squarefree_primes
public import Proofs.kth_power_radical
public import Proofs.moebius_sum_bounds
public import Proofs.uniform_height_bound_2
public import Proofs.subpolynomial_prime_bound
public import Proofs.neg_pow_summation_bounds
public import Proofs.polynomial_divisibility_count
public import Proofs.moebius_sum_error
public import Proofs.zeta_tail_sum_bound
public import Proofs.coprime_density_bounds
public import Proofs.modified_von_mangoldt_sum
public import Proofs.squarefree_prime_estimate
public import Proofs.residue_class_von_mangoldt
public import Proofs.prime_sum_log_bound
public import Proofs.resultant_height_bounds_5
public import Proofs.exp_power_bound_inequality
public import Proofs.radical_factorization_bound
public import Proofs.ring_integer_q_degree
public import Proofs.hensel_prime_power_bound
public import Proofs.poly_divisibility_lemma
public import Proofs.local_contribution_height
public import Proofs.prime_degree_bound
public import Proofs.primorial_recurrence
public import Proofs.coefficient_wise_polynomial_bounds
public import Proofs.poly_shift_degree
public import Proofs.resultant_evaluation_formula
public import Proofs.separable_shifted_resultants
public import Proofs.counting_asymptotic
public import Proofs.squarefree_power_divisor
public import Proofs.squarefree_k_free_equiv
public import Proofs.eval_bound_no_three_term_ap
public import Proofs.resultant_height_bound
public import Proofs.height_one_abs_norm
public import Proofs.sparse_set_count_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial NumberField

theorem counting_asymptotic_main_result : counting_asymptotic :=
  counting_asymptotic_main_theorem (counting_error_bound_squarefree_value_density_3_2 moebius_divisors_identity squarefree_kth_power_divisor_count_instance) (bundle_4 smooth_divisor_existence_instance)
    (sum_approximation_error_from_bound main_result_approximation_error_bound) main_result_approximation_error_bound (main_theorem_under_hypotheses_squarefree_value_density_3 main_result_67 bezout_derivative_condition_holds prime_bound_by_degree_main prime_power_bound_from_bezout_squarefree_value_density_3_2)
    subpolynomial_prime_factors_bound_result (main_to_secondary_implication main_result_tail_sum_bound) main_result_tail_sum_bound

theorem no_three_term_arithmetic_progression_in_values_squarefree_value_density_3_3 : no_three_term_arithmetic_progression_in_values_squarefree_value_density_3_2 :=
  main_assembly_no_three_term_ap resultant_coefficient_logarithmic_bound shift_invariance_bundle resultant_evaluation_formula_squarefree_value_density_3_3 bundle_2 radical_divisibility_bound_squarefree_value_density_3_3

theorem infinitely_many_squarefree_values_main : infinitely_many_squarefree_values_squarefree_value_density_3_3 :=
  main_4 (large_prime_factor_bound_under_sieve prime_sum_log_bound_holds_squarefree_value_density_3 (main_theorem_under_hypotheses_squarefree_value_density_3 main_result_67 bezout_derivative_condition_holds prime_bound_by_degree_main
    prime_power_bound_from_bezout_squarefree_value_density_3_2)) partial_sum_dirichlet_bound_instance (main_result_107 (main_theorem_under_hypotheses_squarefree_value_density_3 main_result_67 bezout_derivative_condition_holds prime_bound_by_degree_main
    prime_power_bound_from_bezout_squarefree_value_density_3_2)) restates_residue_class_sum main_theorem_19

theorem diophantine_approximation_from_f_condition {n : ℕ} {δ A : ℝ} (hn : 1 ≤ n) (hF : bounded_height_framework.height_bound_framework.height_lower_bound_property_height_bound_framework_4 1 (n + 1) δ A) :
    separable_poly_log_height_bound n δ A :=
  squarefree_count_lower_bound homogenized_is_homogeneous_instance bundle_3 homogenized_coefficient_height_bound_result homogenized_evaluation_formula_result height_one_spectrum_bundle opaque_theorem_7 ring_of_integers_Q_properties_squarefree_value_density_3_3 hn hF

theorem squarefree_value_asymptotic_error_bound {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree)
    {k : ℕ} (hk : 2 ≤ k) {A : ℝ} (hF : bounded_height_framework.height_bound_framework.height_lower_bound_property_height_bound_framework_4 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, |(count_kfree_evals f k X : ℝ) - dirichlet_series_root_count f k * X| ≤ C * (X : ℝ) ^ (1 - epsilon_bound_squarefree_value_density_3 f.natDegree A / 2) :=
  k_free_count_asymptotic homogenized_is_homogeneous_instance bundle_3 homogenized_coefficient_height_bound_result homogenized_evaluation_formula_result height_one_spectrum_bundle opaque_theorem_7 ring_of_integers_Q_properties_squarefree_value_density_3_3
    separable_shifted_resultants_main no_three_term_arithmetic_progression_in_values_squarefree_value_density_3_3 namespace_bundle_proof counting_asymptotic_main_result hsep hr hk hF

theorem infinitely_many_prime_squarefree_values_squarefree_value_density_3_2 {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree)
    (hl : locally_squarefree_mod_primes f) {A : ℝ} (hF : bounded_height_framework.height_bound_framework.height_lower_bound_property_height_bound_framework_4 1 (3 * f.natDegree + 1) (1 / 4) A) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  infinitely_many_squarefree_values_squarefree_value_density_3_2 homogenized_is_homogeneous_instance bundle_3 homogenized_coefficient_height_bound_result homogenized_evaluation_formula_result height_one_spectrum_bundle opaque_theorem_7
    ring_of_integers_Q_properties_squarefree_value_density_3_3 separable_shifted_resultants_main no_three_term_arithmetic_progression_in_values_squarefree_value_density_3_3 namespace_bundle_proof infinitely_many_squarefree_values_main hsep hr hl hF

theorem density_of_squarefree_values_exists (f_var : dirichlet_arithmetic_progression) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : bounded_height_framework.height_bound_framework.height_lower_bound_property_height_bound_framework_4 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ c : ℝ, (locally_squarefree_mod_primes f → 0 < c) ∧ Filter.Tendsto (local_density_ratio f) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun X : ℕ => (squarefree_value_prime_count f X : ℝ) * Real.log X / X) Filter.atTop (nhds c) :=
  squarefree_density_limit homogenized_is_homogeneous_instance bundle_3 homogenized_coefficient_height_bound_result homogenized_evaluation_formula_result height_one_spectrum_bundle opaque_theorem_7
    ring_of_integers_Q_properties_squarefree_value_density_3_3 separable_shifted_resultants_main no_three_term_arithmetic_progression_in_values_squarefree_value_density_3_3 namespace_bundle_proof
    (main_result_from_hypotheses_squarefree_value_density_3 product_formula_local_density_squarefree_value_density_3_2 prime_congruence_density_limit_instance (large_prime_factor_bound_under_sieve prime_sum_log_bound_holds_squarefree_value_density_3
      (main_theorem_under_hypotheses_squarefree_value_density_3 main_result_67 bezout_derivative_condition_holds prime_bound_by_degree_main prime_power_bound_from_bezout_squarefree_value_density_3_2)))
    (main_result_107 (main_theorem_under_hypotheses_squarefree_value_density_3 main_result_67 bezout_derivative_condition_holds prime_bound_by_degree_main prime_power_bound_from_bezout_squarefree_value_density_3_2)) f_var hsep hr hF

theorem f_condition_implies_g_condition {d n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1) (hA : 0 ≤ A)
    (hF : bounded_height_framework.height_bound_framework.height_lower_bound_property_height_bound_framework_4 d (n + 1) δ A) : separable_root_height_bound_property d n δ A :=
  sieve_estimate_multivariate homogeneous_resultant_degree_squarefree_value_density_3_3 main_2 resultant_coefficient_bound_squarefree_value_density_3 resultant_homogenization_identity_holds resultant_height_bound_proof height_axioms_hold_squarefree_value_density_3
    hn hδ hA hF

theorem lower_bound_on_divisor_size {n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1) (hA : 0 ≤ A)
    (hF : bounded_height_framework.height_bound_framework.height_lower_bound_property_height_bound_framework_4 1 (n + 1) δ A) {g : ℤ[X]} (hg : g.natDegree = n)
    (hsep : (g.map (Int.castRingHom ℚ)).Separable) {B : ℝ} (hB : ∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B)
    {a b : ℤ} (hab : IsCoprime a b) (kernel_nonzero : b * valuation_height_bounds_4.homogenized_polynomial_value g a b ≠ 0) :
    Real.exp (-(((n : ℝ) - 1 - δ) * A * (1 + B))) * max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 1 - δ) ≤
      (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value g a b).natAbs : ℝ) :=
  exp_neg_times_pow_bound_instance n δ A hn hδ hA (diophantine_approximation_from_f_condition (by omega) hF) g hg hsep B hB a b hab kernel_nonzero

theorem uniform_sieve_bound_implies_log_height_bound (h : uniform_sieve_bound_hypothesis) : uniform_batier_prop :=
  main_result_from_sieve_and_homogenization homogenized_is_homogeneous_instance bundle_3 homogenized_coefficient_height_bound_result homogenized_evaluation_formula_result height_one_spectrum_bundle opaque_theorem_7
    ring_of_integers_Q_properties_squarefree_value_density_3_3 h

theorem base_matrix_property (h : uniform_sieve_bound_hypothesis) : valuation_height_bounds_4.squarefree_value_density.squarefree_value_upper_bound_statement := uniform_height_bound_base_case (uniform_sieve_bound_implies_log_height_bound h)

theorem three_ideal_height_bound_as_theorem (h : uniform_sieve_bound_hypothesis) : valuation_height_bounds_4.three_ideal_height_bound :=
  resultant_lower_bound_implies_main_universally exp_neg_times_pow_bound_instance (uniform_sieve_bound_implies_log_height_bound h)

theorem uniform_sieve_bound_implies_squarefree_prime_values (h : uniform_sieve_bound_hypothesis) : valuation_height_bounds_4.squarefree_value_density.infinitely_many_squarefree_prime_values :=
  infinitely_many_prime_squarefree_values_squarefree_value_density_3_3 homogenized_is_homogeneous_instance bundle_3 homogenized_coefficient_height_bound_result homogenized_evaluation_formula_result height_one_spectrum_bundle opaque_theorem_7
    ring_of_integers_Q_properties_squarefree_value_density_3_3 separable_shifted_resultants_main no_three_term_arithmetic_progression_in_values_squarefree_value_density_3_3 namespace_bundle_proof infinitely_many_squarefree_values_main squarefree_bundle local_squarefree_mod_primes_from_imo1974 h

theorem uniform_sieve_bound_implies_squarefree_asymptotic (h : uniform_sieve_bound_hypothesis) : valuation_height_bounds_4.squarefree_value_density.squarefree_count_asymptotic := by
  intro f hsep
  obtain ⟨η, hη, C, hC⟩ := squarefree_counting_asymptotic_squarefree_value_density_3 homogenized_is_homogeneous_instance bundle_3 homogenized_coefficient_height_bound_result homogenized_evaluation_formula_result
    height_one_spectrum_bundle opaque_theorem_7 ring_of_integers_Q_properties_squarefree_value_density_3_3 separable_shifted_resultants_main no_three_term_arithmetic_progression_in_values_squarefree_value_density_3_3 namespace_bundle_proof counting_asymptotic_main_result
    (main_result_squarefree_value_density_3 main_result_67 (main_theorem_under_hypotheses_squarefree_value_density_3 main_result_67 bezout_derivative_condition_holds prime_bound_by_degree_main prime_power_bound_from_bezout_squarefree_value_density_3_2) subpolynomial_prime_factors_bound_result)
    squarefree_iff_k_free_two_instance (moebius_sum_implies_linear_counting_constant_polys moebius_divisors_identity) h f hsep
  refine ⟨η, hη, C, fun X hX => ?_⟩
  convert hC X hX using 4
  unfold valuation_height_bounds_4.squarefree_value_density.count_squarefree_values
  congr 1

end bounded_height_framework.squarefree_value_density_3
