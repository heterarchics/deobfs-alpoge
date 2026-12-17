module
public import Proofs.weierstrass_sequence_bounds
public import Proofs.epsilon_height_conjecture
public import Proofs.abc_szpiro_equivalence
public import Proofs.diophantine_weierstrass_bound
public import Proofs.coprime_weierstrass_curve

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds

private theorem epsilon_K_implication :
    ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → abc_inequality ε K → curve_coefficient_bound_via_hall ε K :=
  fun ε K hε hε' hK h ↦ height_main_theorem_valuation_height_bounds_5 ε K hε hε' hK weierstrass_bounded_sixth_power_divisor
    (abc_conjecture_implies_hall_with_radical ε K hε hε' hK (main_abc_result ε K h))

private theorem height_inequality_epsilon_conjecture : conjecture_height_inequality_epsilon :=
  auxiliary_bound_conjecture_height_inequality valuation_divisibility_condition_valuation_height_bounds_5_3 divisibility_implies_local_bound_trivial main_result_global_height_bounds
    degenerate_curve_height_bound_instance conjecture_height_spectrum_formula_valuation_height_bounds_5_3 conjecture_main_height_chain_valuation_height_bounds_5_2

private theorem height_bound_log_1729_valuation_height_bounds_5_2 : height_bound_log_1729_valuation_height_bounds_5_3 :=
  composition_result_height_bound_log_1729 weierstrass_inverse_norm_integrability integrability_implies_power_inequality weierstrass_conjecture_a_implies_b_instance

theorem conditional_result_4 (h : two_hypotheses_imply_conclusion_a) : cubic_diophantine_sequence_bound :=
  h main_abc_result abc_implies_hall_conjecture

theorem implication_a_sequence_result_b (h : two_hypotheses_imply_conclusion_b) : max_triple_sequence_bound :=
  h main_abc_result abc_conjecture_implies_hall_with_radical

theorem implication_b_sequence_result_c (h : four_hypotheses_imply_conclusion) : weierstrass_max_coefficient_sequence_bound :=
  h main_abc_result abc_conjecture_implies_hall_with_radical weierstrass_bounded_sixth_power_divisor height_main_theorem_valuation_height_bounds_5

theorem implication_c_sequence_result_d (symplectic_faithful : four_hypotheses_imply_conclusion) (h : single_hypothesis_yields_conjunction) :
    weierstrass_discriminant_sequence_bound :=
  (h (implication_b_sequence_result_c symplectic_faithful)).1

theorem four_hypotheses_imply_single_sequence_result_e (symplectic_faithful : four_hypotheses_imply_conclusion) (h : single_hypothesis_yields_conjunction) :
    weierstrass_coefficient_bounding_sequence_property :=
  (h (implication_b_sequence_result_c symplectic_faithful)).2

theorem single_hypothesis_imply_single_sequence_result_f (h : single_hypothesis_implies_conclusion_prop) : weierstrass_log_height_sequence_bound :=
  h szpiro_explicit_bound_thm

theorem epsilon_bound_imply_single_sequence_result_g (h : epsilon_K_bound_implies_conclusion_prop) : weierstrass_period_lower_sequence_bound :=
  h (main_result_2_valuation_height_bounds_5 main_result_integrability_of_sqrt_cubic_inverse main_result_40)
    (lattice_norm_lower_bound_from_convolution eisenstein_series_convolution_identity convolution_implies_lattice_norm_bound_valuation_height_bounds_5_3) epsilon_K_implication

theorem divisor_bound_and_hypotheses_imply_single_sequence_result_h (hDiv : divisor_count_upper_bound_valuation_height_bounds_5_2) (symplectic_faithful : four_hypotheses_imply_conclusion)
    (h : divisor_bound_hypothesis_imply_conclusion_prop) : weierstrass_prime_factor_count_sequence_bound :=
  h hDiv (implication_b_sequence_result_c symplectic_faithful)

theorem four_hypotheses_imply_double_sequence_result_a (h : four_hypotheses_imply_epsilon_bound_prop) : double_sequence_result_a :=
  h main_epsilon_bound_result (divisibility_implies_local_bound_trivial valuation_divisibility_condition_valuation_height_bounds_5_3) main_result_global_height_bounds
    degenerate_curve_height_bound_instance

theorem four_hypotheses_imply_double_sequence_result_b (h : four_hypotheses_imply_constant_bound_prop) :
    double_sequence_result_b :=
  h main_constant_bound_derivation (divisibility_implies_local_bound_trivial valuation_divisibility_condition_valuation_height_bounds_5_3) main_result_global_height_bounds
    degenerate_curve_height_bound_instance

theorem two_hypotheses_imply_double_sequence_result_c (h : two_hypotheses_imply_conclusion_e_prop) : double_sequence_result_c :=
  h height_inequality_epsilon_conjecture height_bound_log_1729_valuation_height_bounds_5_2

theorem two_hypotheses_imply_bounded_function_properties (h : two_hypotheses_imply_bounded_function_prop) :
    bounded_function_yields_two_properties_valuation_height_bounds_5_3 :=
  h height_inequality_epsilon_conjecture height_bound_log_1729_valuation_height_bounds_5_2

theorem implication_l_valuation_height_bounds_5 (h_implication_valuation : four_hypotheses_imply_epsilon_bound_prop)
    (h : computable_binary_implies_property_via_construction) : bounded_function_yields_single_property_valuation_height_bounds_5_3 :=
  fun A hA ↦ h A (four_hypotheses_imply_double_sequence_result_a h_implication_valuation A hA).2

theorem implication_m_valuation_height_bounds_5 (h_change_vars : weierstrass_curve_height_bound_valuation_height_bounds_5_3) (intro_5 : main_implication_chain_valuation_height_bounds_5_2)
    (h : diophantine_implies_effective_bound_valuation_height_bounds_5_3) : effective_bound_for_all_growth_functions :=
  h (intro_5 main_coprime_sum_curve_existence opaque_power_inequality h_change_vars)

end valuation_height_bounds_3
