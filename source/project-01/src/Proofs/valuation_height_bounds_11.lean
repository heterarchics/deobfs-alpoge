module
public import Proofs.faltings_height_weierstrass

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds

theorem main_result_1_valuation_height_bounds_5 (hInt : inverse_cubic_norm_integrable_on_complex_curves) (h_last_component_16 : integrability_implies_archimedean_height_power_inequality) : archimedean_height_power_inequality :=
  h_last_component_16 hInt

theorem main_result_2_valuation_height_bounds_5 (hInt : integrability_of_sqrt_cubic_inverse_valuation_height_bounds_5_2) (h_last_component_16 : integrability_implies_height_lower_bound) :
    height_lower_bound_c4_c6 :=
  h_last_component_16 hInt

theorem lattice_norm_lower_bound_from_convolution (combined_height : convolution_identity_for_eisenstein_series) (h_transfer_property_2 : convolution_implies_lattice_norm_bound_valuation_height_bounds_5_2) :
    lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2 :=
  h_transfer_property_2 combined_height

theorem lattice_min_bound_from_height (combined_height : convolution_identity_for_eisenstein_series) (h_transfer_property_2 : convolution_implies_lattice_norm_bound_valuation_height_bounds_5_2)
    (h_change_vars : lattice_norm_implies_min_bound) : lattice_min_bound_by_height_valuation_height_bounds_5_2 :=
  h_change_vars (h_transfer_property_2 combined_height)

theorem main_result_with_divisibility_and_integrability (h_integrable_9 : inverse_cubic_norm_integrable_on_complex_curves) (h_height_inequality : integrability_implies_archimedean_height_power_inequality)
    (sqrt_cubic_integrability : integrability_of_sqrt_cubic_inverse_valuation_height_bounds_5_2) (height_lower_bound_2 : integrability_implies_height_lower_bound) (combined_height : convolution_identity_for_eisenstein_series)
    (h_transfer_property_2 : convolution_implies_lattice_norm_bound_valuation_height_bounds_5_2) (hDiv : prime_power_epsilon_bounds) (symplectic_faithful : abc_conjecture_implies_curve_height_bound)
    (h_multi_conclusion : conjecture_multi_conclusion) : abc_conjecture_implies_szpiro_consequences :=
  fun habc ↦ h_multi_conclusion (h_height_inequality h_integrable_9) (height_lower_bound_2 sqrt_cubic_integrability) (h_transfer_property_2 combined_height) hDiv (symplectic_faithful habc)

theorem composition_result_height_bound_log_1729 (h_integrable_9 : inverse_cubic_norm_integrable_on_complex_curves) (h_height_inequality : integrability_implies_archimedean_height_power_inequality)
    (hComp : conjecture_a_implies_b_valuation_height_bounds_5_3) : height_bound_log_1729_valuation_height_bounds_5_3 :=
  hComp (h_height_inequality h_integrable_9)

theorem auxiliary_bound_conjecture_height_inequality (h_left_kernel_3 : valuation_divisibility_condition_valuation_height_bounds_5_2) (h_param_9 : divisibility_implies_local_bound)
    (global_height : global_height_bounds) (h_degenerate_bound : degenerate_curve_height_bound) (h_height_bounds_2 : conjecture_height_spectrum_formula_valuation_height_bounds_5_2)
    (h_bound_69 : conjecture_main_chain) : conjecture_height_inequality_epsilon :=
  h_bound_69 (h_param_9 h_left_kernel_3) global_height h_degenerate_bound h_height_bounds_2

theorem combined_result_height_implies_bounds (h_integrable_9 : inverse_cubic_norm_integrable_on_complex_curves) (h_height_inequality : integrability_implies_archimedean_height_power_inequality)
    (hComp : conjecture_a_implies_b_valuation_height_bounds_5_3) (h_left_kernel_3 : valuation_divisibility_condition_valuation_height_bounds_5_2) (h_param_9 : divisibility_implies_local_bound)
    (global_height : global_height_bounds) (h_degenerate_bound : degenerate_curve_height_bound) (h_height_bounds_2 : conjecture_height_spectrum_formula_valuation_height_bounds_5_2)
    (h_bound_69 : conjecture_main_chain) (h_multi_conclusion : conjecture_implies_conjunction) : parametrization_bound_implies_height_upper_bounds :=
  (h_multi_conclusion (auxiliary_bound_conjecture_height_inequality h_left_kernel_3 h_param_9 global_height h_degenerate_bound h_height_bounds_2 h_bound_69)
    (composition_result_height_bound_log_1729 h_integrable_9 h_height_inequality hComp)).1

theorem combined_height_bound_result (h_integrable_9 : inverse_cubic_norm_integrable_on_complex_curves) (h_height_inequality : integrability_implies_archimedean_height_power_inequality)
    (hComp : conjecture_a_implies_b_valuation_height_bounds_5_3) (h_left_kernel_3 : valuation_divisibility_condition_valuation_height_bounds_5_2) (h_param_9 : divisibility_implies_local_bound)
    (global_height : global_height_bounds) (h_degenerate_bound : degenerate_curve_height_bound) (h_height_bounds_2 : conjecture_height_spectrum_formula_valuation_height_bounds_5_2)
    (h_bound_69 : conjecture_main_chain) (h_multi_conclusion : conjecture_implies_conjunction) : uniform_height_bound_implies_normalized_height_bounds :=
  (h_multi_conclusion (auxiliary_bound_conjecture_height_inequality h_left_kernel_3 h_param_9 global_height h_degenerate_bound h_height_bounds_2 h_bound_69)
    (composition_result_height_bound_log_1729 h_integrable_9 h_height_inequality hComp)).2

theorem integrality_topology_explicit_bound (h_integrable_9 : inverse_cubic_norm_integrable_on_complex_curves) (h_height_inequality : integrability_implies_archimedean_height_power_inequality)
    (hInt : abc_inequality_implies_abc_variant) (orthogonal_nilpotent_hyp : abc_implies_hall_with_radical) (h_left_kernel_3 : bounded_sixth_power_divisor)
    (h_extra_37 : hall_implies_curve_bound_valuation_height_bounds_5_2) (hTop : conjecture_conditional_result) : szpiro_explicit_bound_for_integral_curves :=
  hTop (h_height_inequality h_integrable_9) fun ε K hε hε' hK h ↦
    h_extra_37 ε K hε hε' hK h_left_kernel_3 (orthogonal_nilpotent_hyp ε K hε hε' hK (hInt ε K h))

theorem auxiliary_converse_equivalence_result (h_integrable_9 : inverse_cubic_norm_integrable_on_complex_curves) (h_height_inequality : integrability_implies_archimedean_height_power_inequality)
    (h_height_bound_44 : height_bound_via_j_invariant_valuation_height_bounds_5_3) (symplectic_faithful : conjecture_hypothesis_chain) (h_coprime_weierstrass : conjecture_coprime_weierstrass_existence)
    (coprime_implies_result : conjecture_coprime_implies_result) : szpiro_conjecture_implies_abc_conjecture :=
  fun h ↦ coprime_implies_result h_coprime_weierstrass (symplectic_faithful (h_height_inequality h_integrable_9) h_height_bound_44 h)

theorem abc_szpiro_equivalence (poincare_modular_map : abc_conjecture_implies_szpiro_consequences) (h_reverse : szpiro_conjecture_implies_abc_conjecture) :
    full_assumptions_bundle_extended ↔ szpiro_conjecture_valuation_height_bounds_5 :=
  ⟨fun h ↦ (poincare_modular_map h).1, h_reverse⟩

theorem weierstrass_height_equals_lattice_min (h_fiber_count : weierstrass_p_surjectivity_and_fiber_structure) (h_change_vars : surjectivity_implies_height_equals_lattice_min_valuation_height_bounds_5_3) :
    height_equals_lattice_min :=
  h_change_vars h_fiber_count

theorem composition_height_bound_result (h_integrable_9 : inverse_cubic_norm_integrable_on_complex_curves) (h_height_inequality : integrability_implies_archimedean_height_power_inequality)
    (h_height_bound_44 : height_bound_via_j_invariant_valuation_height_bounds_5_3) (hComp : conjecture_chain_a_b_c) : conjecture_height_bound_with_constant :=
  hComp (h_height_inequality h_integrable_9) h_height_bound_44

end valuation_height_bounds_3
