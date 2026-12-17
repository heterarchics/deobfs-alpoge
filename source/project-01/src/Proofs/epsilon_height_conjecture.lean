module
public import Proofs.abc_conjecture_fermat
public import Proofs.valuation_discriminant_bounds_2
public import Proofs.valuation_order_properties_3
public import Proofs.valuation_order_laws
public import Proofs.valuation_log_index
public import Proofs.valuation_order_properties
public import Proofs.valuation_order_props
public import Proofs.fractional_discriminant_bound
public import Proofs.conjecture_b_implication

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds

private theorem epsilon_height_bound_conjunction_a (h_left_kernel_3 : valuation_divisibility_condition_valuation_height_bounds_5_2)
    (h_param_9 : divisibility_implies_local_bound) (global_height : global_height_bounds) (h_degenerate_bound : degenerate_curve_height_bound)
    (h_extra_37 : epsilon_bound_derivation) (hall_implies_abc : epsilon_approximation_implies_height_and_j_invariant_bounds) (hU : separating_polynomial_property_bounded_degree_variety_conjectures) :
    height_bound_with_delta ∧ j_invariant_height_bound_valuation_height_bounds_5_2 :=
  hall_implies_abc fun ε hε hε' d ↦
    let ⟨A, hA⟩ := hU ε hε d
    ⟨A, h_extra_37 d ε A hε hε' hA (h_param_9 h_left_kernel_3) global_height h_degenerate_bound⟩

private theorem epsilon_height_bound_conjunction_b (h_left_kernel_3 : valuation_divisibility_condition_valuation_height_bounds_5_2)
    (h_param_9 : divisibility_implies_local_bound) (global_height : global_height_bounds) (h_degenerate_bound : degenerate_curve_height_bound)
    (h_extra_37 : constant_bound_derivation) (hall_implies_abc : epsilon_approximation_implies_normalized_and_weierstrass_height_bounds) (hU : uniform_height_bound_exists_diophantine_approximation_height_bounds) :
    height_bound_normalized ∧ height_bound_on_weierstrass_curves :=
  hall_implies_abc fun ε hε hε' d ↦
    let ⟨C, hC⟩ := hU ε hε d
    ⟨C, h_extra_37 d ε C hε hε' hC (h_param_9 h_left_kernel_3) global_height h_degenerate_bound⟩

theorem main_theorem_implication_unconditional : main_theorem_parametrization_implies_height_bound := fun hU ↦
  (epsilon_height_bound_conjunction_a valuation_divisibility_condition_valuation_height_bounds_5_3 divisibility_implies_local_bound_trivial
    main_result_global_height_bounds degenerate_curve_height_bound_instance main_epsilon_bound_result conjecture_A_implies_opaque_properties hU).1

theorem conjecture_a_implies_b_unconditional : conjecture_a_implies_finite_sum_equivalence := fun hU ↦
  (epsilon_height_bound_conjunction_a valuation_divisibility_condition_valuation_height_bounds_5_3 divisibility_implies_local_bound_trivial
    main_result_global_height_bounds degenerate_curve_height_bound_instance main_epsilon_bound_result conjecture_A_implies_opaque_properties hU).2

theorem normalized_bound_implication_unconditional : normalized_bound_implies_uniform_height_bound := fun hU ↦
  (epsilon_height_bound_conjunction_b valuation_divisibility_condition_valuation_height_bounds_5_3 divisibility_implies_local_bound_trivial
    main_result_global_height_bounds degenerate_curve_height_bound_instance main_constant_bound_derivation main_conjecture_B_implication
    hU).1

theorem conjecture_b_implies_height_bound_unconditional : uniform_bound_implies_weierstrass_height_bound := fun hU ↦
  (epsilon_height_bound_conjunction_b valuation_divisibility_condition_valuation_height_bounds_5_3 divisibility_implies_local_bound_trivial
    main_result_global_height_bounds degenerate_curve_height_bound_instance main_constant_bound_derivation main_conjecture_B_implication
    hU).2

end valuation_height_bounds_3
