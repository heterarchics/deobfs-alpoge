import Proofs.tower_factorial_bounds
import Proofs.number_field_counting_bounds_3
import Proofs.number_field_counting_bounds_2
import Proofs.number_field_counting
import Proofs.number_field_counting_bounds
import Proofs.ramified_prime_discriminant
import Proofs.discriminant_ramification
import Proofs.number_field_discriminant_count
import Proofs.number_field_counting_index_bound
import Proofs.adjoin_simple_root
import Proofs.number_field_counting_instance
import Proofs.exponential_cardinality_bound
import Proofs.different_ideal_discriminant
import Proofs.normal_closure_galois
import Proofs.cycle_type_frobenius_lift
import Proofs.inertia_ramification
import Proofs.discriminant_prime_divisibility
import Proofs.galois_root_bounds

section

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.number_field_counting_bounds minimal_poly_height_bounds.number_field_counting_bounds_2

theorem bound_properties_from_count (k : main_hypotheses_bundle_variable_elimination_step_group) (count : number_field_counting_bounds_2.cardinality_bound_property_number_field_counting_bounds_2 bound_function_n_c_g) :
    bound_properties_conjunction := by
  have core := number_field_counting_bounds_2.number_field_ramified_primes_bound _ valuation_radical_condition.galois_discriminant_divisibility.main_theorem_8
      (number_field_counting_bounds_2.main_hypothesis_bundle number_field_counting_bounds_2.degree_shift_formula _ k.discriminant k.generated count)
  have h : ramification_counting bound_function_d_g := fun d g m hm =>
    bounded_model_framework.density_monotone_subset (core d g m hm) subset_rfl
        (minimal_poly_height_bounds.mul_rpow_le_of_le (bound_comparison_properties_main.1 d g) (Nat.cast_nonneg m) _)
  exact ⟨h, number_field_counting_bounds_2.ramified_primes_implies_exact_discriminant_counting _ h, number_field_counting_bounds_2.number_field_counting_exact_implies_disc_bound _
      (number_field_counting_bounds_2.ramified_primes_implies_exact_discriminant_counting _ h),
    number_field_counting_bounds_2.number_field_counting_index_bound_number_field_counting_bounds_2 _ (valuation_radical_condition.galois_discriminant_divisibility.main_implication_chain_holds_galois_discriminant_divisibility
        valuation_radical_condition.galois_discriminant_divisibility.main_theorem_3 valuation_radical_condition.galois_discriminant_divisibility.galois_discriminant_divisibility_placeholder) h,
            fun d l g hl K _ _ hK =>
      (number_field_counting_bounds_2.main_theorem_instance_number_field_counting_bounds_2 _ (number_field_counting_bounds_2.bounded_cardinality_counting_ramified_primes _
          valuation_radical_condition.galois_discriminant_divisibility.adjoin_discriminant_prime_divisibility valuation_radical_condition.galois_discriminant_divisibility.galois_theory_main_root_ratio_bound h) d
              l g hl K hK).trans
        (minimal_poly_height_bounds.mul_rpow_le_of_le (bound_comparison_properties_main.2 d l g) (abs_nonneg _) _)⟩

theorem bound_properties_from_s (k : main_hypotheses_bundle_variable_elimination_step_group) (s : hypotheses_bundle_dual_number_product_coefficients) (normalized_weyl_element : witt_vector_height_assembly.hensel_lift_transcendence.main_theorem_statement_hensel_lift_main_2) :
    bound_properties_conjunction :=
  have chain_indicator := s.chain_indicator k.f_is_additive k.short
      (s.frames s.cut (s.step s.constraint_poly_hensel_lift_transcendence (s.power_param k.prime_count_in_range) k.mono s.height normalized_weyl_element))
  have linear := s.linear k.f_is_additive (s.speed k.f_is_additive k.roots.dual k.roots.product k.roots.separation
    k.roots.vector (s.cone_zero_set_characterization k.f_is_additive (k.roots.roots k.f_is_additive)))
  bound_properties_from_count k (second_bound_properties_holds k.trivial_index_instantiation linear
    (s.span_equality_bound_via_cubic_exp k.roots.chain_from_atTop_convergence k.roots.dual_product_coeff k.roots.split
    (s.integral k.card_fin_option_le_nq k.radical k.roots.chain_from_atTop_convergence k.roots.strict))
        (s.count s.avoid s.cells (s.cluster k.f_is_additive chain_indicator s.main_result_29)))

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
