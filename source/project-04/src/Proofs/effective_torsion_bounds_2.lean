import Proofs.large_prime_surjectivity
import Proofs.j_height_lattice_bound
import Proofs.weierstrass_main_conclusion
import Proofs.diophantine_center_subgroup
import Proofs.j_invariant_torsion_3

namespace bounded_height_framework.prime_sum_bounded_measurable.effective_torsion_bounds

open diophantine_approximation_height_bounds valuation_height_bounds_4 valuation_height_bounds_4.entropy_structure valuation_height_bounds_4.diophantine_approximation_and_torsion valuation_height_bounds_4.main_result_and_hypothesis_chain Module NumberField

theorem helper_proposition_holds : existence_modular_data :=
  main_theorem_conclusion_j_invariant_torsion p_adjointness_conjecture_holds fourier_analytic_identities_hold j_invariant_six_properties_conjunction.1 j_invariant_six_properties_conjunction.2.1 j_invariant_six_properties_conjunction.2.2.2.2.2
    liu_zhang_bound_statement_holds lift_count_lower_bound orbit_height_sum_bound_valuation_height_bounds_5_3 sigma_log_exp_sum_bound_valuation_height_bounds_5_2
    j_invariant_six_properties_conjunction.2.2.1

theorem bound_holds_for_10pow700_and_120 : prime_polynomial_bound_in_height (10 ^ 700) 120 :=
  (opaque_main_conclusion_from_six_hypotheses existence_of_period_pair_valuation_height_bounds_5_3 weierstrass_parametrization_surjective_holds p_torsion_product_number_field_valuation_height_bounds_5_2
    diophantine_approximation_and_torsion.lattice_norm_lower_bound_by_height_valuation_height_bounds_5_3 galois_group_eigenvalue_or_contains_sl2 galois_image_classification_holds).2

def tower_double_exp_effective_torsion_bounds (d : ℕ) : ℕ := 2 ^ 2 ^ (17500 * 2 ^ d)

def degree_bound_recursion (B : ℕ → ℕ) (d : ℕ) : ℕ := 1000 * B (60 * d ^ 2) + tower_double_exp_effective_torsion_bounds d ^ 600

theorem tower_double_exp_monotone : Monotone tower_double_exp_effective_torsion_bounds := fun _ _ h =>
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h)))

theorem tower_double_exp_lower_bound (d : ℕ) : 10 ^ 30 * d ^ 7 ≤ tower_double_exp_effective_torsion_bounds d := by
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  calc 10 ^ 30 * d ^ 7 = 10 ^ 30 * d ^ 6 * d := by ring
    _ ≤ 10 ^ 54 * d ^ 6 * 2 ^ d := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hd.le
    _ ≤ tower_double_exp_effective_torsion_bounds d := lift_exp_bound (by omega)

theorem composite_bound_property_under_hypotheses (h0 : main_hypothesis_bundle_j_invariant_torsion_3) (h1 : discriminant_log_bound_j_invariant_torsion) (h2 : main_torsion_bound_theorem)
    (h3 : main_statement_implication) (h4 : anti_commuting_matrix_cover) (h5 : frame_existence_j_invariant_torsion_3) (reduction_coordinate_height_dichotomy : galois_descent_bound_j_invariant_torsion_2)
    (h7 : ramified_prime_galois_split) (z_sub_x_ne_zero : main_theorem_conditional_j_invariant_torsion) (B : ℕ → ℕ) (hB : add_order_bound_j_invariant_torsion B) :
    torsion_bound_from_degree (degree_bound_recursion B) :=
  h2 (h0 p_torsion_product_number_field_valuation_height_bounds_5_2 scaled_affine_isomorphism galois_group_eigenvalue_or_contains_sl2 galois_image_classification_holds)
    h1 (z_sub_x_ne_zero h5 h7 reduction_coordinate_height_dichotomy h4 (h3 helper_proposition_holds)) height_bound_under_conditions_valuation_height_bounds_5_2
    (height_lower_bound_from_upper_valuation_height_bounds_5_2 height_bound_from_small_prime_sums_instance) bound_holds_for_10pow700_and_120
    (fun F _ _ W p hΔ hp h5 hN =>
      have hs := namespace_self_reference F W p hp h5 hN
      ⟨hs, by simpa [constant_eighty] using height_bound_property_C_at_eighty F W p hΔ hp (by omega) hs⟩)
    tower_double_exp_effective_torsion_bounds B tower_double_exp_monotone (fun d => ⟨tower_double_exp_lower_bound d, tower_bound_nat_instance d⟩) hB

theorem shifted_bound_preserves_effective_property {B : ℕ → ℕ} (h : torsion_bound_from_degree B) :
    effective_bound_property fun d _ => B d + 20 := fun F _ _ W p hΔ h_span_insert hp hB hD =>
  large_prime_surjectivity_holds F W p hΔ hp (le_trans (Nat.le_add_left _ _) hB.le) hD
    (h F W p hΔ h_span_insert hp (lt_of_le_of_lt (Nat.le_add_right _ _) hB))

end bounded_height_framework.prime_sum_bounded_measurable.effective_torsion_bounds
