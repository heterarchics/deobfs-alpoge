import Proofs.weierstrass_torsion_bounds
import Proofs.weierstrass_main_conclusion
import Proofs.galois_decomposition
import Proofs.diophantine_center_subgroup

namespace bounded_height_framework.prime_sum_bounded_measurable.weierstrass_torsion_effective_bounds

open diophantine_approximation_height_bounds valuation_height_bounds_4 valuation_height_bounds_4.diophantine_approximation_and_torsion valuation_height_bounds_4.main_result_and_hypothesis_chain bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois NumberField Module Real

theorem combined_prime_polynomial_bound_conjecture : combined_conjecture_hypothesis :=
  opaque_main_conclusion_from_six_hypotheses existence_of_period_pair_valuation_height_bounds_5_3 weierstrass_parametrization_surjective_result_weierstrass_torsion_effective_bounds p_torsion_product_number_field_result lattice_norm_lower_bound_by_height_valuation_height_bounds_5_3
    galois_group_eigenvalue_or_contains_sl2 galois_image_classification_holds

theorem large_prime_galois_surjectivity_implies_full : large_prime_surjectivity_implies_full :=
  main_implication_chain_conclusion_valuation_height_bounds_5 weierstrass_points_galois_compatibility main_theorem_25 main_namespace_instance_valuation_height_bounds_5 elliptic_curve_height_bound_valuation_height_bounds_5_3

theorem explicit_bound_with_constant (d : ℕ) : extended_graph_type d (1 / 50) (tower_double_exp_weierstrass_torsion_effective_bounds d 49) := by
  have h := bounded_height_conjecture_tower_bound d 49
  norm_num at h ⊢
  exact h

theorem prime_upper_bound_weierstrass (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (hΔ : W.Δ ≠ 0) (h_span_insert : cm_by_integer_multiplication W) (hp : p.Prime) (hN : supersingular_reduction_condition W p) (c γ d : ℕ) (A : ℝ)
    (hγ : γ = 120) (hc : c = 10 ^ 700) (hd : finrank ℚ F = d)
    (hA : A = tower_double_exp_weierstrass_torsion_effective_bounds d 49) :
    (p : ℝ) ≤ security_parameter_bound + 2 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 50 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ :=
  conjunction_of_three_properties_weierstrass_torsion_effective_bounds.2.2 c γ d A (hc ▸ hγ ▸ combined_prime_polynomial_bound_conjecture.2) (hA ▸ explicit_bound_with_constant d) F hd W p hΔ h_span_insert hp hN

end bounded_height_framework.prime_sum_bounded_measurable.weierstrass_torsion_effective_bounds
