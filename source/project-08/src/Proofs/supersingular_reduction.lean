import Proofs.torsion_height_valuation_proof
import Proofs.non_cm_discriminant_height

namespace bounded_height_framework.prime_sum_bounded_measurable.weierstrass_torsion_effective_bounds

open valuation_height_bounds_4 bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

theorem non_cm_nonzero_discriminant_property : non_cm_and_nonzero_discriminant_valuation_height_bounds_5_2 := non_cm_and_nonzero_discriminant_valuation_height_bounds_5_3

theorem primes_3mod4_supersingular_reduction_condition : all_primes_3mod4_satisfy_supersingular_condition_modular_forms_eisenstein_galois_2 := all_primes_3mod4_satisfy_supersingular_condition_modular_forms_eisenstein_galois_3 p_torsion_product_number_field_result

theorem prime_specialization_for_rational_curve (W : WeierstrassCurve ℚ) (p : ℕ) (hΔ : W.Δ ≠ 0)
    (hj : ¬ IsIntegral ℤ (j_invariant_variant W)) (hp : p.Prime) (hB : bound 1 1 < p) : galois_rep_full_surjectivity W p :=
  rational_effective_bound_property_proof W p hΔ (non_cm_nonzero_discriminant_property.1 ℚ W hΔ hj) hp hB

end bounded_height_framework.prime_sum_bounded_measurable.weierstrass_torsion_effective_bounds
