import Proofs.exponential_bound_height_chain

namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework

namespace discriminant_house_bound

private theorem valuation_size_nonneg (F : Type) [Field F] [NumberField F] (x : NumberField.RingOfIntegers F) (B : ℝ)
    (hB : bounded_height_framework.height_bound_monomial_system.log_house x ≤ B) : 0 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + B := by
  have h1 := bounded_height_framework.height_bound_monomial_system.discriminant_log_bound_at_least_one_height_bound_monomial_system F
  have h2 : 0 ≤ bounded_height_framework.height_bound_monomial_system.log_house x := by
    unfold bounded_height_framework.height_bound_monomial_system.log_house
    exact Real.log_nonneg (le_max_left _ _)
  linarith

end discriminant_house_bound

theorem monotone_in_threshold_height_bound_chain_3 : discriminant_house_bound := by
  intro d q δ A A' hA hF F _ _ hd G hG hsq B hB a b hb h0 hh
  apply hF F hd G hG hsq B hB a b hb h0
  exact le_trans (mul_le_mul_of_nonneg_right hA (discriminant_house_bound.valuation_size_nonneg F (G.coeff 0) B (hB 0))) hh

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
