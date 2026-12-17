import Proofs.weierstrass_torsion_isomorphism
import Proofs.abc_inequality_effective_bound

open bounded_height_framework.prime_sum_bounded_measurable.effective_torsion_bounds

theorem bounded_height_framework.prime_sum_bounded_measurable.effective_torsion_bounds.double_exponential_fermat_property {k l : ℕ} (hk : 12 * 5 + 90 = k) (hl : k + 11 = l) :
    weierstrass_torsion_reduction_property (2 ^ 2 ^ l) ∧ isomorphic_pointwise_condition (2 ^ 2 ^ l) :=
  isolate_and_congruence_for_150 hk hl

theorem ferat161_weierstrass_torsion_reduction : weierstrass_torsion_reduction_property (2 ^ 2 ^ 161) :=
  (double_exponential_fermat_property (k := 150) (l := 161) (by norm_num) (by norm_num)).1

theorem fermat161_isomorphic_pointwise_condition : isomorphic_pointwise_condition (2 ^ 2 ^ 161) :=
  (double_exponential_fermat_property (k := 150) (l := 161) (by norm_num) (by norm_num)).2
