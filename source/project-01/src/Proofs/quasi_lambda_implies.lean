import Proofs.abelian_variety_heights
import Proofs.quadratic_form_cardinality
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.homogeneous_independent_count_bound (ql : theta_abelian_variety_heights.frobenius_degree_bound) : theta_abelian_variety_heights.property_with_bound := fun T _ q _ p h =>
  ⟨theta_abelian_variety_heights.P.bounded_zero_count.low p.1 (ql T q p).1 h, theta_abelian_variety_heights.P.bounded_zero_count.homogeneous_independent_count_bound p.1 (ql T q p).1 h p.2 (ql T q p).2.1⟩
