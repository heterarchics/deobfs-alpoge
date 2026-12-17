import Proofs.span_submodule_heights
import Proofs.linear_indep_determinant
set_option autoImplicit false

open theta_abelian_variety_heights.P.linear_indep_span in
theorem theta_abelian_variety_heights.P.logHeight_sum_bound : theta_abelian_variety_heights.interpolation_basis_existence := by
  unfold theta_abelian_variety_heights.interpolation_basis_existence
  intro Z J _ f A B h
  exact from_avg f A B h
