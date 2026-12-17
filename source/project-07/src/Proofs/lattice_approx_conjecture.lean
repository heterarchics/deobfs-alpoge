module

public import Proofs.lattice_approximation
public import Proofs.matrix_conjugacy_lift
public import Proofs.modular_form_eigenvalue_bound

@[expose] public section

namespace valuation_height_bounds_4

theorem lattice_approximation_conjecture_instance : lattice_approximation_conjecture := by
  intro p hp l ring_equiv_mul_div_identity A₁ A₂ hA₁ hA₂ hs₁ hs₂ τ₁ τ₂ hτ₁ hτ₂ ψ hψ h_psi_eq_phi
  exact sl2z_matrix_congruence.lift_conjugacy_mod_p_to_integer_matrix hp.out ring_equiv_mul_div_identity hA₁ hA₂ hs₁ hs₂ hτ₁ hτ₂ hψ h_psi_eq_phi

theorem trace_zero_conjugation_property_instance : trace_zero_conjugation_property := by
  intro p hp l _ A hA hs τ hτ J c left_kernel_of_one_minus_eps hc a_prod_dvd_j a
  exact sl2z_matrix_congruence.modular_form_eigenvalue_bound hp.out hA hs hτ left_kernel_of_one_minus_eps hc a_prod_dvd_j a

end valuation_height_bounds_4
