import Proofs.theta_abelian_heights
import Proofs.symplectic_lattice_structure
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.polarization_existence_assertion : theta_abelian_variety_heights.polarization_existence_theta_abelian_variety_heights := fun _ _ _ k h i => by
  obtain ⟨e, f, n, T, a, b, c, t, p⟩ := theta_abelian_variety_heights.P.symplectic_basis_from_hermitian_form.from_avg k h i
  exact ⟨_, _, n, b, a, c, by simpa only [t] using p⟩
