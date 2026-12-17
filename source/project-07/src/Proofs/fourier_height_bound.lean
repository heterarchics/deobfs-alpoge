module
public import Proofs.diophantine_fourier_bound
public import Proofs.fourier_sphere_moment_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.hensel_lift_transcendence
open bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

theorem height_bound_with_constant_fourier_sphere_cardinality_bounds (hQ : gowers_count_monotonicity_and_subadditivity) (hD : sphere_quadruple_bounds) (hC : sumset_degeneracy_trichotomy) (hS : orthogonal_decomposition) (hT : epsilon_power_bound_case2)
    (hU : epsilon_power_bound_case3) (hN : kernel_nonnegativity) (hL : cardinality_Lp_bounds) (C : ℝ → ℝ) (hP : diophantine_quadruple_condition C) :
    four_dimensional_bounded_p (fun ε => 3 + 3 * C ε * 4 ^ ε) := by
  have hE := fourier_coefficient_bound_via_diophantine_quadruple_cases hQ hD hC hS hT hU C hP
  exact hL _ (hN _ hE) hE

end bounded_height_framework.divisor_bound_lattice_geometry.hensel_lift_transcendence
