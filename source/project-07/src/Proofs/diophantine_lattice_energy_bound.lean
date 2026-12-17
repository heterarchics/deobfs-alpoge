module
public import Proofs.fourier_height_bound
public import Proofs.lattice_point_energy_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.lattice_counting_energy_bound
open bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

theorem diophantine_approximation_bound_lattice_counting_energy_bound (hQ : gowers_count_monotonicity_and_subadditivity) (hD : sphere_quadruple_bounds) (hC : sumset_degeneracy_trichotomy) (hS : orthogonal_decomposition)
    (hT : epsilon_power_bound_case2) (hU : epsilon_power_bound_case3) (hP : vector_component_bounds) (hM : sumset_cauchy_schwarz_lemma) (K : ℕ → ℕ)
    (hK : four_dim_lattice_point_count_bound K) :
    four_dim_sumset_energy_bound fun n => ⌈3 + 3 * (K ⌈1 / (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * 4 ^ (1 / ((n : ℝ) + 1))⌉₊ :=
  hM _ (fourier_coefficient_bound_via_diophantine_quadruple_cases hQ hD hC hS hT hU _ (hP K hK))

end bounded_height_framework.divisor_bound_lattice_geometry.lattice_counting_energy_bound
