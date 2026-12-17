import Proofs.tower_growth_monotonicity

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

theorem bounded_solution_existence_composition : bounded_solution_existence_height_and_lattice_definitions double_factorial_bound_height_and_lattice_definitions auxiliary_parameter_T := fun N M c u0 hc hu => by
  obtain ⟨h0, h⟩ := property_of_A_C_height_and_lattice_definitions_2 double_exponential_tower_bound two_times_cube vanishing_bound_uniform_instance relation_property_instance
    N M c u0 hc hu
  have h1 := growth_bound_monotonicity.final_bound_le_auxiliary_parameter N M
  unfold final_bound_acn at h1
  have hB : cumulative_bound_sum double_exponential_tower_bound two_times_cube N M ≤ auxiliary_parameter_T N M :=
    (Nat.le_add_right _ _).trans h1
  exact ⟨h0, fun k k' hk hk' => h k k' (hB.trans_lt hk) (hB.trans_lt hk')⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
