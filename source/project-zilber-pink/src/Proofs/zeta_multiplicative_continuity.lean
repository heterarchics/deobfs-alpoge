import Proofs.prime_power_smooth_sieve

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

theorem zeta_multiplicative_continuity_property : character_sum_properties := by
  intro A d n W P hP
  have left_kernel_of_one_minus_eps : (0 : ℝ) ≤ W.J := by linarith [W.h_growth_conditions_2.U36_one_plus_U_bound]
  obtain ⟨-, h, h'⟩ := prime_power_bound_smooth_number_sieve_bounds left_kernel_of_one_minus_eps hP
  obtain ⟨𝒥, jacket_instance, -⟩ := W.good_set_exists.derivation_orbit_set
  have eq := (jacket_instance P h h').2
  have B := W.coproduct_filter_object P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact weighted_sum_bound_measure_minkowski_constructions (𝒥 P h h') (nat_ceil_pow W.b W.J) (inv_sq_bounds W.good_set_exists.cubic_growth_bound) fun x hx =>
      ⟨(W.good_set_exists.mem x hx).1, (W.good_set_exists.mem x hx).2.trans (by exact_mod_cast le_nat_ceil_pow)⟩
  · refine (B.Z_satisfies_relation E a hE).trans (le_of_eq ?_)
    simp only [main_construction_data_additive_combinatorics_sieve.def_sieve_inequality_chain_bounds_4]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

end bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve
