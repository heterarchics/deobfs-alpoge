import Proofs.diophantine_sieve_data

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

private theorem prime_power_bound_sieve_inequality_chain_bounds_2 {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ prime_finset_from_J J) :
    J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem zeta_multiplicative_continuity_property : character_sum_properties := by
  intro A d n W P hP
  have left_kernel_of_one_minus_eps : (0 : ℝ) ≤ W.J := by linarith [W.h_growth_conditions_2.U36_one_plus_U_bound]
  obtain ⟨h, h'⟩ := prime_power_bound_sieve_inequality_chain_bounds_2 left_kernel_of_one_minus_eps hP
  obtain ⟨𝒥, jacket_instance, -⟩ := W.good_set_exists.derivation_orbit_set
  have eq := (jacket_instance P h h').2
  have B := W.coproduct_filter_object P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact weighted_sum_bound_measure_minkowski_constructions (𝒥 P h h') (nat_ceil_pow W.b W.t) (inv_sq_bounds W.good_set_exists.cubic_growth_bound) fun x hx =>
      ⟨(W.good_set_exists.mem x hx).1, (W.good_set_exists.mem x hx).2.trans (by exact_mod_cast le_nat_ceil_pow)⟩
  · refine (B.Z_satisfies_relation E a hE).trans (le_of_eq ?_)
    simp only [main_construction_data_additive_combinatorics_sieve.def_sieve_inequality_chain_bounds_4]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

end bounded_height_framework.E.diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve
