module
public import Proofs.mollifier_step_functions
public import Proofs.cone_construction_properties
public import Proofs.perm_group_action_commutes

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.local_map_group_equivariance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem construction_satisfies_property_local_map_group_equivariance (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    {E : product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) : is_nonpositive_on_special_set (w.parallel_set P n a E) := by
  unfold main_construction_data_additive_combinatorics_sieve.parallel_set
  split_ifs with h
  · have hN : is_nonpositive_on_special_set (mollifier_function_construction (w.sys P h) n a E) := (additive_combinatorics_sieve.Cone.cone_construction_is_cone (w.sys P h) ha).apply_satisfies E hE
    rw [zero_iff_projection_zero] at hN ⊢
    rw [← additive_combinatorics_sieve.map_commutes_with_additive_combinatorics_sieve_3, hN, Core.zero_probabilistic_independence_bounds]
  · intro q _
    simp

end additive_combinatorics_sieve.Field.field_galois_approximation.local_map_group_equivariance
