module

public import Proofs.product_equivariance_map

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve)

structure structure_with_cell_distance_bound (sc : sieve_parameter_context) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends approximation_data_field_sieve_construction w (ZMod q) where
  cell : ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 → ∀ J : w.field_sieve_data sc Q a,
    ∀ (B : product_finite_type → ZMod Q) (X : product_finite_type → ZMod q), uniform_random_variable (fun o => (B o, X o)) →
      dist (J.Y (shift_label B (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) (Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ 1 / sc.T

end spectral_character_approximation
