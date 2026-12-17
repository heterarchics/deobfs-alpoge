module
public import Proofs.shear_matrix_equidistribution
import Proofs.convolution_measurable_entropy
import Proofs.probabilistic_independence_bounds_4
import Proofs.vojta_zmod_two_decomposition
import Proofs.convex_cone_partial_sums
import Proofs.kernel_equivariance_local
import Proofs.approximation_independence
import Proofs.finset_sum_pair_ops
import Proofs.equidistribution_independence
import Proofs.projection_renaming_subgroup
import Proofs.antipodal_normed_cone
import Proofs.normed_cone_structure
import Proofs.step_function_integration

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.normalization_structure.galois_compositum_lift.sieve_weight_fiber_structure

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ]

theorem integral_smul_commute (Z : product_finite_type → Γ) (c : ℝ≥0) (z : w.A.M.F) : preserves_truncation Z (c • z) = c • preserves_truncation Z z := by
  have hp := projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed Z).1 (fixed_set_of_cocycle_nonempty_closed Z).2 z
  have hp1 : stabilizer_of_coloring Z (preserves_truncation Z z) := hp.1
  have hp2 : inner_product_form z (preserves_truncation Z z) = norm_from_origin (preserves_truncation Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, stabilizer_of_coloring Z u → inner_product_form z u ≤ inner_product_form (preserves_truncation Z z) u := fun u hu => hp.2.2.1 u hu
  refine renaming_stabilizer_and_projections.projection_uniqueness (fixed_set_of_cocycle_nonempty_closed Z).1 (fixed_set_of_cocycle_nonempty_closed Z).2 ((fixed_set_of_cocycle_nonempty_closed Z).1.smul c _ hp1)
    (fun v boolean_component_weight => ?_) ?_
  · rw [normed_smul_metric_space.inner_smul_left_nnreal, normed_smul_metric_space.inner_smul_left_nnreal]
    exact mul_le_mul_of_nonneg_left (hp3 v boolean_component_weight) (NNReal.coe_nonneg c)
  · rw [normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.smul_invariant_dist, hp2]
    exact le_of_eq (by ring)

theorem tensored_eval_smul {X : product_finite_type → Γ} (hX : uniform_random_variable X) {u : w.A.M.F} (hu : stabilizer_of_coloring X u) (θ c : ℝ≥0) :
    step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant (c * θ) (c • u) = c • step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ u := by
  obtain ⟨B, hB⟩ := convex_finset_sum_and_digit_independence.exists_basis_x hX
  have hcu : stabilizer_of_coloring X (c • u) := (fixed_set_of_cocycle_nonempty_closed X).1.smul c _ hu
  rw [eq_G_minus hB hcu (c * θ), eq_G_minus hB hu θ, mul_smul, ← normed_smul_metric_space.smul_dist_add, integral_smul_commute]

theorem smul_pair_proportional (c θ : ℝ≥0) (y : approximation_data_field_sieve_construction w Γ) :
    corner_distance_structure (scale_tower (c * θ) (approximation_data_field_sieve_construction.smul c y)) (approximation_data_field_sieve_construction.smul c (scale_tower θ y)) 0 := by
  intro X hX
  show dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant (c * θ) (c • y.Y X)) (c • step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (y.Y X)) ≤ 0
  rw [tensored_eval_smul hX (y.fix X hX) θ c, dist_self]

end spectral_character_approximation.normalization_structure.galois_compositum_lift.sieve_weight_fiber_structure
