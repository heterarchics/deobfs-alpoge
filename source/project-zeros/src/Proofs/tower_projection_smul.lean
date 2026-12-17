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

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_operator_projection

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private theorem tower_transform_inverse {Γ : Type} [Fintype Γ] (θ : ℝ≥0) {X : product_finite_type → Γ} (hX : uniform_random_variable X)
    {v : w.A.M.F} (boolean_component_weight : stabilizer_of_coloring X v) :
    step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (v ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) = v := by
  obtain ⟨B, hB⟩ := convex_finset_sum_and_digit_independence.exists_basis_x hX
  have in_tsch_eval : stabilizer_of_coloring X (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := (fixed_set_of_cocycle_nonempty_closed X).1.smul θ _ (W_Z_satisfies_predicate hX.1)
  have hu : stabilizer_of_coloring X (v ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := (fixed_set_of_cocycle_nonempty_closed X).1.box _ boolean_component_weight _ in_tsch_eval
  rw [eq_G_minus hB hu θ, ← partition_block.Is.top (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hB]
  have base_result_concludes_main_package : B.top w.A.toadmissible_structure_entropy_decomposition_determinant ⊞₂ B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant = 0 := partition_block.top_relation B
  have hp : valid_params_probabilistic_independence_bounds (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) v :=
    modular_pair_constructions.top_apply_eq (modular_pair_constructions.is_implies_measurable hB boolean_component_weight)
  have h1 := (valid_params_probabilistic_independence_bounds.scalar_multiple_compatibility base_result_concludes_main_package hp 0 θ).2
  rw [zero_add, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right] at h1
  rw [h1]
  exact renaming_stabilizer_and_projections.projection_uniqueness (fixed_set_of_cocycle_nonempty_closed X).1 (fixed_set_of_cocycle_nonempty_closed X).2 boolean_component_weight (fun v _ => le_rfl) (norm_sq_eq_sq_norm _).ge

theorem smul_add_triangle_inequality {Γ : Type} [Fintype Γ] (y : approximation_data_field_sieve_construction w Γ) (K : ℝ≥0) :
    matrix_word_data.corner_distance_structure (matrix_word_data.scale_tower K (matrix_word_data.add (y.smul K) (approximation_data_field_sieve_construction.scaled_cycle K))) (y.smul K) 0 := by
  intro X hX
  have boolean_component_weight : stabilizer_of_coloring X ((y.smul K).Y X) := (y.smul K).fix X hX
  have h : (matrix_word_data.scale_tower K (matrix_word_data.add (y.smul K) (approximation_data_field_sieve_construction.scaled_cycle K))).Y X = (y.smul K).Y X :=
    tower_transform_inverse K hX boolean_component_weight
  rw [h, dist_self]

end spectral_character_approximation.Filter.filter_operator_projection
