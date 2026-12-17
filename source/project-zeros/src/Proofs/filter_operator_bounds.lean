module
public import Proofs.shear_matrix_equidistribution
import Proofs.convolution_measurable_entropy
import Proofs.vojta_zmod_two_decomposition
import Proofs.convex_cone_partial_sums
import Proofs.kernel_equivariance_local
import Proofs.approximation_independence
import Proofs.equidistribution_independence
import Proofs.projection_renaming_subgroup
import Proofs.normed_cone_structure
import Proofs.lattice_eval_orthogonal

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_operator_projection

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private theorem mfs_homogeneity {Γ : Type} (X : product_finite_type → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    preserves_truncation X (K • z) = K • preserves_truncation X z := by
  have hc := fixed_set_of_cocycle_nonempty_closed (X := w.A.M.F) X
  have hp := projection_properties_probabilistic_independence_bounds_3 hc.1 hc.2 z
  refine renaming_stabilizer_and_projections.projection_uniqueness hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [inner_smul_left_nnreal, inner_smul_left_nnreal]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [norm_smul_nnreal, smul_invariant_dist, show preserves_truncation X z = katet_metric_space.proj {y | stabilizer_of_coloring X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

private theorem filter_operator_scaled_identity {Γ : Type} [Fintype Γ] {X : product_finite_type → Γ} (hX : uniform_random_variable X) {v : w.A.M.F}
    (boolean_component_weight : stabilizer_of_coloring X v) (K : ℝ≥0) :
    step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant K (K • v) = K • step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 v := by
  obtain ⟨B, hB⟩ := convex_finset_sum_and_digit_independence.exists_basis_x hX
  have h_box_count_ineq : stabilizer_of_coloring X (K • v) := (fixed_set_of_cocycle_nonempty_closed X).1.smul K _ boolean_component_weight
  rw [eq_G_minus hB h_box_count_ineq K, eq_G_minus hB boolean_component_weight 1, one_smul, ← smul_dist_add, mfs_homogeneity]

private theorem filter_operator_basis_orthogonality {Γ : Type} [Fintype Γ] {X : product_finite_type → Γ} {B : partition_block} (hB : B.Is X) {u : w.A.M.F}
    (hu : stabilizer_of_coloring X u) : inner_product_form u (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) = -inner_product_form u (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := by
  have hk := partition_block.predicate_implies_measure_equality (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (modular_pair_constructions.is_implies_measurable hB hu)
  have h := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization (partition_block.top_relation (W := w.A.toadmissible_structure_entropy_decomposition_determinant) B) u).1 hk
  rw [partition_block.Is.top hB] at h
  linarith

theorem filter_operator_approximation_bound {Γ : Type} [Fintype Γ] (u v : approximation_data_field_sieve_construction w Γ) (K : ℝ≥0) {δ₃ h_complexity_nn : ℝ}
    (h₃ : matrix_word_data.y_common_value (matrix_word_data.scale_tower 1 v) ≤ δ₃)
    (h₄ : ∀ X : product_finite_type → Γ, uniform_random_variable X → inner_product_form (u.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) - h_complexity_nn ≤ inner_product_form (u.Y X) (v.Y X)) :
    matrix_word_data.corner_distance_structure (matrix_word_data.scale_tower K (matrix_word_data.add (v.smul K) u)) u
      (√(2 * K * h_complexity_nn + 2 * K * δ₃ * matrix_word_data.y_common_value u + (K : ℝ) ^ 2 * δ₃ ^ 2)) := by
  intro X hX
  obtain ⟨B, hB⟩ := convex_finset_sum_and_digit_independence.exists_basis_x hX
  have hu : stabilizer_of_coloring X (u.Y X) := u.fix X hX
  have boolean_component_weight : stabilizer_of_coloring X (v.Y X) := v.fix X hX
  have h_box_count_ineq : stabilizer_of_coloring X (K • v.Y X) := (fixed_set_of_cocycle_nonempty_closed X).1.smul K _ boolean_component_weight
  have hy : stabilizer_of_coloring X (K • v.Y X ⊞₂ u.Y X) := (fixed_set_of_cocycle_nonempty_closed X).1.box _ h_box_count_ineq _ hu
  show dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant K (K • v.Y X ⊞₂ u.Y X)) (u.Y X) ≤ _
  set c := step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant K (K • v.Y X ⊞₂ u.Y X)
  have norm_sq_eq_3 : matrix_word_data.y_common_value u = norm_from_origin (u.Y X) := matrix_word_data.y_common_value_witness u X hX
  have hn1 : matrix_word_data.y_common_value (matrix_word_data.scale_tower 1 v) = norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 (v.Y X)) :=
    matrix_word_data.y_common_value_witness (matrix_word_data.scale_tower 1 v) X hX
  have hd : dist c (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant K (K • v.Y X)) ≤ norm_from_origin (u.Y X) := by
    refine (flow_is_contraction (hy.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hX.1) (h_box_count_ineq.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hX.1) K).trans (le_of_eq ?_)
    rw [dist_comm, dist_op_right]
  have hK0 : (0 : ℝ) ≤ K := K.2
  have n_cast_ne_zero : norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant K (K • v.Y X)) ≤ K * δ₃ := by
    rw [filter_operator_scaled_identity hX boolean_component_weight K, norm_smul_nnreal]
    exact mul_le_mul_of_nonneg_left (hn1 ▸ h₃) hK0
  have hnc : norm_from_origin c ≤ norm_from_origin (u.Y X) + K * δ₃ := by
    have e : ∀ x : w.A.M.F, norm_from_origin x = dist 0 x := fun x => by
      rw [← dist_op_right (0 : w.A.M.F) x, midpoint_zero_left]
    rw [e, e] at *
    have := dist_triangle (0 : w.A.M.F) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant K (K • v.Y X)) c
    rw [dist_comm (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant K (K • v.Y X)) c] at this
    linarith
  have hip : norm_from_origin (u.Y X) ^ 2 - K * h_complexity_nn ≤ inner_product_form c (u.Y X) := by
    have h1 := (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed (X := w.A.M.F) X).1 (fixed_set_of_cocycle_nonempty_closed X).2
      (K • v.Y X ⊞₂ u.Y X ⊞₂ K • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)).2.2.1 _ hu
    have hce : c = preserves_truncation X (K • v.Y X ⊞₂ u.Y X ⊞₂ K • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) := eq_G_minus hB hy K
    rw [hce]
    refine le_trans ?_ h1
    rw [inner_symm_normed_cone_structure]
    have h2 := additive_pairing (u.Y X) (K • v.Y X ⊞₂ u.Y X) (K • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)
    have h3 := additive_pairing (u.Y X) (K • v.Y X) (u.Y X)
    rw [inner_smul_right_normed_cone_structure] at h2 h3
    rw [norm_sq_eq_sq_norm] at h3
    rw [filter_operator_basis_orthogonality hB hu] at h2
    have h5 := h₄ X hX
    nlinarith [mul_le_mul_of_nonneg_left h5 hK0]
  have h_x0_not_in_image : 0 ≤ norm_from_origin c := norm_nonneg_normed_cone_structure_3 c
  have hsq : norm_from_origin c ^ 2 ≤ (norm_from_origin (u.Y X) + K * δ₃) ^ 2 := pow_le_pow_left₀ h_x0_not_in_image hnc 2
  have hds := dist_sq_expansion_normed_cone_structure c (u.Y X)
  have log_bound_8 : dist c (u.Y X) ^ 2 ≤
      2 * K * h_complexity_nn + 2 * K * δ₃ * matrix_word_data.y_common_value u + (K : ℝ) ^ 2 * δ₃ ^ 2 := by
    rw [hds, norm_sq_eq_3]
    nlinarith
  exact Real.le_sqrt_of_sq_le log_bound_8

end spectral_character_approximation.Filter.filter_operator_projection
