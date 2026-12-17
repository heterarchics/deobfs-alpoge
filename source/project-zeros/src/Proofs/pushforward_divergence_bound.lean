module

public import Proofs.tower_shift_distance_bound
public import Proofs.event_probability_bounds
public import Proofs.inner_product_boxplus_ops
public import Proofs.convex_finsum_properties
public import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting.pushforward_distance_error_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space

variable (A : matroid_structure_entropy_decomposition_determinant_3) {Γ Δ : Type}

theorem indep_pushforward_dist_bound {U : product_finite_type → Γ} {V : product_finite_type → Δ} (hUV : Indep U V) (f : A.M.F) :
    dist ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant U) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant V) (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V)) ^ 2 ≤
      2 * inner_product_form (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant U) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant V) - 2 * inner_product_form f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant V) := by
  have hU : Loc U := hUV.1
  have hV : Loc V := hUV.2.1
  have h_loc_pair_3 : Loc (shifted_pair U V) := modular_update_probability.loc_pair_fst_snd hU hV Prod.mk
  obtain ⟨hP, hP0⟩ := indep_pair_map_add_and_orthogonal (W := A.toadmissible_structure_entropy_decomposition_determinant) hUV
  have h_find_spec : norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V)) ^ 2 = H U + H V := by
    rw [hP, norm_sq_expansion, norm_sq_W_eq_H hU, norm_sq_W_eq_H hV, hP0]; ring
  have h_product_bound_3 : inner_product_form (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant U) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V)) = H U := by
    rw [inner_symm_normed_cone_structure]; exact inner_W_eq_H h_loc_pair_3 (indep_left _ _)
  have prime_lift : inner_product_form (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant V) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V)) = H V := by
    rw [inner_symm_normed_cone_structure]; exact inner_W_eq_H h_loc_pair_3 (indep_right _ _)
  have e1 := dist_sq_expansion_normed_cone_structure ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant U) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant V)
    (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V))
  have e2 := norm_sq_expansion (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant U) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant V)
  have eval_rename_sum_inr_eq_aeval_map := norm_sq_expansion f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant U)
  have bounded_rational_projection_from_linear_map := norm_sq_expansion f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V))
  have nonzero_weight_existence_main_implication_chains_2 := norm_sq_W_eq_H (W := A.toadmissible_structure_entropy_decomposition_determinant) hU
  have h_weight := norm_sq_W_eq_H (W := A.toadmissible_structure_entropy_decomposition_determinant) hV
  have i_two_ge_one := additive_pairing (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V)) (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant U) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant V)
  have alpha_plus_three_le_two_pow_i_two := additive_pairing (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V)) f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant U)
  have index_type_d_lower_bound_one := additive_pairing (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant U) f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V))
  have k_times_index_type_d_bounded_by := additive_pairing (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant V) f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V))
  have choice_cubic_bound := entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities.inner_op_left f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V))
  have c1 := inner_symm_normed_cone_structure ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant U) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant V) (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V))
  have c2 := inner_symm_normed_cone_structure (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V)) f
  have matrix_divisibility_implies_subspace_preservation := inner_symm_normed_cone_structure (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V)) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant U)
  have four_element_fin_vector := inner_symm_normed_cone_structure (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V)) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant V)
  have linear_bound_coefficient := inner_symm_normed_cone_structure (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant U) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant V)
  have main_result_9 := inner_symm_normed_cone_structure f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant U)
  have main_classification_result := inner_symm_normed_cone_structure f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant V)
  have secondary_classification_result := inner_symm_normed_cone_structure f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair U V))
  nlinarith

end spectral_character_approximation.jacobian_chart_compatibility_lifting.pushforward_distance_error_bounds
