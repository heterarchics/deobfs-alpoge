module
public import Proofs.field_element_sum_def
public import Proofs.field_isometry_surjection
public import Proofs.galois_ideal_short_vector
public import Proofs.approximate_point_existence
public import Proofs.lipschitz_bilinear_nonnegativity
public import Proofs.group_action_independence
public import Proofs.convex_cone_partial_sums
public import Proofs.independent_uniform_measure
public import Proofs.entropy_step_convolution

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem approximation_with_controlled_error {supported_by_K_only : ℝ} {m0 : ℕ} (hL : entropy_admissibility h supported_by_K_only m0) {y : h.W.M.F} {R B δ : ℝ} {I I₀ : Finset pair_index_type_entropy_decomposition_determinant}
    (hy : h.IsRat y R B) (hI : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) :
    ∃ (y' : h.W.M.F) (J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint J I₀ ∧ h.finite_step_range_condition y' ∧ step_function_is_staircase y' δ (supported_by_K_only * R + 2) ∧
      renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ J) y' ∧ p_adic_norm_formula (proj_onto_set y') ≤ 3 * δ ∧ dist y' y ≤ supported_by_K_only * p_adic_norm_formula (proj_onto_set y) + 3 * δ ∧
      h.conductor_sum y' ≤ B + supported_by_K_only * R * Real.log (2 * R / δ) ∧
      ∀ ν : h.geometric_data, h.corrected_integral_def ν y' ≤ h.corrected_integral_def ν y + supported_by_K_only * R * Real.log (2 * R / δ) +
        (supported_by_K_only * p_adic_norm_formula (proj_onto_set y) + 3 * δ) * h.weighted_log_distance ν := by
  obtain ⟨y₁, J, left_kernel_of_one_minus_eps, hI₁, hr₁, hd₁, hp₁, obtain_extra_2⟩ := hL.approx_ext_supported y R B δ I I₀ hy hI hR hδ hδ1
  obtain ⟨w, h_aeval_eq_map, h_bound_result_3, hwI, linear_map_diff, h_wd_eq⟩ :=
    approximate_point_existence_2.approximate_point_existence h.toExt (R' := supported_by_K_only * R + 2) hδ hr₁.fin hr₁.range (by linarith) hI₁
  refine ⟨w, J, left_kernel_of_one_minus_eps, h_aeval_eq_map, h_bound_result_3, hwI, ?_, ?_, ?_, ?_⟩
  · have := weighted_triple_approximation.norm_triangle_inequality_via_projection w y₁
    linarith
  · have := dist_triangle w y₁ y
    linarith
  · have := hr₁.ht
    exact linear_map_diff.trans this
  · intro ν
    have height_one_spectrum_of_maximal := lipschitz_constant_nonneg h ν
    have hb := lipschitz_bound_on_w_function h ν w y₁
    have h_denominator_bound : h.corrected_integral_def ν w = h.conductor_sum w - combine_integrals ν w := rfl
    have h_d_eq_eval : h.corrected_integral_def ν y₁ = h.conductor_sum y₁ - combine_integrals ν y₁ := rfl
    have hb' := (abs_le.mp hb).1
    have h1 : dist w y₁ * h.weighted_log_distance ν ≤ 2 * δ * h.weighted_log_distance ν :=
      mul_le_mul_of_nonneg_right h_wd_eq height_one_spectrum_of_maximal
    have h2 : dist y₁ y * h.weighted_log_distance ν ≤ (supported_by_K_only * p_adic_norm_formula (proj_onto_set y) + δ) * h.weighted_log_distance ν :=
      mul_le_mul_of_nonneg_right hd₁ height_one_spectrum_of_maximal
    have h3 := obtain_extra_2 ν
    rw [h_denominator_bound]
    nlinarith

end additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
