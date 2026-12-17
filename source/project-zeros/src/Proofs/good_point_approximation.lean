module

public import Proofs.graded_action_equivariance
import Proofs.truncation_boundedness_action
import Proofs.valuation_lipschitz_support
import Proofs.ball_truncation_lattice
import Proofs.clamp_quantization_l1
import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.approximation_by_good_points

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_within_epsilon (h : Ext L) {z : h.W.M.F} (hz : z.step_mean = 0) {J : Finset pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : h.W.M.F, is_zero_element z' ∧ is_regular_point z' ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J z' ∧ dist z z' ≤ ε := by
  have hm : entropy_decomposition_determinant.top_val (h.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact h.W.mass
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, dist z (z.is_rat_trunc A) < ε := by
    obtain ⟨A, hA⟩ :=
      ((entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.scale_tendsto_identity z).eventually (Metric.ball_mem_nhds z hε)).exists
    exact ⟨A, by rw [dist_comm]; exact hA⟩
  refine ⟨(z.is_rat_trunc A).is_rat_of, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm _, ⟨A + |(z.is_rat_trunc A).step_mean|, ?_⟩, ?_, ?_⟩
  · have hr := (entropy_decomposition_determinant.probabilistic_independence_bounds.trunc_satisfies_truncation_predicate A z).translate_step (-(z.is_rat_trunc A).step_mean)
    rw [abs_neg] at hr
    exact hr
  · exact additive_combinatorics_sieve.Field.valuation_lipschitz_support_properties.support_of_neg (additive_combinatorics_sieve.Field.diophantine_approximation_main_lemma.truncation_action_and_support_properties.truncation_preserves_support left_kernel_of_one_minus_eps A)
  · have h1 := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps hm z (z.is_rat_trunc A).is_rat_of
    have h2 := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps hm z (z.is_rat_trunc A)
    rw [step_function_structure_entropy_decomposition_determinant.valuation_idempotent hm, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm, hz, sub_zero] at h1
    rw [hz] at h2
    have hle : dist z (z.is_rat_trunc A).is_rat_of ^ 2 ≤ dist z (z.is_rat_trunc A) ^ 2 := by
      rw [h1, h2]; nlinarith [sq_nonneg ((0:ℝ) - (z.is_rat_trunc A).step_mean)]
    nlinarith [dist_nonneg (x := z) (y := (z.is_rat_trunc A).is_rat_of), dist_nonneg (x := z) (y := z.is_rat_trunc A)]

end spectral_character_approximation.matroid_extension.approximation_by_good_points
