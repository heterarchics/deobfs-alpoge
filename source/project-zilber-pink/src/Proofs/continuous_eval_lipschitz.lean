module
public import Proofs.evaluation_continuity_lipschitz

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space valued_lattice
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace evaluation_continuity_lipschitz

theorem continuous_inequality_extension_evaluation_continuity_lipschitz {F G : martingale_type_via_monotone_linear_growth Λ M → martingale_type_via_monotone_linear_growth Λ M → ℝ} (hF : Continuous fun p : martingale_type_via_monotone_linear_growth Λ M × martingale_type_via_monotone_linear_growth Λ M => F p.1 p.2)
    (hG : Continuous fun p : martingale_type_via_monotone_linear_growth Λ M × martingale_type_via_monotone_linear_growth Λ M => G p.1 p.2)
    (h : ∀ f (c c' : step_function_structure_matrix_step_filtration_foundations M), F (c.martingale_from_chain Λ f) (c'.martingale_from_chain Λ f) ≤ G (c.martingale_from_chain Λ f) (c'.martingale_from_chain Λ f)) (ξ η : martingale_type_via_monotone_linear_growth Λ M) :
    F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, -, c, c', hc, hc'⟩ := martingale_type_via_monotone_linear_growth.existence_rat_approximation_C21 ξ η (half_pos hε) 0
  exact ⟨(c.martingale_from_chain Λ f, c'.martingale_from_chain Λ f), h f c c',
    (Prod.dist_eq ..).trans_lt (max_lt (by linarith) (by linarith))⟩

theorem continuous_inequality_extension_unary {F G : martingale_type_via_monotone_linear_growth Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : step_function_structure_matrix_step_filtration_foundations M), F (c.martingale_from_chain Λ f) ≤ G (c.martingale_from_chain Λ f)) (ξ : martingale_type_via_monotone_linear_growth Λ M) : F ξ ≤ G ξ :=
  continuous_inequality_extension_evaluation_continuity_lipschitz (F := fun ξ _ => F ξ) (G := fun ξ _ => G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ => h f c) ξ ξ

variable (ξ η : martingale_type_via_monotone_linear_growth Λ M) (s : OnePoint K) (z z' : M.F)

theorem eval_at_zero_is_zero_evaluation_continuity_lipschitz : martingale_type_via_monotone_linear_growth.derivation_image s (0 : M.F) ξ = 0 := by
  have hc : martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements Λ (0 : M.F) = 0 := norm_eq_zero_iff_normed_cone_structure.1 (by rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 _ s, martingale_type_via_monotone_linear_growth.principal_projection_identity, norm_zero_normed_cone_structure_3])
  have h0 (x : transfer_structure_embedding_tower_proportionality Λ M) : transfer_structure_embedding_tower_proportionality.derivation_image s (0 : M.F) x = 0 := le_antisymm
    (by simpa [inner_zero_right_normed_cone_structure_3] using eval_upper_bound_evaluation_continuity_lipschitz s 0 x)
    (by simpa [hc, inner_zero_right_normed_cone_structure_3] using eval_lower_bound_evaluation_continuity_lipschitz s 0 x)
  simp [martingale_type_via_monotone_linear_growth.derivation_image, step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps, h0]

theorem eval_lipschitz_bound_evaluation_continuity_lipschitz : martingale_type_via_monotone_linear_growth.derivation_image s z ξ - martingale_type_via_monotone_linear_growth.derivation_image s z η ≤ p_adic_norm_formula z * dist ξ η := by
  have clip (A : ℝ≥0) : martingale_type_via_monotone_linear_growth.derivation_image s (z.is_rat_trunc A) ξ - martingale_type_via_monotone_linear_growth.derivation_image s (z.is_rat_trunc A) η ≤ p_adic_norm_formula (z.is_rat_trunc A) * dist ξ η := by
    refine continuous_inequality_extension_evaluation_continuity_lipschitz (F := fun ξ η => martingale_type_via_monotone_linear_growth.derivation_image s (z.is_rat_trunc A) ξ - martingale_type_via_monotone_linear_growth.derivation_image s (z.is_rat_trunc A) η)
      (G := fun ξ η => p_adic_norm_formula (z.is_rat_trunc A) * dist ξ η) ?_ (continuous_const.mul continuous_dist)
      (fun f c c' => ?_) ξ η
    · exact ((continuous_truncated_eval s z A).comp continuous_fst).sub
        ((continuous_truncated_eval s z A).comp continuous_snd)
    · have q := evaluation_difference_lipschitz (Λ := Λ) c c' f s (z.is_rat_trunc A) 0
      rwa [eval_at_zero_is_zero_evaluation_continuity_lipschitz, eval_at_zero_is_zero_evaluation_continuity_lipschitz, sub_zero, sub_zero] at q
  exact le_of_tendsto_of_tendsto' ((tendsto_truncation_limit ξ s z).sub (tendsto_truncation_limit η s z))
    (((step_function_structure_entropy_decomposition_determinant.scale_tendsto_identity z).dist tendsto_const_nhds).mul_const _) clip

@[fun_prop] theorem continuous_in_second_arg : Continuous (martingale_type_via_monotone_linear_growth.derivation_image s z : martingale_type_via_monotone_linear_growth Λ M → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (p_adic_norm_formula z).toNNReal) fun ξ η => ?_).continuous
  rw [Real.dist_eq, abs_sub_le_iff, Real.coe_toNNReal _ (norm_nonneg_normed_cone_structure_3 z)]
  exact ⟨eval_lipschitz_bound_evaluation_continuity_lipschitz ξ η s z, dist_comm ξ η ▸ eval_lipschitz_bound_evaluation_continuity_lipschitz η ξ s z⟩

theorem continuous_eval_at_base_point : Continuous fun ξ : martingale_type_via_monotone_linear_growth Λ M => ξ.box_sum_over_finite_set s :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun ξ η => by simpa using martingale_type_via_monotone_linear_growth.distance_bound_via_approximation_data_sieve_approximation_bounds_2 ξ η s).continuous

end evaluation_continuity_lipschitz
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
