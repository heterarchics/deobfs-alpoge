module

public import Proofs.lipschitz_continuity_estimates

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space valued_lattice
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace evaluation_continuity_lipschitz

theorem continuous_inequality_extension_binary {F G : transcendental_extension_transcendental_valuation_approximation_2 Λ M → transcendental_extension_transcendental_valuation_approximation_2 Λ M → ℝ} (hF : Continuous fun p : transcendental_extension_transcendental_valuation_approximation_2 Λ M × transcendental_extension_transcendental_valuation_approximation_2 Λ M => F p.1 p.2)
    (hG : Continuous fun p : transcendental_extension_transcendental_valuation_approximation_2 Λ M × transcendental_extension_transcendental_valuation_approximation_2 Λ M => G p.1 p.2)
    (h : ∀ f (c c' : step_function_structure_matrix_step_filtration_foundations M), F (c.martingale_from_chain Λ f) (c'.martingale_from_chain Λ f) ≤ G (c.martingale_from_chain Λ f) (c'.martingale_from_chain Λ f)) (ξ η : transcendental_extension_transcendental_valuation_approximation_2 Λ M) :
    F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, -, c, c', of_target, valuation_inequality_via_constant_substitution⟩ := transcendental_extension_transcendental_valuation_approximation_2.valuation_of_inverse_difference ξ η (half_pos hε) 0
  exact ⟨(c.martingale_from_chain Λ f, c'.martingale_from_chain Λ f), h f c c', (max_le of_target valuation_inequality_via_constant_substitution).trans_lt (half_lt_self hε)⟩

theorem continuous_inequality_extension_unary {F G : transcendental_extension_transcendental_valuation_approximation_2 Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : step_function_structure_matrix_step_filtration_foundations M), F (c.martingale_from_chain Λ f) ≤ G (c.martingale_from_chain Λ f)) (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : F ξ ≤ G ξ :=
  continuous_inequality_extension_binary (F := fun ξ _ => F ξ) (G := fun ξ _ => G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ => h f c) ξ ξ

variable (ξ η : transcendental_extension_transcendental_valuation_approximation_2 Λ M) (s : OnePoint K) (z z' : M.F)

theorem zero_element_evaluation_continuity_lipschitz : transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s (0 : M.F) ξ = 0 := by simp [transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension, step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps, type_c.ergodic_avg_zero]

theorem lipschitz_bound_evaluation_continuity_lipschitz : transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z ξ - transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z η ≤ norm_from_origin z * dist ξ η := by
  have clip : ∀ A : ℝ≥0, transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s (z.truncate_step A) ξ - transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s (z.truncate_step A) η ≤ dist (z.truncate_step A) 0 * dist ξ η := fun A =>
    continuous_inequality_extension_binary (F := fun ξ η => transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s (z.truncate_step A) ξ - transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s (z.truncate_step A) η)
      (G := fun ξ η => dist (z.truncate_step A) 0 * dist ξ η)
      (((truncated_evaluation_continuous s z A).comp continuous_fst).sub ((truncated_evaluation_continuous s z A).comp continuous_snd))
      (continuous_dist.const_mul _)
      (fun f c c' => by simpa only [zero_element_evaluation_continuity_lipschitz, sub_zero] using lipschitz_bilinear_diff c c' f s (z.truncate_step A) 0) ξ η
  exact le_of_tendsto_of_tendsto' ((truncation_convergence_evaluation_continuity_lipschitz ξ s z).sub (truncation_convergence_evaluation_continuity_lipschitz η s z))
    ((z.truncation_tendsto_self.dist tendsto_const_nhds).mul_const _) clip

@[fun_prop] theorem continuous_in_y : Continuous (transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z : transcendental_extension_transcendental_valuation_approximation_2 Λ M → ℝ) :=
  (LipschitzWith.of_le_add_mul' (norm_from_origin z) fun ξ η => sub_le_iff_le_add'.1 (lipschitz_bound_evaluation_continuity_lipschitz ξ η s z)).continuous

theorem component_continuous_in_dual : Continuous fun ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M => ξ.support_pair s :=
  (LipschitzWith.mk_one fun ξ η => transcendental_extension_transcendental_valuation_approximation_2.dist_le_of_map ξ η s).continuous

end evaluation_continuity_lipschitz
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
