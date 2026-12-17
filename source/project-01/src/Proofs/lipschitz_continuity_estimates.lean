module

public import Proofs.chain_evaluation_measure

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space valued_lattice
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace evaluation_continuity_lipschitz

variable (ξ η : martingale_type_via_monotone_linear_growth Λ M) (s : OnePoint K) (z z' : M.F) (x : iteration_data Λ M)

section Density
@[reducible] local instance metric_space_inst : MetricSpace (iteration_data Λ M) := valued_lattice.metric_space_instance_modular_lattice_metric_2

private theorem continuous_of_lipschitz_sqrt {Y : Type*} [PseudoMetricSpace Y] {F : iteration_data Λ M → Y} (C : ℝ)
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(discr_abs_ge_one x y)) : Continuous F := continuous_iff_continuousAt.2 fun y => by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun x => h x y) ?_)
  have lim : Tendsto (fun x => discr_abs_ge_one x y) (𝓝 y) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
  simpa using lim.sqrt.const_mul C

private theorem permutation_invariant_real_valued_map_continuous : Continuous (iteration_data.congruence_bound s z : iteration_data Λ M → ℝ) := continuous_of_lipschitz_sqrt (hermitian_norm z) fun x y =>
  abs_sub_le_iff.2 ⟨iteration_data.valuation_bound_extended s z x y, dist_comm_modular_lattice_metric_2 x y ▸ iteration_data.valuation_bound_extended s z y x⟩

private theorem permutation_invariant_martingale_map_continuous : Continuous (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule : iteration_data Λ M → martingale_type_via_monotone_linear_growth Λ M) := continuous_of_lipschitz_sqrt 1 fun x y => by
  rw [← step_function_structure_entropy_decomposition_determinant.squared_distance_equals_bilinear_form, Real.sqrt_sq dist_nonneg, one_mul]

private theorem cost_function_order_from_generators {F G : iteration_data Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : step_function_structure_matrix_step_filtration_foundations M), c.martingale_from_chain Λ f = step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule x → F x ≤ G x) (x : iteration_data Λ M) : F x ≤ G x := by
  refine (isClosed_le hF hG).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔟, -, fin, -, of_target, -⟩ := iteration_data.exists_gen_approximation x x (half_pos hε)
  exact ⟨_, h _ f _ (step_function_chain_measure_eq 𝔟 fin f), of_target.trans_lt (half_lt_self hε)⟩

theorem evaluation_lower_bound_evaluation_continuity_lipschitz : inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule x) (martingale_type_via_monotone_linear_growth.const_nat_is_pred Λ z) ≤ iteration_data.congruence_bound s z x := by
  refine cost_function_order_from_generators (inner_continuous_normed_cone_structure_2.comp (permutation_invariant_martingale_map_continuous.prodMk continuous_const)) (permutation_invariant_real_valued_map_continuous s z)
    (fun x f c e => ?_) x
  have := sup_additivity_ineq (Λ := Λ) c f s 0 z
  rwa [e, midpoint_zero_left, evaluation_meets_submodule, evaluation_meets_submodule, iteration_data.ergodic_avg_zero, zero_add, dist_symm_normed_cone_structure] at this

theorem evaluation_upper_bound_evaluation_continuity_lipschitz_2 : iteration_data.congruence_bound s z x ≤ inner_product_def (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.1 s)) z := by
  have fib : ∀ x : iteration_data Λ M, martingale_type_via_monotone_linear_growth.ef (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule x) s = step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.1 s) := fun x => step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_2 ..
  have cont : Continuous fun x : iteration_data Λ M => martingale_type_via_monotone_linear_growth.ef (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule x) s :=
    (step_function_structure_entropy_decomposition_determinant.projection_lipschitz_one (iteration_data.ev s) (iteration_data.x1_val_eq s) (iteration_data.top_eval_is_top_complete_lattice_valuation_rank_2 s)).continuous.comp permutation_invariant_martingale_map_continuous
  rw [← fib]
  refine cost_function_order_from_generators (permutation_invariant_real_valued_map_continuous s z) (inner_continuous_normed_cone_structure_2.comp (cont.prodMk continuous_const)) (fun x f c e => ?_) x
  have := bilinear_le_support (Λ := Λ) c f s z
  rwa [e, evaluation_meets_submodule, dist_symm_normed_cone_structure] at this

theorem evaluation_lipschitz_in_z : iteration_data.congruence_bound s z x - iteration_data.congruence_bound s z' x ≤ dist z z' * hermitian_norm (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule x) := by
  refine cost_function_order_from_generators ((permutation_invariant_real_valued_map_continuous s z).sub (permutation_invariant_real_valued_map_continuous s z'))
    ((permutation_invariant_martingale_map_continuous.dist continuous_const).const_mul _) (fun x f c e => ?_) x
  have := bilinear_lipschitz_norm (Λ := Λ) c f s z z'
  rwa [e, evaluation_meets_submodule, evaluation_meets_submodule] at this
end Density

theorem evaluation_continuous_in_z : Continuous fun z : M.F => iteration_data.congruence_bound s z x := by
  refine (LipschitzWith.of_le_add_mul' (hermitian_norm (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule x)) fun z z' => ?_).continuous
  linarith [evaluation_lipschitz_in_z s z z' x]

theorem D_step_measurable : Measurable fun a => iteration_data.congruence_bound s z (ξ.step a) := by
  have lipschitz_from_holder : ∀ {y y' : M.F}, y ≤ y' → Measurable fun a => iteration_data.congruence_bound s y' (ξ.step a) - iteration_data.congruence_bound s y (ξ.step a) :=
    fun h => Antitone.measurable fun a b hab => by linarith [iteration_data.ergodic_avg_difference_monotone s (ξ.anti hab) h]
  simpa [iteration_data.ergodic_avg_zero] using (lipschitz_from_holder (le_sup_right : 0 ≤ z ⊔ 0)).fun_sub (lipschitz_from_holder (le_sup_left : z ≤ z ⊔ 0))

theorem evaluation_integrable : Integrable (step_function_structure_entropy_decomposition_determinant.step_character_difference (iteration_data.congruence_bound s z) ξ) := by
  refine step_function_structure_entropy_decomposition_determinant.integrable_of_domination (D_step_measurable ξ s z) ?_ ?_
    fun a => ⟨evaluation_lower_bound_evaluation_continuity_lipschitz s z _, evaluation_upper_bound_evaluation_continuity_lipschitz_2 s z _⟩
  · simpa only [local_degree_top_eq_value, martingale_type_via_monotone_linear_growth.const_nat_is_pred, step_function_structure_entropy_decomposition_determinant.map_mean_preserved] using step_function_structure_entropy_decomposition_determinant.step_difference_integrable_orthogonal_pair_lattice_steps_2 ξ (martingale_type_via_monotone_linear_growth.const_nat_is_pred Λ z)
  · simpa only [local_degree_top_eq_value] using! step_function_structure_entropy_decomposition_determinant.step_difference_integrable_orthogonal_pair_lattice_steps_2 (ξ.ef s) z

private theorem scaled_height_kernel_bounded {z₁ z z₂ : M.F} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) (a : ℝ) :
    |step_function_structure_entropy_decomposition_determinant.step_character_difference (iteration_data.congruence_bound s z) ξ a| ≤ |step_function_structure_entropy_decomposition_determinant.step_character_difference (iteration_data.congruence_bound s z₁) ξ a| + |step_function_structure_entropy_decomposition_determinant.step_character_difference (iteration_data.congruence_bound s z₂) ξ a| := by
  simp only [step_function_structure_entropy_decomposition_determinant.step_character_difference]
  split_ifs
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
      |>.trans_eq (add_comm _ _)
    · linarith [iteration_data.ergodic_avg_difference_monotone s (le_top : ξ.step a ≤ ⊤) h₂]
    · linarith [iteration_data.ergodic_avg_difference_monotone s (le_top : ξ.step a ≤ ⊤) h₁]
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
    · simpa only [local_degree_bot_eq_zero] using iteration_data.ergodic_avg_difference_monotone s (bot_le : ⊥ ≤ ξ.step a) h₁
    · simpa only [local_degree_bot_eq_zero] using iteration_data.ergodic_avg_difference_monotone s (bot_le : ⊥ ≤ ξ.step a) h₂

theorem truncation_convergence_evaluation_continuity_lipschitz : Tendsto (fun A : ℝ≥0 => martingale_type_via_monotone_linear_growth.congruence_bound s (z.is_unit_dilation A) ξ) atTop (𝓝 (martingale_type_via_monotone_linear_growth.congruence_bound s z ξ)) := by
  simp only [martingale_type_via_monotone_linear_growth.congruence_bound, step_function_structure_entropy_decomposition_determinant.equals_integral_of_step_difference (evaluation_integrable ξ s _)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun A => (evaluation_integrable ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => scaled_height_kernel_bounded ξ s (z.truncation_in_interval_orthogonal_pair_lattice_steps_2 A).1 (z.truncation_in_interval_orthogonal_pair_lattice_steps_2 A).2 a)
    ((evaluation_integrable ξ s _).abs.add (evaluation_integrable ξ s _).abs) (.of_forall fun a => ?_)
  have lim : ∀ x : iteration_data Λ M, Tendsto (fun A : ℝ≥0 => iteration_data.congruence_bound s (z.is_unit_dilation A) x) atTop (𝓝 (iteration_data.congruence_bound s z x)) := fun x =>
    ((evaluation_continuous_in_z s x).tendsto z).comp z.truncation_tendsto_self
  simp only [step_function_structure_entropy_decomposition_determinant.step_character_difference]
  split_ifs
  exacts [(lim _).sub (lim _), (lim _).sub_const 0]

private theorem bounded_variation_estimate {R : ℝ} (hz : z.bounded_support_step R) (x y : iteration_data Λ M) (h : y ≤ x) :
    |iteration_data.congruence_bound s z x - iteration_data.congruence_bound s z y| ≤ R * (val x - val y) := by
  have const : ∀ c (x : iteration_data Λ M), iteration_data.congruence_bound s (step_function_structure_entropy_decomposition_determinant.const c : M.F) x = c * val x := fun c x => by
    rw [← step_function_structure_entropy_decomposition_determinant.zero_add_const_eq_const, iteration_data.ergodic_avg_shift_linear, iteration_data.ergodic_avg_zero, zero_add]
  have low := iteration_data.ergodic_avg_difference_monotone s h (z := step_function_structure_entropy_decomposition_determinant.const (-R)) (z' := z) fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
    split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have high := iteration_data.ergodic_avg_difference_monotone s h (z := z) (z' := step_function_structure_entropy_decomposition_determinant.const R) fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
    split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  rw [const, const] at low high
  rw [abs_le]
  constructor <;> linarith

theorem truncated_evaluation_continuous (A : ℝ≥0) : Continuous (martingale_type_via_monotone_linear_growth.congruence_bound s (z.is_unit_dilation A) : martingale_type_via_monotone_linear_growth Λ M → ℝ) := by
  refine (LipschitzWith.of_le_add_mul' (A * √(top_val (iteration_data Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (step_function_structure_entropy_decomposition_determinant.lipschitz_bound_via_integral A.coe_nonneg
    (abs_bound_implies_one_sided (bounded_variation_estimate s _ (z.truncation_has_bounded_support A))) (evaluation_integrable ξ s _) (evaluation_integrable η s _))

end evaluation_continuity_lipschitz
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
