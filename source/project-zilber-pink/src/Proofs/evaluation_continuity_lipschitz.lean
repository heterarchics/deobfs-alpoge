module
public import Proofs.section_evaluation_lattice

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space valued_lattice
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace evaluation_continuity_lipschitz

variable (ξ η : martingale_type_via_monotone_linear_growth Λ M) (s : OnePoint K) (z z' : M.F) (x : transfer_structure_embedding_tower_proportionality Λ M)

section Density
@[reducible] local instance metric_space_inst : MetricSpace (transfer_structure_embedding_tower_proportionality Λ M) := valued_lattice.metric_space_instance_modular_lattice_metric_3

private theorem continuous_of_sqrt_distance_bound {Y : Type*} [PseudoMetricSpace Y] {F : transfer_structure_embedding_tower_proportionality Λ M → Y} (C : ℝ)
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(D1_lt_d x y)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  have := ((continuous_id'.dist continuous_const :
    Continuous fun y : transfer_structure_embedding_tower_proportionality Λ M => dist y x₀).sqrt.const_mul C).tendsto x₀
  simp only [dist_self, Real.sqrt_zero, mul_zero] at this
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => h y x₀) this

private theorem embedding_distance_formula_evaluation_continuity_lipschitz {L : Type*} [valued_complete_lattice L] (S T : L) : dist (step_function_structure_entropy_decomposition_determinant.lift_equiv S) (step_function_structure_entropy_decomposition_determinant.lift_equiv T) = √(D1_lt_d S T) := by
  rw [← step_function_structure_entropy_decomposition_determinant.dist_sq_eq_inner, Real.sqrt_sq dist_nonneg]

private theorem continuous_evaluation_map_evaluation_continuity_lipschitz : Continuous (transfer_structure_embedding_tower_proportionality.derivation_image s z : transfer_structure_embedding_tower_proportionality Λ M → ℝ) :=
  continuous_of_sqrt_distance_bound (p_adic_norm_formula z) fun x y => abs_sub_le_iff.2
    ⟨transfer_structure_embedding_tower_proportionality.quotient_distance_bound s z x y, valued_lattice.dist_comm_modular_lattice_metric_3 x y ▸ transfer_structure_embedding_tower_proportionality.quotient_distance_bound s z y x⟩

private theorem continuous_eval_map : Continuous (step_function_structure_entropy_decomposition_determinant.lift_equiv : transfer_structure_embedding_tower_proportionality Λ M → martingale_type_via_monotone_linear_growth Λ M) :=
  continuous_of_sqrt_distance_bound 1 fun x y => by rw [embedding_distance_formula_evaluation_continuity_lipschitz, one_mul]

private theorem continuous_eval_section_evaluation_continuity_lipschitz : Continuous fun x : transfer_structure_embedding_tower_proportionality Λ M => step_function_structure_entropy_decomposition_determinant.lift_equiv (x.1 s) :=
  continuous_of_sqrt_distance_bound 1 fun x y => by
    rw [embedding_distance_formula_evaluation_continuity_lipschitz, one_mul]
    exact Real.sqrt_le_sqrt ((transfer_structure_embedding_tower_proportionality.sup_dist_char_pointwise x y _).1 le_rfl s)

private theorem cost_le_of_generated_le {F G : transfer_structure_embedding_tower_proportionality Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : step_function_structure_matrix_step_filtration_foundations M), c.martingale_from_chain Λ f = step_function_structure_entropy_decomposition_determinant.lift_equiv x → F x ≤ G x) (x : transfer_structure_embedding_tower_proportionality Λ M) : F x ≤ G x := by
  refine closure_minimal (s := {y | ∃ (f : ℕ) (c : step_function_structure_matrix_step_filtration_foundations M), c.martingale_from_chain Λ f = step_function_structure_entropy_decomposition_determinant.lift_equiv y})
    (fun y ⟨f, c, hc⟩ => h y f c hc) (isClosed_le hF hG) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔞, _, ha, _, hx, _⟩ := transfer_structure_embedding_tower_proportionality.common_generator_approximation (Λ := Λ) x x (half_pos hε)
  exact ⟨_, ⟨f, step_function_from_basis 𝔞 ha, step_chain_eval_equals_gen 𝔞 ha f⟩, hx.trans_lt (half_lt_self hε)⟩

theorem eval_lower_bound_evaluation_continuity_lipschitz : fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv x) (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements Λ z) ≤ transfer_structure_embedding_tower_proportionality.derivation_image s z x := by
  refine cost_le_of_generated_le (continuous_inner_product_identities_2.comp (continuous_eval_map.prodMk continuous_const)) (continuous_evaluation_map_evaluation_continuity_lipschitz s z) (fun y f c hc => ?_) x
  have := subadditivity_of_evaluation (Λ := Λ) c f s 0 z
  rwa [hc, midpoint_zero_left, eval_one_point_sub_mul_eq_val_inf, eval_one_point_sub_mul_eq_val_inf, transfer_structure_embedding_tower_proportionality.ergodic_avg_zero, zero_add, hermitian_trace_form_symmetric] at this

theorem eval_upper_bound_evaluation_continuity_lipschitz : transfer_structure_embedding_tower_proportionality.derivation_image s z x ≤ fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (x.1 s)) z := by
  refine cost_le_of_generated_le (continuous_evaluation_map_evaluation_continuity_lipschitz s z)
    (continuous_inner_product_identities_2.comp ((continuous_eval_section_evaluation_continuity_lipschitz s).prodMk continuous_const)) (fun y f c hc => ?_) x
  have e : martingale_type_via_monotone_linear_growth.box_sum_over_finite_set (step_function_structure_entropy_decomposition_determinant.lift_equiv y) s = step_function_structure_entropy_decomposition_determinant.lift_equiv (y.1 s) := step_function_structure_entropy_decomposition_determinant.f_preserves_step _ _ _ y
  have := evaluation_upper_bound_evaluation_continuity_lipschitz_3 (Λ := Λ) c f s z
  rwa [hc, eval_one_point_sub_mul_eq_val_inf, e, hermitian_trace_form_symmetric] at this

theorem eval_lipschitz_in_z_evaluation_continuity_lipschitz : transfer_structure_embedding_tower_proportionality.derivation_image s z x - transfer_structure_embedding_tower_proportionality.derivation_image s z' x ≤ dist z z' * p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv x) := by
  refine cost_le_of_generated_le ((continuous_evaluation_map_evaluation_continuity_lipschitz s z).sub (continuous_evaluation_map_evaluation_continuity_lipschitz s z')) (continuous_const.mul (continuous_eval_map.dist continuous_const))
    (fun y f c hc => ?_) x
  have := evaluation_difference_bound_evaluation_continuity_lipschitz (Λ := Λ) c f s z z'
  rwa [hc, eval_one_point_sub_mul_eq_val_inf, eval_one_point_sub_mul_eq_val_inf] at this
end Density

theorem continuous_in_z_evaluation_continuity_lipschitz : Continuous fun z : M.F => transfer_structure_embedding_tower_proportionality.derivation_image s z x :=
  (LipschitzWith.of_le_add_mul' (p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv x)) fun z z' => by
    linarith [eval_lipschitz_in_z_evaluation_continuity_lipschitz s z z' x]).continuous

theorem D_measurable_along_path : Measurable fun a => transfer_structure_embedding_tower_proportionality.derivation_image s z (ξ.step a) := by
  have up : Monotone fun x : transfer_structure_embedding_tower_proportionality Λ M => transfer_structure_embedding_tower_proportionality.derivation_image s z x - transfer_structure_embedding_tower_proportionality.derivation_image s (z ⊓ 0) x := fun y x h => by
    have := transfer_structure_embedding_tower_proportionality.beta_difference_monotone s h (z := z ⊓ 0) (z' := z) fun _ => inf_le_left
    linarith
  have down : Antitone fun x : transfer_structure_embedding_tower_proportionality Λ M => transfer_structure_embedding_tower_proportionality.derivation_image s (z ⊓ 0) x := fun y x h => by
    have := transfer_structure_embedding_tower_proportionality.beta_difference_monotone s h (z := z ⊓ 0) (z' := 0) fun _ => inf_le_right
    rw [transfer_structure_embedding_tower_proportionality.ergodic_avg_zero, transfer_structure_embedding_tower_proportionality.ergodic_avg_zero] at this
    linarith
  have := (Monotone.comp_antitone up ξ.anti).measurable.add (Antitone.comp down ξ.anti).measurable
  simpa [Function.comp_def, Pi.add_def] using this

private theorem kernel_triangle_bound {z₁ z₂ : M.F} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) (a : ℝ) :
    |step_function_structure_entropy_decomposition_determinant.step_character_difference (transfer_structure_embedding_tower_proportionality.derivation_image s z) ξ a| ≤ |step_function_structure_entropy_decomposition_determinant.step_character_difference (transfer_structure_embedding_tower_proportionality.derivation_image s z₁) ξ a| + |step_function_structure_entropy_decomposition_determinant.step_character_difference (transfer_structure_embedding_tower_proportionality.derivation_image s z₂) ξ a| := by
  refine le_trans ?_ (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  rcases le_or_gt a 0 with ha | ha
  · have k₁ := transfer_structure_embedding_tower_proportionality.beta_difference_monotone s (le_top : ξ.step a ≤ ⊤) h₁
    have k₂ := transfer_structure_embedding_tower_proportionality.beta_difference_monotone s (le_top : ξ.step a ≤ ⊤) h₂
    simp only [step_function_structure_entropy_decomposition_determinant.step_character_difference, ha, ↓reduceIte] at k₁ k₂ ⊢
    rw [max_comm]
    exact abs_le_max_abs_abs (by linarith) (by linarith)
  · have k₁ := transfer_structure_embedding_tower_proportionality.beta_difference_monotone s (bot_le : ⊥ ≤ ξ.step a) h₁
    have k₂ := transfer_structure_embedding_tower_proportionality.beta_difference_monotone s (bot_le : ⊥ ≤ ξ.step a) h₂
    simp only [step_function_structure_entropy_decomposition_determinant.step_character_difference, ha.not_ge, ↓reduceIte, local_degree_bot_eq_zero] at k₁ k₂ ⊢
    exact abs_le_max_abs_abs (by linarith) (by linarith)

theorem kernel_integrable_evaluation_continuity_lipschitz : Integrable (step_function_structure_entropy_decomposition_determinant.step_character_difference (transfer_structure_embedding_tower_proportionality.derivation_image s z) ξ) := by
  refine step_function_structure_entropy_decomposition_determinant.integrability_of_bounded_step_function (lo := fun a => fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (ξ.step a)) (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements Λ z))
    (hi := fun a => fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((ξ.box_sum_over_finite_set s).step a)) z) (D_measurable_along_path ξ s z) ?_ ?_
    fun a => ⟨eval_lower_bound_evaluation_continuity_lipschitz s z _, eval_upper_bound_evaluation_continuity_lipschitz s z _⟩
  · simpa only [show (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements Λ z).step_mean = z.step_mean from step_function_structure_entropy_decomposition_determinant.map_preserves_mean _ _ _ _, local_degree_top_eq_value] using step_function_structure_entropy_decomposition_determinant.inner_product_step_integrable ξ (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements Λ z)
  · simpa only [local_degree_top_eq_value] using step_function_structure_entropy_decomposition_determinant.inner_product_step_integrable (ξ.box_sum_over_finite_set s) z

theorem tendsto_truncation_limit : Tendsto (fun A : ℝ≥0 => martingale_type_via_monotone_linear_growth.derivation_image s (z.is_rat_trunc A) ξ) atTop (𝓝 (martingale_type_via_monotone_linear_growth.derivation_image s z ξ)) := by
  have e : ∀ w : M.F, martingale_type_via_monotone_linear_growth.derivation_image s w ξ = ∫ a, step_function_structure_entropy_decomposition_determinant.step_character_difference (transfer_structure_embedding_tower_proportionality.derivation_image s w) ξ a :=
    fun w => step_function_structure_entropy_decomposition_determinant.integral_represents (kernel_integrable_evaluation_continuity_lipschitz ξ s w)
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun a => |step_function_structure_entropy_decomposition_determinant.step_character_difference (transfer_structure_embedding_tower_proportionality.derivation_image s (z ⊓ 0)) ξ a| + |step_function_structure_entropy_decomposition_determinant.step_character_difference (transfer_structure_embedding_tower_proportionality.derivation_image s (z ⊔ 0)) ξ a|)
    (.of_forall fun A => (kernel_integrable_evaluation_continuity_lipschitz ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => ?_)
    ((kernel_integrable_evaluation_continuity_lipschitz ξ s _).abs.add (kernel_integrable_evaluation_continuity_lipschitz ξ s _).abs) (.of_forall fun a => ?_)
  · rw [Real.norm_eq_abs]
    exact kernel_triangle_bound ξ s _ (step_function_structure_entropy_decomposition_determinant.truncation_in_interval_orthogonal_pair_lattice_steps_3 A z).1 (step_function_structure_entropy_decomposition_determinant.truncation_in_interval_orthogonal_pair_lattice_steps_3 A z).2 a
  · have c := fun x : transfer_structure_embedding_tower_proportionality Λ M => ((continuous_in_z_evaluation_continuity_lipschitz s x).tendsto z).comp (step_function_structure_entropy_decomposition_determinant.scale_tendsto_identity z)
    unfold step_function_structure_entropy_decomposition_determinant.step_character_difference
    split_ifs
    · exact (c (ξ.step a)).sub (c ⊤)
    · simpa only [sub_zero, Function.comp_def] using c (ξ.step a)

private theorem bounded_difference_estimate_evaluation_continuity_lipschitz {R : ℝ} (hz : z.bounded_support_step R) (x y : transfer_structure_embedding_tower_proportionality Λ M) (h : y ≤ x) :
    |transfer_structure_embedding_tower_proportionality.derivation_image s z x - transfer_structure_embedding_tower_proportionality.derivation_image s z y| ≤ R * (val x - val y) := by
  have lo : ∀ a, (step_function_structure_entropy_decomposition_determinant.const (-R) : M.F).step a ≤ z.step a := fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]; split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have hi : ∀ a, z.step a ≤ (step_function_structure_entropy_decomposition_determinant.const R : M.F).step a := fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]; split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  have c : ∀ c : ℝ, transfer_structure_embedding_tower_proportionality.derivation_image s (step_function_structure_entropy_decomposition_determinant.const c : M.F) x - transfer_structure_embedding_tower_proportionality.derivation_image s (step_function_structure_entropy_decomposition_determinant.const c) y = c * (val x - val y) := fun c => by
    simp only [← step_function_structure_entropy_decomposition_determinant.zero_shift_eq_const, transfer_structure_embedding_tower_proportionality.beta_shift_additive, transfer_structure_embedding_tower_proportionality.ergodic_avg_zero]
    ring
  have h₁ := transfer_structure_embedding_tower_proportionality.beta_difference_monotone s h lo
  have h₂ := transfer_structure_embedding_tower_proportionality.beta_difference_monotone s h hi
  rw [c] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem continuous_truncated_eval (A : ℝ≥0) : Continuous (martingale_type_via_monotone_linear_growth.derivation_image s (z.is_rat_trunc A) : martingale_type_via_monotone_linear_growth Λ M → ℝ) := by
  have minimizer_stability : ∀ S T : transfer_structure_embedding_tower_proportionality Λ M, transfer_structure_embedding_tower_proportionality.derivation_image s (z.is_rat_trunc A) S - transfer_structure_embedding_tower_proportionality.derivation_image s (z.is_rat_trunc A) T ≤ A * D1_lt_d S T :=
    valued_lattice.chi_lipschitz_bound (bounded_difference_estimate_evaluation_continuity_lipschitz s _ (step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps z A))
  refine (LipschitzWith.of_le_add_mul' (A * √(lift_sum_formula (transfer_structure_embedding_tower_proportionality Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (step_function_structure_entropy_decomposition_determinant.lipschitz_bound_orthogonal_pair_lattice_steps A.2 minimizer_stability (kernel_integrable_evaluation_continuity_lipschitz ξ s _) (kernel_integrable_evaluation_continuity_lipschitz η s _))

end evaluation_continuity_lipschitz
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
