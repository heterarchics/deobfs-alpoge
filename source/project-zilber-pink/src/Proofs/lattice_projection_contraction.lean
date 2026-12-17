module
public import Proofs.martingale_integral_filtration
import Proofs.step_sequence_approximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace martingale_type_via_monotone_linear_growth
variable (ξ η : martingale_type_via_monotone_linear_growth Λ M) (s : OnePoint K) (z z' : M.F)
theorem existence_rat_approximation_C21 {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : step_function_structure_matrix_step_filtration_foundations M, dist ξ (c.martingale_from_chain Λ f) ≤ ε ∧ dist η (c'.martingale_from_chain Λ f) ≤ ε :=
  ((eventually_ge_atTop f₀).and ((step_approximation_integrability.approximate_step_sequence ξ hε).and
    (step_approximation_integrability.approximate_step_sequence η hε))).exists.imp
      fun _ ⟨hf, ⟨c, hc⟩, c', hc'⟩ => ⟨hf, c, c', hc, hc'⟩
theorem approximation_preserving_height_bound (h : ξ.martingale_integrable) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : step_function_structure_matrix_step_filtration_foundations M, dist ξ (c.martingale_from_chain Λ f) ≤ ε ∧ c.digit_weighted_with_piecewise_gamma / Λ.Q f ≤ ξ.digit_weighted_with_piecewise_gamma + ε :=
  ((eventually_ge_atTop f₀).and (step_approximation_integrability.approximate_step_sequence_with_degree_bound_step_approximation_integrability_3 h hε)).exists
theorem liminf_lower_semi_continuity (x : ℕ → martingale_type_via_monotone_linear_growth Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.cyclic_vector_property_cartan_subalgebra_spectral ≤ liminf (fun n => (x n).cyclic_vector_property_cartan_subalgebra_spectral) atTop :=
  le_of_forall_lt_imp_le_of_dense fun d hd =>
    le_liminf_of_le (h := (h.eventually (step_approximation_integrability.step_function_integral_lower_semicontinuous ξ d hd)).mono fun _ => le_of_lt)
theorem projection_of_projection : (ξ.box_sum_over_finite_set s).measure_m_equals_opaque_constant = ξ.measure_m_equals_opaque_constant := step_function_structure_entropy_decomposition_determinant.map_preserves_measure _ _ _ ξ
theorem evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 : p_adic_norm_formula (ξ.box_sum_over_finite_set s) = p_adic_norm_formula ξ := (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ ξ ξ).2
theorem smul_eq_filtration_winding_number_lattice (a : ℝ≥0) : (a • ξ).box_sum_over_finite_set s = a • ξ.box_sum_over_finite_set s := step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps _ _ _ a ξ
theorem inner_product_monotone_under_evaluation : fin_sum_inclusion ξ η ≤ fin_sum_inclusion (ξ.box_sum_over_finite_set s) (η.box_sum_over_finite_set s) := (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ ξ η).1
theorem distance_bound_via_approximation_data_sieve_approximation_bounds_2 : dist (ξ.box_sum_over_finite_set s) (η.box_sum_over_finite_set s) ≤ dist ξ η := by
  simpa [martingale_type_via_monotone_linear_growth.box_sum_over_finite_set] using (step_function_structure_entropy_decomposition_determinant.map_lipschitz_one (transfer_structure_embedding_tower_proportionality.ev s) (transfer_structure_embedding_tower_proportionality.elem_val_eq s) (transfer_structure_embedding_tower_proportionality.top_eval_is_top_complete_lattice_valuation_rank_3 s)).dist_le_mul ξ η
theorem projection_tendsto : Tendsto (fun s => fin_sum_inclusion (ξ.box_sum_over_finite_set s) (η.box_sum_over_finite_set s)) cofinite (𝓝 (fin_sum_inclusion ξ η)) :=
  step_function_structure_entropy_decomposition_determinant.tendsto_pairwise_distance_general (fun s : OnePoint K => transfer_structure_embedding_tower_proportionality.ev (Λ := Λ) (M := M) s) transfer_structure_embedding_tower_proportionality.elem_val_eq transfer_structure_embedding_tower_proportionality.top_eval_is_top_complete_lattice_valuation_rank_3
    transfer_structure_embedding_tower_proportionality.inf_tendsto ξ η
theorem map_add_under_bound (h : fin_sum_inclusion (ξ.box_sum_over_finite_set s) (η.box_sum_over_finite_set s) ≤ fin_sum_inclusion ξ η) : box_sum_over_finite_set (ξ ⊞₂ η) s = ξ.box_sum_over_finite_set s ⊞₂ η.box_sum_over_finite_set s :=
  step_function_structure_entropy_decomposition_determinant.norm_preserving_implies_add_hom _ _ _ ξ η (h.antisymm (inner_product_monotone_under_evaluation ξ η s))
theorem projection_injectivity (h : ∀ s, ξ.box_sum_over_finite_set s = η.box_sum_over_finite_set s) : ξ = η :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => transfer_structure_embedding_tower_proportionality.ext fun s => congrArg (step_function_structure_entropy_decomposition_determinant.step · a) (h s))
theorem principal_projection_identity : (ring_hom_agreement_on_vanishing_elements Λ z).box_sum_over_finite_set s = z := step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (step_function_structure_entropy_decomposition_determinant.map_step_eq_apply _ _ _ _ a).trans rfl)
theorem frame_distance_equality : fin_sum_inclusion (ring_hom_agreement_on_vanishing_elements Λ z) (ring_hom_agreement_on_vanishing_elements Λ z') = fin_sum_inclusion z z' := step_function_structure_entropy_decomposition_determinant.inner_eq_under_map _ _ _ (fun a b => transfer_structure_embedding_tower_proportionality.preserves_meet a b) z z'
theorem principal_smul_compat (a : ℝ≥0) : ring_hom_agreement_on_vanishing_elements Λ (a • z) = a • ring_hom_agreement_on_vanishing_elements Λ z := step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps _ _ _ a z
theorem principal_norm_zero : (ring_hom_agreement_on_vanishing_elements Λ z).cyclic_vector_property_cartan_subalgebra_spectral = 0 :=
  (lintegral_congr fun a => transfer_structure_embedding_tower_proportionality.degree_zero_membership (z.step a)).trans lintegral_zero
end martingale_type_via_monotone_linear_growth
namespace step_function_structure_matrix_step_filtration_foundations
variable (c c' : step_function_structure_matrix_step_filtration_foundations M) (f : ℕ)
theorem lattice_point_projection_formula (s : OnePoint K) : (c.martingale_from_chain Λ f).box_sum_over_finite_set s = c.box_sum_over_finite_set (scaled_y0 (Λ.factorization_exponent_stability_result f s)) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (step_function_structure_entropy_decomposition_determinant.map_step_eq_apply _ _ _ _ a).trans rfl)
theorem lattice_point_pairing_formula : fin_sum_inclusion (c.martingale_from_chain Λ f) (c'.martingale_from_chain Λ f) = c.cofinite_limit_distance c' := by
  have inj : Function.Injective fun s : K => Λ.up f s := fun a b e => by
    simpa [chain_threshold_structure.down_then_up_is_id] using congrArg (Λ.factorization_exponent_stability_result f) e
  have lim := (martingale_type_via_monotone_linear_growth.projection_tendsto (c.martingale_from_chain Λ f) (c'.martingale_from_chain Λ f)).comp inj.tendsto_cofinite
  rw [step_function_structure_matrix_step_filtration_foundations.cofinite_limit_distance]
  refine (lim.congr fun s => ?_).limUnder_eq.symm
  simp [lattice_point_projection_formula, chain_threshold_structure.down_then_up_is_id]
  rfl
theorem one_point_map_eval_eq_scaled_div (s : OnePoint K) (z : M.F) :
    martingale_type_via_monotone_linear_growth.derivation_image s z (c.martingale_from_chain Λ f) = c.derivation_image (one_point_matrix_matrix_step_filtration_foundations (Λ.factorization_exponent_stability_result f s)) (Λ.Q f • z) / Λ.Q f := by
  have hQ : (Λ.Q f : ℝ) ≠ 0 := by simp [chain_threshold_structure.Q, Λ.q_pos.ne']
  set g := one_point_matrix_matrix_step_filtration_foundations (Λ.factorization_exponent_stability_result f s)
  have e : ∀ a, (c.step a).derivation_image g (Λ.Q f • z) = transfer_structure_embedding_tower_proportionality.derivation_image s z ((c.martingale_from_chain Λ f).step
      a) * Λ.Q f := fun a => by
    simp [g, step_function_structure_matrix_step_filtration_foundations.martingale_from_chain, transfer_structure_embedding_tower_proportionality.evaluation_agrees_on_generators, integral_element_structure.normalized_birkhoff_sum, hQ]
  have ring_hom_agreement_on_vanishing_elements : ∀ a S, c.step a = integral_element_structure.const S → (integral_element_structure.const S).derivation_image g (Λ.Q f • z) = Λ.Q f * fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv
      S) z :=
    fun a S hS => by
      rw [← hS, e]
      simp [step_function_structure_matrix_step_filtration_foundations.martingale_from_chain, step_approximation_integrability.gen_eq_of_const hS, transfer_structure_embedding_tower_proportionality.eval_eq_integral_on_sub, mul_comm]
  obtain ⟨a₀, h₀⟩ := c.low
  obtain ⟨a₁, h₁⟩ := c.high
  have top := (ring_hom_agreement_on_vanishing_elements a₀ ⊤ h₀).trans (by rw [step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm])
  have bot : (integral_element_structure.const ⊥ : integral_element_structure M).derivation_image g (Λ.Q f • z) = 0 := by simp [ring_hom_agreement_on_vanishing_elements a₁ ⊥ h₁, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero]
  have eq : ∀ a, transfer_structure_embedding_tower_proportionality.derivation_image s z ((c.martingale_from_chain Λ f).step a) - (if a ≤ 0 then transfer_structure_embedding_tower_proportionality.derivation_image s z (⊤ : transfer_structure_embedding_tower_proportionality Λ M) else
      0) =
      ((c.step a).derivation_image g (Λ.Q f • z) - if a ≤ 0 then (integral_element_structure.const ⊤ : integral_element_structure M).derivation_image g (Λ.Q f • z) else
          0) / Λ.Q f :=
    fun a => by
      rw [e, top, ← transfer_structure_embedding_tower_proportionality.map_sub_top_eq_top, transfer_structure_embedding_tower_proportionality.eval_eq_integral_on_sub, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm]
      split_ifs <;> simp [sub_div, hQ]
  have int := (step_approximation_integrability.integrable_step_composition_step_composition_integrability_3 c (fun b => b.derivation_image g (Λ.Q f • z)) bot).div_const (Λ.Q f
      : ℝ)
  rw [martingale_type_via_monotone_linear_growth.derivation_image, step_function_structure_entropy_decomposition_determinant.eq_integral (int.congr (ae_of_all _ fun a => (eq a).symm)), step_function_structure_matrix_step_filtration_foundations.derivation_image, ←
      integral_div]
  refine integral_congr_ae ((Measure.ae_ne volume 0).mono fun a (ha : a ≠ 0) => ?_)
  beta_reduce
  rw [eq, top, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition]
  rcases ha.lt_or_gt with h | h <;> simp [h, h.le, h.not_ge, h.le.not_gt]
theorem constructed_map_properties : (c.martingale_from_chain Λ f).martingale_integrable ∧ (c.martingale_from_chain Λ f).digit_weighted_with_piecewise_gamma ≤ c.digit_weighted_with_piecewise_gamma / Λ.Q f := by
  have le : (c.martingale_from_chain Λ f).cyclic_vector_property_cartan_subalgebra_spectral ≤ ENNReal.ofReal (c.digit_weighted_with_piecewise_gamma / Λ.Q f) := by
    rw [step_function_structure_matrix_step_filtration_foundations.digit_weighted_with_piecewise_gamma, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((step_approximation_integrability.integrable_cocycle
        c).div_const _)
      (ae_of_all _ fun a => div_nonneg (c.step a).digit_extraction_is_nonnegative (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => transfer_structure_embedding_tower_proportionality.norm_of_generator_bound f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le, ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (integral_nonneg fun a => (c.step a).digit_extraction_is_nonnegative) (Λ.Q f).coe_nonneg) le⟩
end step_function_structure_matrix_step_filtration_foundations
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
