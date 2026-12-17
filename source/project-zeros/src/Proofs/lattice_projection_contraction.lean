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
theorem approximation_by_lattice_points {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : step_function_structure_matrix_step_filtration_foundations M, dist ξ (c.martingale_from_chain Λ f) ≤ ε ∧ dist η (c'.martingale_from_chain Λ f) ≤ ε :=
  ((eventually_ge_atTop f₀).and ((step_approximation_integrability.approximate_step_sequence ξ hε).and
    (step_approximation_integrability.approximate_step_sequence η hε))).exists.imp
      fun _ ⟨hf, ⟨c, hc⟩, c', hc'⟩ => ⟨hf, c, c', hc, hc'⟩
theorem approximation_preserving_height_bound (h : ξ.martingale_integrable) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : step_function_structure_matrix_step_filtration_foundations M, dist ξ (c.martingale_from_chain Λ f) ≤ ε ∧ c.sup_value / Λ.Q f ≤ ξ.sup_value + ε :=
  ((eventually_ge_atTop f₀).and (step_approximation_integrability.approximate_step_sequence_with_degree_bound_step_approximation_integrability_3 h hε)).exists
theorem liminf_lower_semi_continuity (x : ℕ → martingale_type_via_monotone_linear_growth Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.residual_half_max ≤ liminf (fun n => (x n).residual_half_max) atTop :=
  le_of_forall_lt_imp_le_of_dense fun d hd =>
    le_liminf_of_le (h := (h.eventually (step_approximation_integrability.step_function_integral_lower_semicontinuous ξ d hd)).mono fun _ => le_of_lt)
theorem projection_of_projection : (ξ.support_pair s).pushforward_measure = ξ.pushforward_measure := step_function_structure_entropy_decomposition_determinant.map_preserves_measure _ _ _ ξ
theorem evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 : norm_from_origin (ξ.support_pair s) = norm_from_origin ξ := (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ ξ ξ).2
theorem smul_eq_filtration_winding_number_lattice (a : ℝ≥0) : (a • ξ).support_pair s = a • ξ.support_pair s := step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps _ _ _ a ξ
theorem inner_product_monotone_under_evaluation : inner_product_form ξ η ≤ inner_product_form (ξ.support_pair s) (η.support_pair s) := (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ ξ η).1
theorem projection_distance_contraction : dist (ξ.support_pair s) (η.support_pair s) ≤ dist ξ η := by
  simpa [martingale_type_via_monotone_linear_growth.support_pair] using (step_function_structure_entropy_decomposition_determinant.map_lipschitz_one (type_c.ev s) (type_c.elem_val_eq s) (type_c.top_eval_is_top_complete_lattice_valuation_rank_3 s)).dist_le_mul ξ η
theorem projection_tendsto : Tendsto (fun s => inner_product_form (ξ.support_pair s) (η.support_pair s)) cofinite (𝓝 (inner_product_form ξ η)) :=
  step_function_structure_entropy_decomposition_determinant.tendsto_pairwise_distance_general (fun s : OnePoint K => type_c.ev (Λ := Λ) (M := M) s) type_c.elem_val_eq type_c.top_eval_is_top_complete_lattice_valuation_rank_3
    type_c.inf_tendsto ξ η
theorem map_add_under_bound (h : inner_product_form (ξ.support_pair s) (η.support_pair s) ≤ inner_product_form ξ η) : support_pair (ξ ⊞₂ η) s = ξ.support_pair s ⊞₂ η.support_pair s :=
  step_function_structure_entropy_decomposition_determinant.norm_preserving_implies_add_hom _ _ _ ξ η (h.antisymm (inner_product_monotone_under_evaluation ξ η s))
theorem projection_injectivity (h : ∀ s, ξ.support_pair s = η.support_pair s) : ξ = η :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => type_c.ext fun s => congrArg (step_function_structure_entropy_decomposition_determinant.step · a) (h s))
theorem principal_projection_identity : (c_of_sub_eval Λ z).support_pair s = z := step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (step_function_structure_entropy_decomposition_determinant.map_step_eq_apply _ _ _ _ a).trans rfl)
theorem frame_distance_equality : inner_product_form (c_of_sub_eval Λ z) (c_of_sub_eval Λ z') = inner_product_form z z' := step_function_structure_entropy_decomposition_determinant.inner_eq_under_map _ _ _ (fun a b => type_c.preserves_meet a b) z z'
theorem principal_smul_compat (a : ℝ≥0) : c_of_sub_eval Λ (a • z) = a • c_of_sub_eval Λ z := step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps _ _ _ a z
theorem principal_norm_zero : (c_of_sub_eval Λ z).residual_half_max = 0 :=
  (lintegral_congr fun a => type_c.norm_of_trivial_sub_zero (z.step a)).trans lintegral_zero
end martingale_type_via_monotone_linear_growth
namespace step_function_structure_matrix_step_filtration_foundations
variable (c c' : step_function_structure_matrix_step_filtration_foundations M) (f : ℕ)
theorem lattice_point_projection_formula (s : OnePoint K) : (c.martingale_from_chain Λ f).support_pair s = c.support_pair (def_height_bounds_and_constructions_3 (Λ.tensor_decomposition_full f s)) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (step_function_structure_entropy_decomposition_determinant.map_step_eq_apply _ _ _ _ a).trans rfl)
theorem lattice_point_pairing_formula : inner_product_form (c.martingale_from_chain Λ f) (c'.martingale_from_chain Λ f) = c.cofinite_limit_distance c' := by
  have inj : Function.Injective fun s : K => Λ.up f s := fun a b e => by
    simpa [chain_threshold_structure.down_then_up_is_id] using congrArg (Λ.tensor_decomposition_full f) e
  have lim := (martingale_type_via_monotone_linear_growth.projection_tendsto (c.martingale_from_chain Λ f) (c'.martingale_from_chain Λ f)).comp inj.tendsto_cofinite
  rw [step_function_structure_matrix_step_filtration_foundations.cofinite_limit_distance]
  refine (lim.congr fun s => ?_).limUnder_eq.symm
  simp [lattice_point_projection_formula, chain_threshold_structure.down_then_up_is_id]
  rfl
theorem one_point_map_eval_eq_scaled_div (s : OnePoint K) (z : M.F) :
    martingale_type_via_monotone_linear_growth.lipschitz_extension s z (c.martingale_from_chain Λ f) = c.lipschitz_extension (matrix_from_fin3 (Λ.tensor_decomposition_full f s)) (Λ.Q f • z) / Λ.Q f := by
  have hQ : (Λ.Q f : ℝ) ≠ 0 := by simp [chain_threshold_structure.Q, Λ.q_pos.ne']
  set g := matrix_from_fin3 (Λ.tensor_decomposition_full f s)
  have e : ∀ a, (c.step a).lipschitz_extension g (Λ.Q f • z) = type_c.lipschitz_extension s z ((c.martingale_from_chain Λ f).step
      a) * Λ.Q f := fun a => by
    simp [g, step_function_structure_matrix_step_filtration_foundations.martingale_from_chain, type_c.evaluation_agrees_on_generators, integral_element_structure.normalized_birkhoff_sum, hQ]
  have c_of_sub_eval : ∀ a S, c.step a = integral_element_structure.const S → (integral_element_structure.const S).lipschitz_extension g (Λ.Q f • z) = Λ.Q f * inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule
      S) z :=
    fun a S hS => by
      rw [← hS, e]
      simp [step_function_structure_matrix_step_filtration_foundations.martingale_from_chain, step_approximation_integrability.gen_eq_of_const hS, type_c.eval_eq_integral_on_sub, mul_comm]
  obtain ⟨a₀, h₀⟩ := c.low
  obtain ⟨a₁, h₁⟩ := c.high
  have top := (c_of_sub_eval a₀ ⊤ h₀).trans (by rw [step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm])
  have bot : (integral_element_structure.const ⊥ : integral_element_structure M).lipschitz_extension g (Λ.Q f • z) = 0 := by simp [c_of_sub_eval a₁ ⊥ h₁, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero]
  have eq : ∀ a, type_c.lipschitz_extension s z ((c.martingale_from_chain Λ f).step a) - (if a ≤ 0 then type_c.lipschitz_extension s z (⊤ : type_c Λ M) else
      0) =
      ((c.step a).lipschitz_extension g (Λ.Q f • z) - if a ≤ 0 then (integral_element_structure.const ⊤ : integral_element_structure M).lipschitz_extension g (Λ.Q f • z) else
          0) / Λ.Q f :=
    fun a => by
      rw [e, top, ← type_c.map_sub_top_eq_top, type_c.eval_eq_integral_on_sub, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm]
      split_ifs <;> simp [sub_div, hQ]
  have int := (step_approximation_integrability.integrable_step_composition_step_composition_integrability_3 c (fun b => b.lipschitz_extension g (Λ.Q f • z)) bot).div_const (Λ.Q f
      : ℝ)
  rw [martingale_type_via_monotone_linear_growth.lipschitz_extension, step_function_structure_entropy_decomposition_determinant.eq_integral (int.congr (ae_of_all _ fun a => (eq a).symm)), step_function_structure_matrix_step_filtration_foundations.lipschitz_extension, ←
      integral_div]
  refine integral_congr_ae ((Measure.ae_ne volume 0).mono fun a (ha : a ≠ 0) => ?_)
  beta_reduce
  rw [eq, top, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous]
  rcases ha.lt_or_gt with h | h <;> simp [h, h.le, h.not_ge, h.le.not_gt]
theorem constructed_map_properties : (c.martingale_from_chain Λ f).martingale_integrable ∧ (c.martingale_from_chain Λ f).sup_value ≤ c.sup_value / Λ.Q f := by
  have le : (c.martingale_from_chain Λ f).residual_half_max ≤ ENNReal.ofReal (c.sup_value / Λ.Q f) := by
    rw [step_function_structure_matrix_step_filtration_foundations.sup_value, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((step_approximation_integrability.integrable_cocycle
        c).div_const _)
      (ae_of_all _ fun a => div_nonneg (c.step a).digit_extraction_is_nonnegative (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => type_c.norm_of_generator_bound f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le, ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (integral_nonneg fun a => (c.step a).digit_extraction_is_nonnegative) (Λ.Q f).coe_nonneg) le⟩
end step_function_structure_matrix_step_filtration_foundations
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
