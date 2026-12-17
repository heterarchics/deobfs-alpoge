module

public import Proofs.finite_height_step_function

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
namespace height_function_weighted_sum_integrability
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_function_data_structure M k) (Λ : chain_threshold_structure K)
variable {nd : Fin k → OnePoint K}

theorem gamma_eigenvalue_decomposition {v : Fin k} {s : OnePoint K} (h : D.linear_2 v (scaled_base_point s) = 0) : ∃ c : K, D.g v 0 = c • one_point_to_matrix_matrix_step_filtration_foundations s 0 := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun j => ?_⟩
    fin_cases j
    · simpa [matrix_step_function_data_structure.linear_2, scaled_base_point, one_point_to_matrix_matrix_step_filtration_foundations] using h
    · simp [one_point_to_matrix_matrix_step_filtration_foundations]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun j => ?_⟩
    fin_cases j
    · simp [one_point_to_matrix_matrix_step_filtration_foundations]
    · simpa [matrix_step_function_data_structure.linear_2, scaled_base_point, one_point_to_matrix_matrix_step_filtration_foundations, eq_neg_iff_add_eq_zero, add_comm] using h

theorem nd_injective_of_val_zero (hg : ∀ v, D.linear_2 v (scaled_base_point (nd v)) = 0) : Function.Injective nd := fun v w e => by
  by_contra ne
  obtain ⟨c, hc⟩ := gamma_eigenvalue_decomposition D (hg v)
  obtain ⟨c', hc'⟩ := gamma_eigenvalue_decomposition D (hg w)
  refine D.reduced_matrix_construction ne ?_
  rw [hc, hc', e]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem up_frobenius (s : OnePoint K) (a : Fin 2) : one_point_to_matrix_matrix_step_filtration_foundations (Λ.up 1 s) 0 a = Λ.φ (one_point_to_matrix_matrix_step_filtration_foundations s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [one_point_to_matrix_matrix_step_filtration_foundations, chain_threshold_structure.up]

def construct_twisted_object (inj : Function.Injective nd) (f : ℕ) : matrix_step_function_data_structure M k :=
  mk_configured_data ((lambda_map_injective Λ f).comp inj) (fun v => Λ.Q f • D.z v) (fun v => Λ.q ^ f * D.R v)
    fun v => (D.int v).smul (Λ.q ^ f)

variable [Infinite K] (inj : Function.Injective nd) (hg : ∀ v, D.linear_2 v (scaled_base_point (nd v)) = 0)

include hg in
theorem eval_on_up_one_point (f : ℕ) (s : OnePoint K) :
    (construct_twisted_object D Λ inj f).mk_step_function_data.ef (scaled_base_point (Λ.ex_power_is_in_image_e f s)) = Λ.Q f • D.mk_step_function_data.ef (scaled_base_point s) := by
  induction f with
  | zero =>
    have := scaling_under_embedding_shift (construct_twisted_object D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v => by simpa [construct_twisted_object, mk_configured_data] using gamma_eigenvalue_decomposition D (hg v))
      (fun v => by simp [construct_twisted_object, mk_configured_data, lambda_Q_zero_eq_one]) (fun w hw => absurd ⟨w, rfl⟩ hw) (scaled_base_point s) 1 one_ne_zero
    simpa [lambda_Q_zero_eq_one] using this.symm
  | succ f ih =>
    rw [norm_scalars_under_field_embedding Λ (construct_twisted_object D Λ inj f) (construct_twisted_object D Λ inj (f + 1))
      (fun v a => (congrArg (one_point_to_matrix_matrix_step_filtration_foundations · 0 a) (Λ.frobenius_up_succ_commutes f (nd v)).symm).trans (up_frobenius Λ _ a))
      (fun v => (congrArg (· • D.z v) (Q_succ_recurrence Λ f)).trans (mul_smul _ _ _)) _ (pair_s_one_ne_zero _),
      ← Λ.up_decomposition, Λ.frobenius_up_succ_commutes, ih, Q_succ_recurrence, mul_smul]

include hg in
theorem scales_by_Q_f (f : ℕ) : (construct_twisted_object D Λ inj f).mk_step_function_data.martingale_from_chain Λ f = Λ.Q f • D.mk_step_function_data.martingale_from_chain Λ 0 :=
  transcendental_extension_transcendental_valuation_approximation_2.map_injective_martingale_evaluation_projection_properties _ _ fun s => by
    rw [step_function_structure_matrix_step_filtration_foundations.coercion_commutes_with_map, eval_on_up_one_point D Λ inj hg, transcendental_extension_transcendental_valuation_approximation_2.scalar_multiplication_commutes_with_evaluation, step_function_structure_matrix_step_filtration_foundations.coercion_commutes_with_map, Λ.zero_id_frobenius_data_up_down_maps]

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (hN : finset_enumerated_by N nd) (hz : ∀ v, D.z v = z (nd v))
include hN hz

theorem equals_norm_div_Q (f : ℕ) (c : step_function_structure_matrix_step_filtration_foundations M) : height_lower_approx Λ N z f c = (construct_twisted_object D Λ hN.inj f).filtered_ring_structure_witt_verschiebung_filtration c / Λ.Q f := by
  rw [height_lower_approx, hN.supported_on_finset_sum_eq, matrix_step_function_data_structure.filtered_ring_structure_witt_verschiebung_filtration, sub_div, Finset.sum_div]
  refine congrArg (· - _) (Finset.sum_congr rfl fun v _ => ?_)
  rw [step_function_structure_matrix_step_filtration_foundations.evaluation_of_transformed_element_integral_step_evaluation_transform, ← hz, ← c.ergodic_avg_eq_finite_c ((construct_twisted_object D Λ hN.inj f).det v) ((construct_twisted_object D Λ hN.inj f).int v)]
  rfl

include hg

theorem upper_bound_height_function_weighted_sum_integrability (f : ℕ) (c : step_function_structure_matrix_step_filtration_foundations M) : height_lower_approx Λ N z f c ≤ inner_product_form (c.martingale_from_chain Λ f) (D.mk_step_function_data.martingale_from_chain Λ 0) := by
  rw [equals_norm_div_Q D Λ hN hz, div_le_iff₀' (NNReal.coe_pos.2 (Λ.Q_pos f)), ← bregman_smul_right,
    ← scales_by_Q_f D Λ hN.inj hg, step_function_structure_matrix_step_filtration_foundations.inner_product_of_transformed_elements]
  exact matrix_step_function_data_structure.linear_degree_bound _ c

theorem norm_bound_for_integral_element {ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M} (h : ξ.martingale_integrable) : transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration N z ξ ≤ inner_product_form ξ (D.mk_step_function_data.martingale_from_chain Λ 0) := by
  obtain ⟨f, c, low, lim, ideal_restriction_norm_bound, le⟩ := height_approx_sequence_exists N z h
  exact le_of_tendsto_of_tendsto' ideal_restriction_norm_bound ((inner_continuous_normed_cone_structure_2.tendsto (ξ, _)).comp (lim.prodMk_nhds tendsto_const_nhds))
    fun n => (le n).trans (upper_bound_height_function_weighted_sum_integrability D Λ hg hN hz _ _)

theorem Q_squared_le_norm_of_base : norm_from_origin (D.mk_step_function_data.martingale_from_chain Λ 0) ^ 2 ≤ transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration N z (D.mk_step_function_data.martingale_from_chain Λ 0) := by
  have e : D.mk_step_function_data.martingale_from_chain Λ 0 = (construct_twisted_object D Λ hN.inj 0).mk_step_function_data.martingale_from_chain Λ 0 := by
    rw [scales_by_Q_f D Λ hN.inj hg, lambda_Q_zero_eq_one, one_smul]
  rw [e, ← dist_self_eq_norm_sq, step_function_structure_matrix_step_filtration_foundations.inner_product_of_transformed_elements, ← matrix_step_function_data_structure.defect_equals_self_pairing]
  simpa [equals_norm_div_Q D Λ hN hz, lambda_Q_zero_eq_one] using height_lower_approx_le_height (Λ := Λ) N z 0 (construct_twisted_object D Λ hN.inj 0).mk_step_function_data

end height_function_weighted_sum_integrability
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
