module
public import Proofs.finite_dg_mass_structure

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

theorem gamma_eigenvalue_decomposition {v : Fin k} {s : OnePoint K} (h : D.linear_combination_of_evaluations v (scaled_y0 s) = 0) : ∃ c : K, D.g v 0 = c • one_point_matrix_matrix_step_filtration_foundations s 0 :=
  by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun i => ?_⟩
    simp [matrix_step_function_data_structure.linear_combination_of_evaluations, scaled_y0] at h
    fin_cases i <;> simp [one_point_matrix_matrix_step_filtration_foundations, h]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun i => ?_⟩
    simp [matrix_step_function_data_structure.linear_combination_of_evaluations, scaled_y0] at h
    fin_cases i <;> simp [one_point_matrix_matrix_step_filtration_foundations]
    linear_combination h

theorem nd_injective (hg : ∀ v, D.linear_combination_of_evaluations v (scaled_y0 (nd v)) = 0) : Function.Injective nd := by
  intro v w hvw
  by_contra kernel_nonzero
  obtain ⟨c, hc⟩ := gamma_eigenvalue_decomposition D (hg v)
  obtain ⟨c', hc'⟩ := gamma_eigenvalue_decomposition D (hg w)
  apply D.reduced_matrix_construction kernel_nonzero
  rw [hc, hc', hvw]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem norm_up_pow_mul (s : OnePoint K) (a : Fin 2) : one_point_matrix_matrix_step_filtration_foundations (Λ.up 1 s) 0 a = Λ.φ (one_point_matrix_matrix_step_filtration_foundations s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [chain_threshold_structure.up, one_point_matrix_matrix_step_filtration_foundations]

def construct_twisted_object (inj : Function.Injective nd) (f : ℕ) : matrix_step_function_data_structure M k :=
  construct_diagram_data ((lambda_injective Λ f).comp inj) (fun v => Λ.Q f • D.z v) (fun v => Λ.q ^ f * D.R v)
    fun v => (D.int v).smul (Λ.q ^ f)

variable [Infinite K] (inj : Function.Injective nd) (hg : ∀ v, D.linear_combination_of_evaluations v (scaled_y0 (nd v)) = 0)

include hg in
theorem iterated_map_scaling (f : ℕ) (s : OnePoint K) :
    (construct_twisted_object D Λ inj f).prime_power_vanishing.box_sum_over_finite_set (scaled_y0 (Λ.factorization_exponent_stability_result f s)) = Λ.Q f • D.prime_power_vanishing.box_sum_over_finite_set (scaled_y0 s) := by
  induction f generalizing s with
  | zero =>
    have e := shift_under_embedding (construct_twisted_object D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v => by simpa [construct_twisted_object, construct_diagram_data] using gamma_eigenvalue_decomposition D (hg v))
      (fun v => by simp [construct_twisted_object, construct_diagram_data, lambda_Q_zero_eq_one]) (fun w hw => (hw ⟨w, rfl⟩).elim) (scaled_y0 s) 1 one_ne_zero
    simp only [one_smul, Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at e
    simp [e, lambda_Q_zero_eq_one]
  | succ f ih =>
    rw [volume_scaling_under_field_homomorphism Λ (construct_twisted_object D Λ inj f) (construct_twisted_object D Λ inj (f + 1))
      (fun v a => by simp [construct_twisted_object, construct_diagram_data, ← norm_up_pow_mul, chain_threshold_structure.up_one_down_succ_eq_down])
      (fun v => by simp [construct_twisted_object, construct_diagram_data, q_succ_eq_q_mul_qf, mul_smul]) _ (one_point_coord_nonzero _),
      ← chain_threshold_structure.up_one_decomposition, chain_threshold_structure.up_one_down_succ_eq_down, ih, q_succ_eq_q_mul_qf, mul_smul]

include hg in
theorem iterated_derivative_scaling (f : ℕ) : (construct_twisted_object D Λ inj f).prime_power_vanishing.martingale_from_chain Λ f = Λ.Q f • D.prime_power_vanishing.martingale_from_chain Λ 0 :=
  martingale_type_via_monotone_linear_growth.projection_injectivity _ _ fun s => by
  rw [step_function_structure_matrix_step_filtration_foundations.lattice_point_projection_formula, iterated_map_scaling D Λ inj hg, martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice, step_function_structure_matrix_step_filtration_foundations.lattice_point_projection_formula, chain_threshold_structure.down_zero_is_id]

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (hN : finset_enumerated_by N nd) (hz : ∀ v, D.z v = z (nd v))
include hN hz

theorem coefficient_formula_height_function_weighted_sum_integrability (f : ℕ) (c : step_function_structure_matrix_step_filtration_foundations M) : height_lower_approx Λ N z f c = (construct_twisted_object D Λ hN.inj f).filtered_ring_structure_witt_verschiebung_filtration c / Λ.Q f := by
  rw [height_lower_approx, matrix_step_function_data_structure.filtered_ring_structure_witt_verschiebung_filtration, hN.sum_over_enumeration, sub_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [step_function_structure_matrix_step_filtration_foundations.one_point_map_eval_eq_scaled_div, ← hz]
  congr 1
  exact step_function_structure_matrix_step_filtration_foundations.c_trunc_eq_c_finite ((construct_twisted_object D Λ hN.inj f).det v) c ((construct_twisted_object D Λ hN.inj f).int v)

include hg

theorem coefficient_upper_bound_height_function_weighted_sum_integrability (f : ℕ) (c : step_function_structure_matrix_step_filtration_foundations M) : height_lower_approx Λ N z f c ≤ fin_sum_inclusion (c.martingale_from_chain Λ f) (D.prime_power_vanishing.martingale_from_chain Λ 0) := by
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.q_positive f
  rw [coefficient_formula_height_function_weighted_sum_integrability D Λ hN hz, div_le_iff₀ hQ]
  calc _ ≤ c.cofinite_limit_distance (construct_twisted_object D Λ hN.inj f).prime_power_vanishing := matrix_step_function_data_structure.norm_le_total_norm _ c
    _ = _ := by
      rw [← step_function_structure_matrix_step_filtration_foundations.lattice_point_pairing_formula c _ f (Λ := Λ), iterated_derivative_scaling D Λ hN.inj hg, inner_smul_right_normed_cone_structure, mul_comm]

theorem norm_bound_by_comparison {ξ : martingale_type_via_monotone_linear_growth Λ M} (h : ξ.martingale_integrable) : martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N z ξ ≤ fin_sum_inclusion ξ (D.prime_power_vanishing.martingale_from_chain Λ 0) := by
  obtain ⟨f, c, low, hc, diag_conjugator_low_eigenvalue, hle⟩ := approximation_by_shifted_elements N z h
  have hcont : Continuous fun x : martingale_type_via_monotone_linear_growth Λ M => fin_sum_inclusion x (D.prime_power_vanishing.martingale_from_chain Λ 0) :=
    continuous_inner_product_identities_2.comp (continuous_id.prodMk continuous_const)
  exact le_of_tendsto_of_tendsto' diag_conjugator_low_eigenvalue ((hcont.tendsto ξ).comp hc)
    fun n => (hle n).trans (coefficient_upper_bound_height_function_weighted_sum_integrability D Λ hg hN hz _ _)

theorem squared_norm_lower_bound : p_adic_norm_formula (D.prime_power_vanishing.martingale_from_chain Λ 0) ^ 2 ≤ martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N z (D.prime_power_vanishing.martingale_from_chain Λ 0) := by
  have h0 := iterated_derivative_scaling D Λ hN.inj hg 0
  rw [lambda_Q_zero_eq_one, one_smul] at h0
  have e := le_shift_height_function_weighted_sum_integrability N z 0 (construct_twisted_object D Λ hN.inj 0).prime_power_vanishing (Λ := Λ)
  rw [coefficient_formula_height_function_weighted_sum_integrability D Λ hN hz, lambda_Q_zero_eq_one, NNReal.coe_one, div_one, matrix_step_function_data_structure.norm_of_d_eq_total_norm,
    ← step_function_structure_matrix_step_filtration_foundations.lattice_point_pairing_formula _ _ 0 (Λ := Λ), h0, norm_sq_eq_sq_norm] at e
  exact e

end height_function_weighted_sum_integrability
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
