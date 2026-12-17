module
public import Proofs.cone_weighted_sum_decomp
public import Proofs.cone_energy_form

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_energy_and_norm_expansion
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (B : admissible_data_probabilistic_independence_bounds p M)

theorem cone_norm_expansion_single_gamma {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, transcendence_setup_transcendence_approximation_main B γ (y v)) (s : OnePoint (ZMod p)) :
    p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => (ω v • lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ v ⊞₂ β v • lipschitz_homomorphism_fiber_function.V B γ) ⊞₂ y v) s) ^ 2 =
      (2 * ((∑ v ∈ N, (ω v : ℝ)) / 2 + ∑ v ∈ N, (β v : ℝ)) ^ 2 + (limiting_density N ω : ℝ) ^ 2 / 2) *
          ∫ μ, (γ μ * γ μ : ℝ) ∂B.m + p_adic_norm_formula (fibonacci_map_zmod_p p N y s) ^ 2 := by
  rw [cone_energy_and_norm_expansion.cone_weighted_sum_decomposition B hγ hI N ω β hy s]
  have hV : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (V B γ) (V' B γ) := V_V_prime_orthogonal B hγ
  set Y := fibonacci_map_zmod_p p N y s with h_y_def_4
  set u := stabilization_map_probabilistic_independence_bounds_3 N ω s
  set δ := limiting_density N ω
  set c := ∑ v ∈ N, (ω v * (1 / 2) + β v) with hc
  obtain ⟨mem_inf_left, h_log_height_4, y_subset_valuation_subring, cone_eval_zero_result⟩ := cone_energy_and_norm_expansion.cone_construction_eval_zero B hγ hy s u
  obtain ⟨t, ht⟩ := cone_energy_and_norm_expansion.onepoint_ne_exists hγ u
  obtain ⟨h_height_lower, ht_bound_2, -, -⟩ := cone_energy_and_norm_expansion.cone_construction_eval_zero B hγ hy s t
  have aeval_rename_eq : fin_sum_inclusion Y (half_sum_def B γ u) = 0 := cone_energy_and_norm_expansion.midpoint_pairing_vanishes B hγ ht mem_inf_left h_log_height_4 h_height_lower ht_bound_2
  obtain ⟨h_lv_zero, h_mod_reduction_loc⟩ := cone_energy_and_norm_expansion.cone_line_eval_V_zero B hγ u
  have sieve_param_cond : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (V B γ) (V' B γ) (δ • half_sum_def B γ u ⊞₂ Y) :=
    cone_energy_and_norm_expansion.cone_parallel_add hV (cone_energy_and_norm_expansion.cone_parallel_smul (nonneg_pairing_implies_VV B hγ hγ u).1 _) (relation_at N s hV fun v boolean_component_weight => transcendence_setup_transcendence_approximation_main.nonneg_pairing_implies_VV hγ (hy v boolean_component_weight))
  have hWV : fin_sum_inclusion (δ • half_sum_def B γ u ⊞₂ Y) (V B γ) = 0 := by
    have h1 := additive_pairing (V B γ) (δ • half_sum_def B γ u) Y
    have h2 := additive_pairing (V' B γ) (δ • half_sum_def B γ u) Y
    rw [hermitian_trace_form_symmetric (V B γ) (δ • half_sum_def B γ u), hermitian_trace_form_symmetric (V B γ) Y, hermitian_trace_form_symmetric (V B γ) (_ ⊞₂ _), inner_smul_left_nnreal, h_lv_zero, y_subset_valuation_subring] at h1
    rw [hermitian_trace_form_symmetric (V' B γ) (δ • half_sum_def B γ u), hermitian_trace_form_symmetric (V' B γ) Y, hermitian_trace_form_symmetric (V' B γ) (_ ⊞₂ _), inner_smul_left_nnreal, h_mod_reduction_loc, cone_eval_zero_result] at h2
    unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at sieve_param_cond
    linarith
  have kernel_nonzero : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have h_exp_v_ge_one : p_adic_norm_formula (V B γ) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    rw [(v_vprime_decomposition_lipschitz_homomorphism_fiber_function B hγ kernel_nonzero).1, norm_sq_expansion, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, inner_product_vv_same_diff B hγ hγ, inner_product_vv_same_diff B hγ hγ,
      inner_product_vv_same_diff B hγ hγ, if_pos rfl, if_pos rfl, if_neg kernel_nonzero]
    ring
  have h_reg_cond : p_adic_norm_formula (half_sum_def B γ u) ^ 2 = (1 / 2) * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    have h := congrArg (fun x => p_adic_norm_formula x ^ 2) (half_convolution_decomposition B hγ u).1
    rw [norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, h_lv_zero, ← norm_sq_eq_sq_norm (lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations B γ u), inner_product_vv_same_diff B hγ hγ,
      if_pos rfl] at h
    rw [mul_pow, h_exp_v_ge_one] at h
    push_cast at h
    linarith
  rw [norm_sq_expansion, norm_sq_expansion, norm_smul_nnreal, norm_smul_nnreal, inner_smul_right_normed_cone_structure, hWV, inner_smul_left_nnreal, hermitian_trace_form_symmetric (half_sum_def B γ u) Y, aeval_rename_eq,
    mul_pow, mul_pow, h_exp_v_ge_one, h_reg_cond, hc]
  push_cast [Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  ring


theorem summable_preserves_property_p {ι : Type} (γ : ι → ℝ → ℝ≥0) (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (a : ι → ℝ≥0) (S : Finset ι) :
    measurable_bdd_above_on_Ico p (∑ i ∈ S, a i • γ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact measurable_bdd_above_on_Ico.const 0
  | insert i S _ ih =>
    rw [Finset.sum_insert ‹_›]
    exact ((hγ i).smul (a i)).add ih

theorem disjoint_supports_orthogonal_cone_energy_and_norm_expansion {ι : Type} (γ : ι → ℝ → ℝ≥0) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a : ι → ℝ≥0) {S : Finset ι} {i : ι} (hi : i ∉ S) (μ : ℝ) : γ i μ * (∑ j ∈ S, a j • γ j) μ = 0 := by
  rw [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, hdisj i j hij μ, mul_zero]

theorem V_at_zero_is_zero_cone_energy_and_norm_expansion : V B 0 = 0 := by
  have height_zero_one_bound_2 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have h0 : measurable_bdd_above_on_Ico p (0 : ℝ → ℝ≥0) := measurable_bdd_above_on_Ico.const 0
  rw [(v_vprime_decomposition_lipschitz_homomorphism_fiber_function B h0 height_zero_one_bound_2).1]
  have hz : ∀ t, B.F 0 (one_point_to_finsupp t) = 0 := fun t => B_F_zero_on_Ico B h0 (one_point_embedding_nonzero t) (fun _ _ => rfl)
  show B.F 0 (one_point_to_finsupp _) ⊞₂ B.F 0 (one_point_to_finsupp _) = 0
  rw [hz, hz, op_zero_right]

theorem zero_inputs_gives_zero (N : Finset (OnePoint (ZMod p))) (μ : ℝ) :
    cone_energy_form N (fun _ => (0 : ℝ → ℝ≥0)) (fun _ => 0) μ = 0 := by
  simp [cone_energy_form, cone_sum_zero_function]

theorem cone_norm_expansion_general {ι : Type} [DecidableEq ι] (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, ∀ γ, measurable_bdd_above_on_Ico p γ → transcendence_setup_transcendence_approximation_main B γ (y v))
    (γ : ι → ℝ → ℝ≥0) (I : ι → Set ℝ) (hI : ∀ i, γ i = (I i).indicator Real.toNNReal)
    (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a b : OnePoint (ZMod p) → ι → ℝ≥0) (S : Finset ι) :
    p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => (linear_combination_of_evaluations B (∑ i ∈ S, a v i • γ i) v ⊞₂ V B (∑ i ∈ S, b v i • γ i)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, cone_energy_form N (fun v => ∑ i ∈ S, a v i • γ i) (fun v => ∑ i ∈ S, b v i • γ i) μ ∂B.m +
        p_adic_norm_formula (fibonacci_map_zmod_p p N y s) ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have e : ∀ v ∈ N, (linear_combination_of_evaluations B (0 : ℝ → ℝ≥0) v ⊞₂ V B 0) ⊞₂ y v = y v := by
      intro v _
      show (B.F 0 (one_point_to_finsupp v) ⊞₂ V B 0) ⊞₂ y v = y v
      have h0 : measurable_bdd_above_on_Ico p (0 : ℝ → ℝ≥0) := measurable_bdd_above_on_Ico.const 0
      rw [B_F_zero_on_Ico B h0 (one_point_embedding_nonzero v) (fun _ _ => rfl), V_at_zero_is_zero_cone_energy_and_norm_expansion, op_zero_right, op_commutativity,
        op_zero_right]
    rw [sum_map_congruence N s e]
    simp only [zero_inputs_gives_zero, integral_zero, zero_add]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have h_pair_7 : ∀ v, measurable_bdd_above_on_Ico p (∑ j ∈ S, a v j • γ j) := fun v => summable_preserves_property_p γ hγ (a v) S
    have h_exists_bound : ∀ v, measurable_bdd_above_on_Ico p (∑ j ∈ S, b v j • γ j) := fun v => summable_preserves_property_p γ hγ (b v) S
    have e1 : fibonacci_map_zmod_p p N (fun v => (linear_combination_of_evaluations B (a v i • γ i + ∑ j ∈ S, a v j • γ j) v ⊞₂
        V B (b v i • γ i + ∑ j ∈ S, b v j • γ j)) ⊞₂ y v) s =
        fibonacci_map_zmod_p p N (fun v => (a v i • linear_combination_of_evaluations B (γ i) v ⊞₂ b v i • V B (γ i)) ⊞₂
          ((linear_combination_of_evaluations B (∑ j ∈ S, a v j • γ j) v ⊞₂ V B (∑ j ∈ S, b v j • γ j)) ⊞₂ y v)) s :=
      sum_map_congruence N s fun v boolean_component_weight => butterfly_exchange_law B (hγ i) (hγ i) (h_pair_7 v) (h_exists_bound v) _ _ (hy v boolean_component_weight) v
    have hy' : ∀ v ∈ N, transcendence_setup_transcendence_approximation_main B (γ i) ((linear_combination_of_evaluations B (∑ j ∈ S, a v j • γ j) v ⊞₂ V B (∑ j ∈ S, b v j • γ j)) ⊞₂ y v) :=
      fun v boolean_component_weight => cone_orthogonality_preservation B (hγ i) (h_pair_7 v) (h_exists_bound v) (disjoint_supports_orthogonal_cone_energy_and_norm_expansion γ hdisj (a v) hi)
        (disjoint_supports_orthogonal_cone_energy_and_norm_expansion γ hdisj (b v) hi) (hy v boolean_component_weight) v
    have h2 := cone_norm_expansion_single_gamma B (hγ i) (hI i) N (fun v => a v i) (fun v => b v i) hy' s
    beta_reduce at h2
    rw [e1, h2, ih]
    have g_inverse_lipschitz : ∫ μ, cone_energy_form N (fun v => a v i • γ i + ∑ j ∈ S, a v j • γ j)
        (fun v => b v i • γ i + ∑ j ∈ S, b v j • γ j) μ ∂B.m =
        (2 * ((∑ v ∈ N, (a v i : ℝ)) / 2 + ∑ v ∈ N, (b v i : ℝ)) ^ 2 + (limiting_density N (fun v => a v i) : ℝ) ^ 2 / 2) *
          ∫ μ, (γ i μ * γ i μ : ℝ) ∂B.m +
        ∫ μ, cone_energy_form N (fun v => ∑ j ∈ S, a v j • γ j) (fun v => ∑ j ∈ S, b v j • γ j) μ ∂B.m := by
      rw [← integral_const_mul, ← integral_add ((product_gamma_integrable (hγ i) (hγ i) B.measure_complement_ico_zero).const_mul _)
        (cone_energy_integrable B N h_pair_7 h_exists_bound)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun μ =>
        cone_energy_indicator_decomposition N (hI i) (fun v => a v i) (fun v => b v i) _ _
          (fun v μ => disjoint_supports_orthogonal_cone_energy_and_norm_expansion γ hdisj (a v) hi μ) (fun v μ => disjoint_supports_orthogonal_cone_energy_and_norm_expansion γ hdisj (b v) hi μ) μ)
    rw [g_inverse_lipschitz]
    ring

end additive_combinatorics_sieve.Cone.cone_energy_and_norm_expansion
