import Proofs.diophantine_approximation_estimates

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

private theorem injective_nat_cast_in_char_p_ring_main_result_estimates {p : ℕ} (K : Type*) [Ring K] [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ) + 1 : ℤ) : K) := fun v w h => by
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_left_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

private theorem convex_combination_distance_bound_main_result_estimates_2 {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x y : X) : dist (metric_convex_combination α x y) x ≤ α * dist y x := by
  have one : (1 - α).toNNReal + α.toNNReal = 1 := by
    rw [← Real.toNNReal_add (by linarith [hα.2]) hα.1, sub_add_cancel, Real.toNNReal_one]
  calc dist (metric_convex_combination α x y) x
        = dist ((1 - α).toNNReal • x ⊞₂ α.toNNReal • y) ((1 - α).toNNReal • x ⊞₂ α.toNNReal • x) := by
        rw [op_smul_add, one, one_smul, metric_convex_combination]
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) + dist (α.toNNReal • y) (α.toNNReal • x) :=
        shift_preserves_distance_orthogonal_shift_algebra _ _ _ _
    _ = α * dist y x := by rw [dist_self, zero_add, normed_smul_metric_space.dist_smul_nnreal, Real.coe_toNNReal _ hα.1]

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j : ℕ} {t l η : ℝ} (T : flat_sequence W n l η) (hj : j < n)
  {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
include hj hE

private theorem opaque_property_main_result_estimates (hl : 0 ≤ lo η l) (σ : ℤ) :
    p_adic_norm_formula (row_update_single T j E₁ E₂ σ) = scaled_root_parameter η l j ∧ (row_update_single T j E₁ E₂ σ).step_mean = 0 := by
  have hL := symmetry_extension.uniformity_scaled_pair hE σ
  have h₂ := (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1
  have sq := canonical_submodule_pair.lifted_element_norm_squared (T.G_satisfies_property (j + 1) hj) (T.G_satisfies_property j hj.le).eqv hE σ
  rw [(T.norm_moment_bound (j + 1) hj E₁ (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).1).1, (T.norm_moment_bound j hj.le E₂ h₂).1] at sq
  have hsq : p_adic_norm_formula (T.G (j + 1) (height_inv_real_le_two E₁ E₂ σ) ⊞₂ T.G j E₂) = √((2 * j + 1) * log_ratio_expr η) := by
    rw [show (2 * j + 1) * log_ratio_expr η = ((j + 1 : ℕ) : ℝ) * log_ratio_expr η + j * log_ratio_expr η by push_cast; ring, ← sq,
      Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
  have almost_every : row_update_single T j E₁ E₂ σ = epsilon_bound_lo η l • (T.G (j + 1) (height_inv_real_le_two E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [row_update_single, symmetry_extension.scaled_ker_projection, symmetry_extension.t_operator_at_one]
  refine ⟨by rw [almost_every, norm_smul_nnreal, epsilon_bound_lo, Real.coe_toNNReal _ hl, hsq, scaled_root_parameter], ?_⟩
  rw [almost_every, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, bounded_element_vanishes ((T.G_satisfies_property (j + 1) hj).valid_implies_well_formed _ hL),
    bounded_element_vanishes ((T.G_satisfies_property j hj.le).valid_implies_well_formed _ h₂), add_zero, mul_zero]

private theorem combine_witt_vectors (jacobian_u_bound_exp : parameter_constraints_main_result_estimates p n t η l) : good_family_condition_main_result_estimates W t η l (scaled_root_parameter η l j) (row_update_single T j E₁ E₂) := by
  have hw := symmetry_extension.holds_for_small_eta jacobian_u_bound_exp.par.eta_pos jacobian_u_bound_exp.par.eta_lt_quarter (by linarith [jacobian_u_bound_exp.par.choice_q_H_pi_bound])
  have extend_char_hom_integral : 0 < lo η l := by linarith [hw.lower_endpoint_bound, jacobian_u_bound_exp.par.choice_q_H_pi_bound]
  have t1 : 1 ≤ t := by linarith [jacobian_u_bound_exp.tower_one_lower_bound]
  have m_divisible_by_three : (3 : ℝ) ≤ l := by
    have : t ≤ t ^ 20 := le_self_pow₀ t1 (by norm_num)
    linarith [jacobian_u_bound_exp.pow, jacobian_u_bound_exp.tower_one_lower_bound]
  have unit_shift_lemma : 3 ≤ ⌈l⌉₊ := by
    have : (3 : ℝ) ≤ ⌈l⌉₊ := m_divisible_by_three.trans (Nat.le_ceil l)
    exact_mod_cast this
  have iterate_f_bound : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [jacobian_u_bound_exp.par.lp, jacobian_u_bound_exp.par.choice_q_H_pi_bound])
  have kappa_injective : (0 : ℝ) < ⌈l⌉₊ := by positivity
  intro σ
  obtain ⟨h_estimate_2, h_estimates⟩ := opaque_property_main_result_estimates T hj hE extend_char_hom_integral.le σ
  refine ⟨h_estimate_2, h_estimates, fun g hg => ?_⟩
  have hα : 2 * Real.exp (log_ratio_expr η) / ⌈l⌉₊ ≤ 1 := by
    rw [div_le_one kappa_injective]
    have : (3 : ℝ) ≤ ⌈l⌉₊ := by exact_mod_cast unit_shift_lemma
    linarith [hw.exp_bound_from_log_inequality, hw.small]
  obtain ⟨norm, Z_satisfies_relation⟩ := T.exponential_bound_lemma_convolution_shift_and_tower_norm_bounds j hj ⌈l⌉₊ (fun v => ((v : ℕ) : ℤ) + 1) σ 1 E₁ E₂ unit_shift_lemma
    (injective_nat_cast_in_char_p_ring_main_result_estimates (ZMod p) iterate_f_bound) hα le_rfl hE
  have h₁ : ∀ v : Fin ⌈l⌉₊, (⌈l⌉₊ * p_adic_norm_formula (row_update_single T j E₁ E₂ (((v : ℕ) : ℤ) + 1))) ^ 2 - p_adic_norm_formula g ^ 2 ≤
      2 * ⌈l⌉₊ * lo η l * (hi_expand η l - lo η l) := by
    subst hg
    exact norm
  have h₂ : dist (((⌈l⌉₊ : ℝ≥0) * epsilon_bound_lo η l)⁻¹ • g)
      (T.apply_martingale_transform j (1 - 1 / ⌈l⌉₊) (height_inv_real_le_two E₁ E₂ σ) ⊞₂ T.apply_martingale_transform j (1 / ⌈l⌉₊) E₂) ≤ η * √(2 * log_ratio_expr η) / ⌈l⌉₊ := by
    subst hg
    exact Z_satisfies_relation
  refine ⟨?_, ?_⟩
  · have := h₁ ⟨0, by omega⟩
    rw [(opaque_property_main_result_estimates T hj hE extend_char_hom_integral.le _).1] at this
    rw [gap_product]
    linarith
  have hL := symmetry_extension.uniformity_scaled_pair hE σ
  have h_prob_indep_bound := (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1
  have inverse_det_in_subring : (1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one kappa_injective).2 (by exact_mod_cast (show 1 ≤ ⌈l⌉₊ by omega))⟩
  have one_minus_inv_ceil_in_unit_interval : (1 - 1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [inverse_det_in_subring.2], by linarith [inverse_det_in_subring.1]⟩
  have d₁ : dist (T.apply_martingale_transform j (1 - 1 / ⌈l⌉₊) (height_inv_real_le_two E₁ E₂ σ)) (T.apply_martingale_transform j 1 (height_inv_real_le_two E₁ E₂ σ)) = 1 / ⌈l⌉₊ * √(log_ratio_expr η) := by
    rw [symmetry_extension.t_operator_at_one, symmetry_extension.dist_T_G_formula T hj one_minus_inv_ceil_in_unit_interval hL, sub_sub_cancel]
  have step : dist (T.G (j + 1) E₂) (T.G j E₂) = √(log_ratio_expr η) := by
    have := symmetry_extension.dist_T_G_formula T hj (α := 0) ⟨le_rfl, zero_le_one⟩ h_prob_indep_bound
    rwa [show T.apply_martingale_transform j 0 E₂ = T.G j E₂ by simp [flat_sequence.apply_martingale_transform, metric_convex_combination], sub_zero, one_mul, dist_comm] at this
  have d₂ : dist (T.apply_martingale_transform j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(log_ratio_expr η) :=
    (convex_combination_distance_bound_main_result_estimates_2 inverse_det_in_subring _ _).trans_eq (by rw [step])
  set c : ℝ≥0 := (⌈l⌉₊ : ℝ≥0) * epsilon_bound_lo η l with hc
  have ad_mulvec_z_pair : (c : ℝ) = ⌈l⌉₊ * lo η l := by rw [hc, NNReal.coe_mul, epsilon_bound_lo, Real.coe_toNNReal _ extend_char_hom_integral.le]; rfl
  have c0 : c ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [ad_mulvec_z_pair, NNReal.coe_zero] at this
    exact (mul_pos kappa_injective extend_char_hom_integral).ne' this
  have hq : (⌈l⌉₊ : ℝ≥0) • row_update_single T j E₁ E₂ σ = c • (T.apply_martingale_transform j 1 (height_inv_real_le_two E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [row_update_single, symmetry_extension.scaled_ker_projection, smul_smul]
  have tail_span : dist (c⁻¹ • g) (T.apply_martingale_transform j 1 (height_inv_real_le_two E₁ E₂ σ) ⊞₂ T.G j E₂) ≤
      η * √(2 * log_ratio_expr η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(log_ratio_expr η) + 1 / ⌈l⌉₊ * √(log_ratio_expr η)) :=
    (dist_triangle _ _ _).trans (add_le_add h₂ ((shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (add_le_add d₁.le d₂)))
  have swap_flag : √(log_ratio_expr η) ≤ t⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ t)), ← jacobian_u_bound_exp.width]
    exact Real.sqrt_le_sqrt hw.le_good_regime_parameter_bounds
  have h_sqrt_nonneg_2 : 0 ≤ √(log_ratio_expr η) := Real.sqrt_nonneg _
  have r2 : √(2 * log_ratio_expr η) = √2 * √(log_ratio_expr η) := Real.sqrt_mul (by norm_num) _
  have s2 : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ηs : η * √2 ≤ 1 := by nlinarith [hw.small, hw.pos, Real.sqrt_nonneg 2]
  calc dist g ((⌈l⌉₊ : ℝ≥0) • row_update_single T j E₁ E₂ σ)
        = dist (c • (c⁻¹ • g)) (c • (T.apply_martingale_transform j 1 (height_inv_real_le_two E₁ E₂ σ) ⊞₂ T.G j E₂)) := by
        rw [hq, smul_smul, mul_inv_cancel₀ c0, one_smul]
    _ = c * dist (c⁻¹ • g) (T.apply_martingale_transform j 1 (height_inv_real_le_two E₁ E₂ σ) ⊞₂ T.G j E₂) := normed_smul_metric_space.dist_smul_nnreal _ _ _
    _ ≤ ⌈l⌉₊ * lo η l * (η * √(2 * log_ratio_expr η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(log_ratio_expr η) + 1 / ⌈l⌉₊ * √(log_ratio_expr η))) := by
        rw [← ad_mulvec_z_pair]
        exact mul_le_mul_of_nonneg_left tail_span c.coe_nonneg
    _ = lo η l * ((η * √2 + 2) * √(log_ratio_expr η)) := by
        rw [r2]
        field_simp
        ring
    _ ≤ l * (3 * t⁻¹) := by
        refine mul_le_mul hw.lo_le ?_ (mul_nonneg (by nlinarith [Real.sqrt_nonneg 2, hw.pos]) h_sqrt_nonneg_2)
          (by linarith [jacobian_u_bound_exp.par.choice_q_H_pi_bound])
        nlinarith
    _ = 3 * l / t := by ring
end Tower

theorem tensor_balance_indicator_extended : good_family_preservation := by
  intro p _ _ analytic_continuation_data n j t η l S E₁ E₂ jacobian_u_bound_exp hj hE
  have height_bind_le := combine_witt_vectors S.T hj hE jacobian_u_bound_exp
  refine ⟨height_bind_le, fun σ => ?_⟩
  obtain ⟨h_estimate_2, h_estimates, base_structure_exists⟩ := height_bind_le σ
  refine ⟨by rw [(S.preserves_and_probabilistic_independence_bounds _).2, h_estimate_2], by rw [(S.preserves_and_probabilistic_independence_bounds _).1, h_estimates], fun g hg => ?_⟩
  have iterate_f_bound : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [jacobian_u_bound_exp.par.lp, jacobian_u_bound_exp.par.choice_q_H_pi_bound])
  obtain ⟨tower_one_lower_bound, Z_satisfies_relation⟩ := base_structure_exists _ rfl
  rw [hg, ← S.map_commutes_with_construction_probabilistic_independence_bounds (injective_nat_cast_in_char_p_ring_main_result_estimates _ iterate_f_bound), (S.preserves_and_probabilistic_independence_bounds _).2, ← S.nnonneg_smul, S.embedding_is_isometry]
  exact ⟨tower_one_lower_bound, Z_satisfies_relation⟩

end bounded_height_framework.E.main_result_estimates
