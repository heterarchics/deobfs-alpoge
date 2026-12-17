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
        rw [midpoint_smul_add, one, one_smul, metric_convex_combination]
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) + dist (α.toNNReal • y) (α.toNNReal • x) :=
        shift_isometry _ _ _ _
    _ = α * dist y x := by rw [dist_self, zero_add, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, Real.coe_toNNReal _ hα.1]

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j : ℕ} {t l η : ℝ} (T : bounded_computable_fn W n l η) (hj : j < n)
  {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂))
include hj hE

private theorem opaque_property_main_result_estimates (hl : 0 ≤ lo η l) (σ : ℤ) :
    norm_from_origin (span_single T j E₁ E₂ σ) = scaled_root_parameter η l j ∧ (span_single T j E₁ E₂ σ).step_mean = 0 := by
  have hL := symmetry_extension.combined_seq_pair_property hE σ
  have h₂ := (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1
  have sq := canonical_submodule_pair.pythagorean_norm_identity (T.S_G_is (j + 1) hj) (T.S_G_is j hj.le).eqv hE σ
  rw [(T.norm_moment_bound (j + 1) hj E₁ (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).1).1, (T.norm_moment_bound j hj.le E₂ h₂).1] at sq
  have hsq : norm_from_origin (T.G (j + 1) (span_scaled_element E₁ E₂ σ) ⊞₂ T.G j E₂) = √((2 * j + 1) * eval_option_pl_u η) := by
    rw [show (2 * j + 1) * eval_option_pl_u η = ((j + 1 : ℕ) : ℝ) * eval_option_pl_u η + j * eval_option_pl_u η by push_cast; ring, ← sq,
      Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _)]
  have almost_every : span_single T j E₁ E₂ σ = epsilon_bound_lo η l • (T.G (j + 1) (span_scaled_element E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [span_single, symmetry_extension.approximation_step_frobenius_approximation_convergence, symmetry_extension.T_at_one_equals_G]
  refine ⟨by rw [almost_every, norm_smul_normed_cone_structure, epsilon_bound_lo, Real.coe_toNNReal _ hl, hsq, scaled_root_parameter], ?_⟩
  rw [almost_every, step_function_structure_entropy_decomposition_determinant.mass_smul, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, vanishing_component ((T.S_G_is (j + 1) hj).phi_satisfies_property _ hL),
    vanishing_component ((T.S_G_is j hj.le).phi_satisfies_property _ h₂), add_zero, mul_zero]

private theorem auxiliary_finset (lemma_nat_inequality : parameter_constraints_main_result_estimates p n t η l) : good_family_condition_main_result_estimates W t η l (scaled_root_parameter η l j) (span_single T j E₁ E₂) := by
  have hw := symmetry_extension.shift_join lemma_nat_inequality.par.eta_pos lemma_nat_inequality.par.eta_lt_quarter (by linarith [lemma_nat_inequality.par.q_times_H1_times_exp_le_H1_pi])
  have extend_char_hom_integral : 0 < lo η l := by linarith [hw.lower_endpoint_bound, lemma_nat_inequality.par.q_times_H1_times_exp_le_H1_pi]
  have t1 : 1 ≤ t := by linarith [lemma_nat_inequality.sigma_tendsto_at_top]
  have H1_pi_plus_terms_le_exp_T : (3 : ℝ) ≤ l := by
    have : t ≤ t ^ 20 := le_self_pow₀ t1 (by norm_num)
    linarith [lemma_nat_inequality.pow, lemma_nat_inequality.sigma_tendsto_at_top]
  have unit_shift_lemma : 3 ≤ ⌈l⌉₊ := by
    have : (3 : ℝ) ≤ ⌈l⌉₊ := H1_pi_plus_terms_le_exp_T.trans (Nat.le_ceil l)
    exact_mod_cast this
  have derivation_value_valuation_bound : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [lemma_nat_inequality.par.lp, lemma_nat_inequality.par.q_times_H1_times_exp_le_H1_pi])
  have drop_first_var_aeval : (0 : ℝ) < ⌈l⌉₊ := by positivity
  intro σ
  obtain ⟨h_estimate_2, h_estimates⟩ := opaque_property_main_result_estimates T hj hE extend_char_hom_integral.le σ
  refine ⟨h_estimate_2, h_estimates, fun g hg => ?_⟩
  have hα : 2 * Real.exp (eval_option_pl_u η) / ⌈l⌉₊ ≤ 1 := by
    rw [div_le_one drop_first_var_aeval]
    have : (3 : ℝ) ≤ ⌈l⌉₊ := by exact_mod_cast unit_shift_lemma
    linarith [hw.exp_bound_from_log_inequality, hw.small]
  obtain ⟨norm, of_target⟩ := T.truncated_statement_alpha_bound j hj ⌈l⌉₊ (fun v => ((v : ℕ) : ℤ) + 1) σ 1 E₁ E₂ unit_shift_lemma
    (injective_nat_cast_in_char_p_ring_main_result_estimates (ZMod p) derivation_value_valuation_bound) hα le_rfl hE
  have h₁ : ∀ v : Fin ⌈l⌉₊, (⌈l⌉₊ * norm_from_origin (span_single T j E₁ E₂ (((v : ℕ) : ℤ) + 1))) ^ 2 - norm_from_origin g ^ 2 ≤
      2 * ⌈l⌉₊ * lo η l * (hi_embedding η l - lo η l) := by
    subst hg
    exact norm
  have h₂ : dist (((⌈l⌉₊ : ℝ≥0) * epsilon_bound_lo η l)⁻¹ • g)
      (T.galois_module_structure_galois_lattice_decomposition j (1 - 1 / ⌈l⌉₊) (span_scaled_element E₁ E₂ σ) ⊞₂ T.galois_module_structure_galois_lattice_decomposition j (1 / ⌈l⌉₊) E₂) ≤ η * √(2 * eval_option_pl_u η) / ⌈l⌉₊ := by
    subst hg
    exact of_target
  refine ⟨?_, ?_⟩
  · have := h₁ ⟨0, by omega⟩
    rw [(opaque_property_main_result_estimates T hj hE extend_char_hom_integral.le _).1] at this
    rw [gap_product]
    linarith
  have hL := symmetry_extension.combined_seq_pair_property hE σ
  have h_prob_indep_bound := (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1
  have inverse_det_in_subring : (1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one drop_first_var_aeval).2 (by exact_mod_cast (show 1 ≤ ⌈l⌉₊ by omega))⟩
  have one_minus_inv_ceil_in_unit_interval : (1 - 1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [inverse_det_in_subring.2], by linarith [inverse_det_in_subring.1]⟩
  have d₁ : dist (T.galois_module_structure_galois_lattice_decomposition j (1 - 1 / ⌈l⌉₊) (span_scaled_element E₁ E₂ σ)) (T.galois_module_structure_galois_lattice_decomposition j 1 (span_scaled_element E₁ E₂ σ)) = 1 / ⌈l⌉₊ * √(eval_option_pl_u η) := by
    rw [symmetry_extension.T_at_one_equals_G, symmetry_extension.dist_T_G_equals_one_minus_alpha T hj one_minus_inv_ceil_in_unit_interval hL, sub_sub_cancel]
  have step : dist (T.G (j + 1) E₂) (T.G j E₂) = √(eval_option_pl_u η) := by
    have := symmetry_extension.dist_T_G_equals_one_minus_alpha T hj (α := 0) ⟨le_rfl, zero_le_one⟩ h_prob_indep_bound
    rwa [show T.galois_module_structure_galois_lattice_decomposition j 0 E₂ = T.G j E₂ by simp [bounded_computable_fn.galois_module_structure_galois_lattice_decomposition, metric_convex_combination], sub_zero, one_mul, dist_comm] at this
  have d₂ : dist (T.galois_module_structure_galois_lattice_decomposition j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(eval_option_pl_u η) :=
    (convex_combination_distance_bound_main_result_estimates_2 inverse_det_in_subring _ _).trans_eq (by rw [step])
  set c : ℝ≥0 := (⌈l⌉₊ : ℝ≥0) * epsilon_bound_lo η l with hc
  have derivation_recursive_formula : (c : ℝ) = ⌈l⌉₊ * lo η l := by rw [hc, NNReal.coe_mul, epsilon_bound_lo, Real.coe_toNNReal _ extend_char_hom_integral.le]; rfl
  have c0 : c ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [derivation_recursive_formula, NNReal.coe_zero] at this
    exact (mul_pos drop_first_var_aeval extend_char_hom_integral).ne' this
  have hq : (⌈l⌉₊ : ℝ≥0) • span_single T j E₁ E₂ σ = c • (T.galois_module_structure_galois_lattice_decomposition j 1 (span_scaled_element E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [span_single, symmetry_extension.approximation_step_frobenius_approximation_convergence, smul_smul]
  have tail_span : dist (c⁻¹ • g) (T.galois_module_structure_galois_lattice_decomposition j 1 (span_scaled_element E₁ E₂ σ) ⊞₂ T.G j E₂) ≤
      η * √(2 * eval_option_pl_u η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(eval_option_pl_u η) + 1 / ⌈l⌉₊ * √(eval_option_pl_u η)) :=
    (dist_triangle _ _ _).trans (add_le_add h₂ ((shift_isometry _ _ _ _).trans (add_le_add d₁.le d₂)))
  have swap_flag : √(eval_option_pl_u η) ≤ t⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ t)), ← lemma_nat_inequality.width]
    exact Real.sqrt_le_sqrt hw.le_eta
  have h_sqrt_nonneg : 0 ≤ √(eval_option_pl_u η) := Real.sqrt_nonneg _
  have r2 : √(2 * eval_option_pl_u η) = √2 * √(eval_option_pl_u η) := Real.sqrt_mul (by norm_num) _
  have s2 : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ηs : η * √2 ≤ 1 := by nlinarith [hw.small, hw.pos, Real.sqrt_nonneg 2]
  calc dist g ((⌈l⌉₊ : ℝ≥0) • span_single T j E₁ E₂ σ)
        = dist (c • (c⁻¹ • g)) (c • (T.galois_module_structure_galois_lattice_decomposition j 1 (span_scaled_element E₁ E₂ σ) ⊞₂ T.G j E₂)) := by
        rw [hq, smul_smul, mul_inv_cancel₀ c0, one_smul]
    _ = c * dist (c⁻¹ • g) (T.galois_module_structure_galois_lattice_decomposition j 1 (span_scaled_element E₁ E₂ σ) ⊞₂ T.G j E₂) := normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure _ _ _
    _ ≤ ⌈l⌉₊ * lo η l * (η * √(2 * eval_option_pl_u η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(eval_option_pl_u η) + 1 / ⌈l⌉₊ * √(eval_option_pl_u η))) := by
        rw [← derivation_recursive_formula]
        exact mul_le_mul_of_nonneg_left tail_span c.coe_nonneg
    _ = lo η l * ((η * √2 + 2) * √(eval_option_pl_u η)) := by
        rw [r2]
        field_simp
        ring
    _ ≤ l * (3 * t⁻¹) := by
        refine mul_le_mul hw.lo_le ?_ (mul_nonneg (by nlinarith [Real.sqrt_nonneg 2, hw.pos]) h_sqrt_nonneg)
          (by linarith [lemma_nat_inequality.par.q_times_H1_times_exp_le_H1_pi])
        nlinarith
    _ = 3 * l / t := by ring
end Tower

theorem tensor_balance_indicator_extended : good_family_preservation := by
  intro p _ _ weight_bracket_coefficients n j t η l S E₁ E₂ lemma_nat_inequality hj hE
  have flat_case_split := auxiliary_finset S.T hj hE lemma_nat_inequality
  refine ⟨flat_case_split, fun σ => ?_⟩
  obtain ⟨h_estimate_2, h_estimates, to_multilinear_map⟩ := flat_case_split σ
  refine ⟨by rw [(S.map_preserves_invariants _).2, h_estimate_2], by rw [(S.map_preserves_invariants _).1, h_estimates], fun g hg => ?_⟩
  have derivation_value_valuation_bound : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [lemma_nat_inequality.par.lp, lemma_nat_inequality.par.q_times_H1_times_exp_le_H1_pi])
  obtain ⟨sigma_tendsto_at_top, of_target⟩ := to_multilinear_map _ rfl
  rw [hg, ← S.map_commutes_with_linear_combination (injective_nat_cast_in_char_p_ring_main_result_estimates _ derivation_value_valuation_bound), (S.map_preserves_invariants _).2, ← S.map_preserves_nnneg_smul, S.map_preserves_distance_core_morphism_isometry_2]
  exact ⟨sigma_tendsto_at_top, of_target⟩

end bounded_height_framework.E.main_result_estimates
