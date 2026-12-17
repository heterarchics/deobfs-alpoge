module

public import Proofs.root_monotonicity_diophantine
public import Proofs.bounded_approximation_decay
public import Proofs.product_reindexing_sieve
public import Proofs.diophantine_approximation_thresholds
public import Proofs.admissible_function_sieve

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

set_option maxHeartbeats 800000 in
theorem main_existence_theorem_diophantine_sieve_existence_2 (hH : uniform_nonempty_property) : ∃ h_threshold C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → grid_function_type} {m : ℕ} {f : σ → ℕ} {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (Fintype.card σ) →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n →
    (∀ α, (f α : ℝ) * Real.log 2 ≤ witt_vector_root_data) → 0 ≤ ε → ε ≤ 1 → (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) →
    (∀ α, 5 * sc.n ≤ f α) → Θ ^ 2 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (100 * Real.log sc.T) ^ 2 ≤ sc.n →
    approximation_data_admissible_function_sieve w sc h η P (fun α => 2 ^ f α) D R o ε →
    Nonempty (approximation_data_admissible_function_sieve w sc h η (fun p : Fin N × σ => P p.2) (fun p : Fin N × σ => 2 ^ f p.2) (N * D + h)
      (sc.n * Real.sqrt (N * Fintype.card σ)) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε + η)) := by
  obtain ⟨cm, filter_construction_sieve_constructions_2⟩ := canonical_submodule_pair.existence_of_enlarged_system
  obtain ⟨param_zero, C₁, residue_norm_map, -, Hn⟩ := existence_of_bounded_zero_estimate hH
  obtain ⟨term_coxbla, C₂, lattice_reindexing_linear_maps⟩ := existence_of_bounded_approximation_zero_shift hH
  obtain ⟨h_composition, partial_sum_of_derivative_norms⟩ := existence_of_parameters_with_bounds_diophantine_sieve_existence (cm + 200)
  refine ⟨max param_zero (max term_coxbla h_composition), max C₁ (max C₂ (cm + 200)), 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, h_coeff_exists⟩ := Hn ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, reindexing_exists⟩ := lattice_reindexing_linear_maps ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, h_partial_sum⟩ := partial_sum_of_derivative_norms ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ (cm + 201)), ?_⟩
  intro B x witt_vector_root_data Θ w sc h η σ _ _ _ P m f D R o ε N hx hS r_nonneg h_poly_eval_zero_2 hD0 h_derivative_extension h_o_nonneg h_bound_127 hmn hf hε0 epsilon_minus_one_mem hP bilinear_form_neg_left h_inner_product_bound_7 h_meet_step
    struct_factor_bound_def s
  have hc1 : c₁ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_left c₁ c₂).trans (le_max_left _ _)
  have norm_inv_two_complex_le_one : c₂ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_right c₁ c₂).trans (le_max_left _ _)
  have hc3 : c₃ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_left c₃ _).trans (le_max_right _ _)
  have h_c_sq_bound : cm + 201 ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_right c₃ _).trans (le_max_right _ _)
  have spectrum_map_comp : C₁ ≤ max C₁ (max C₂ (cm + 200)) := le_max_left _ _
  have implication_chain : C₂ ≤ max C₁ (max C₂ (cm + 200)) := (le_max_left _ _).trans (le_max_right _ _)
  have valuation_bound_6 : cm + 200 ≤ max C₁ (max C₂ (cm + 200)) := (le_max_right _ _).trans (le_max_right _ _)
  have hSn := partial_rref_form.mono hx hc1 spectrum_map_comp le_rfl hS
  have h_s_exists := partial_rref_form.mono hx norm_inv_two_complex_le_one implication_chain le_rfl hS
  have h_finite_4 := partial_rref_form.mono hx hc3 valuation_bound_6 le_rfl hS
  obtain ⟨main_hypothesis_implies_conclusion_main_hypothesis_bundle, he, -, -, -, env, rat, h_sum_bound_3, h_scaled_bound_le_threshold, height_product_bound⟩ := h_partial_sum hx h_finite_4
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have l_pos : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have log_t_leq_bound : Real.log sc.T ≤ witt_vector_root_data := env.base_log_T_leq_log_hT
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_lower_bound_15 : (100 : ℝ) ≤ witt_vector_root_data := hS.h_lower_bound_31
  have b_field : witt_vector_root_data ≤ Θ := hS.w_le_theta
  have h_card_bound_59 : (Fintype.card σ : ℝ) ≤ Θ := hS.step.names
  have hn2 : 2 ≤ sc.n := hS.step.h_threshold_8
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have root_le_t : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
  have h_rpow_nonneg_2 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
  have hV : Θ ^ (cm + 200) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    h_scaled_bound_le_threshold.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  have mem_v : Θ ^ (cm + 200) ≤ sc.T := hV.trans root_le_t
  have h_theta_ineq : Θ ^ 6 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ h_defect_lower_bound (by omega)
  have mf_height_exponent_bound : Θ ^ 2 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ h_defect_lower_bound (by omega)
  have theta_sum_bound : 2 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have eval_sum_result : (10 : ℝ) ^ 10 * Θ ≤ Θ ^ 6 := by
    have h5 : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) h_theta_ge_100 5
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_right h5 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have h_det_norm_lower_bound : ((cm : ℝ) + 130) * Θ ≤ Θ ^ (cm + 200) := by
    have h1 : ((cm + 130 : ℕ) : ℝ) < (2 : ℝ) ^ (cm + 130) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (cm + 130) ≤ Θ ^ (cm + 130) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 : Θ ^ (cm + 130) * Θ ≤ Θ ^ (cm + 200) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ h_defect_lower_bound (by omega)
    push_cast at h1
    have h4 := mul_le_mul_of_nonneg_right (h1.le.trans h2) (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hV4 : 4 * Θ ^ (cm + 200) ≤ sc.T := by
    have h1 : Θ ^ (cm + 200 + 1) ≤ Θ ^ (max (max c₁ c₂) (max c₃ (cm + 201))) := pow_le_pow_right₀ h_defect_lower_bound h_c_sq_bound
    have h2 := hS.step.pow_le
    rw [pow_succ] at h1
    have h3 := mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ Θ) (by positivity : (0 : ℝ) ≤ Θ ^ (cm + 200))
    linarith
  have extension_defect : ((cm : ℝ) + 100) * witt_vector_root_data + 30 * Real.log sc.T ≤ Θ ^ (cm + 200) := by
    have := mul_le_mul_of_nonneg_left b_field (by positivity : (0 : ℝ) ≤ (cm : ℝ) + 130)
    linarith
  obtain ⟨sup, coeff_complex_height_bound⟩ := reindexing_exists (w := w) (U := ((cm : ℝ) + 100) * witt_vector_root_data + 30 * Real.log sc.T) hx h_s_exists hmn (by linarith)
  have hlq : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) = f α * Real.log 2 := fun α => by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h_witness_70 : ∀ α, 5 * (sc.n : ℝ) * Real.log 2 ≤ Real.log ((2 ^ f α : ℕ) : ℝ) := fun α => by
    rw [hlq]
    have : (5 * sc.n : ℝ) ≤ f α := by exact_mod_cast bilinear_form_neg_left α
    exact mul_le_mul_of_nonneg_right this (Real.log_nonneg (by norm_num))
  have hqz : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) ≤ witt_vector_root_data := fun α => by rw [hlq]; exact hf α
  have log_two_le_theta_2 : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) ≤ Θ := fun α => (hqz α).trans b_field
  have h_sigma_theta_unit : (Fintype.card σ : ℝ) * witt_vector_root_data ≤ Θ ^ 2 := by
    have := mul_le_mul h_card_bound_59 b_field (by linarith) (by linarith)
    linarith
  have h_sigma_cond : (Fintype.card σ : ℝ) * witt_vector_root_data ≤ sc.T ^ (1 / 1000 : ℝ) := h_sigma_theta_unit.trans (mf_height_exponent_bound.trans hV)
  have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left analytic_approx valuation_subring_integral.le
    linarith
  have transition_matrix_existence : (10 : ℝ) ^ 10 * Θ ≤ sc.T := eval_sum_result.trans (h_theta_ineq.trans mem_v)
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := lt_of_lt_of_le (pow_pos valuation_subring_integral _) height_product_bound
  have h_last_hyp_2 : D ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (transition_matrix_existence.trans h_indep_family_2) height_bound_with_discriminant_height_and_lattice_definitions.le
    have := mul_le_mul_of_nonneg_right h_derivative_extension (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
    linarith
  have term_cyqaoq : (N : ℝ) ≤ sc.T := h_meet_step.trans h_rpow_nonneg_2
  have h_nd_bound : N * D ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul term_cyqaoq h_derivative_extension hD0 valuation_subring_integral.le
    have h2 := mul_le_mul_of_nonneg_left transition_matrix_existence (mul_nonneg valuation_subring_integral.le height_bound_with_discriminant_height_and_lattice_definitions.le)
    have h3 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
    linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have preservation : 0 ≤ (cm : ℝ) * witt_vector_root_data := by positivity
  have mul_le_mul_left_2 := mul_le_mul_of_nonneg_left log_t_leq_bound (Nat.cast_nonneg cm : (0 : ℝ) ≤ cm)
  have h_sep : (sc.n : ℝ) * Real.log sc.Y ≤ witt_vector_root_data := hS.param_b_n_k_product
  have r_sq_le_n : R ^ 2 ≤ N := (pow_le_pow_left₀ r_nonneg h_poly_eval_zero_2 2).trans h_inner_product_bound_7
  have hσ1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hb1 : 1 ≤ Real.sqrt (Fintype.card σ) := Real.one_le_sqrt.mpr hσ1
  have h_one_le_nu : 1 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o := by
    have := one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (sc.n : ℝ)] :
      (1 : ℝ) ≤ Real.sqrt sc.n + ε + 1) hb1
    linarith
  have h_red := h_coeff_exists (q := fun α => 2 ^ f α) hx hSn hmn hP log_two_le_theta_2 h_o_nonneg h_bound_127 hε0 s
  have coroot_commutes_with_other_e : sc.e ≤ (sc.T ^ cm)⁻¹ := he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega)))
  obtain ⟨s', -, -⟩ := filter_construction_sieve_constructions_2 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0) (k₁ := subexponential_matrix.log_threshold_exponent η)
    (lo := 3 * sc.n * Real.log sc.Y) (U := ((cm : ℝ) + 100) * witt_vector_root_data) (zc := 5 * sc.n * Real.log 2) (z := witt_vector_root_data)
    (σ := σ) (P := P) (q := fun α => 2 ^ f α) (D := D) (R := R) (o := o) (ε := ε) (S := h * sc.T ^ 2)
    (S₁ := sc.T) (radius_val := sc.T⁻¹) N (ν := (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ)) main_hypothesis_implies_conclusion_main_hypothesis_bundle coroot_commutes_with_other_e sup hP h_witness_70
    hqz (by linarith) h_sigma_cond rat (by linarith) (h_sigma_cond.trans root_le_t) h_last_hyp_2
    (fun α => by have := hqz α; linarith) (by linarith) coeff_complex_height_bound (by linarith) (by exact_mod_cast hN1) term_cyqaoq
    h_nd_bound r_sq_le_n h_one_le_nu (by exact_mod_cast hσ1) s h_red
  have h_log_le_7 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (by positivity) valuation_subring_integral.ne']
    linarith [hS.hT]
  have hD' : N * D + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ N * D + h := by
    have reduction_coordinate_height_dichotomy : sc.T ^ 6 ≤ sc.T ^ (cm + 200) := pow_le_pow_right₀ analytic_approx (by omega)
    have h7 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * sc.T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have z_sub_x_ne_zero : sc.T ^ 5 * sc.T = sc.T ^ 6 := by ring
    linarith
  have h_exponent_le_one : o ≤ 1 := h_bound_127.trans (Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num))
  have hR' : 10 * Real.sqrt N * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o + 1) *
      Real.log sc.T ≤ sc.n * Real.sqrt (N * Fintype.card σ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg N)]
    have h_two_le_dim : (2 : ℝ) ≤ sc.n := by exact_mod_cast hn2
    have main_implication_one_holds_number_theoretic_transfer : Real.sqrt sc.n ^ 2 = sc.n := Real.sq_sqrt (by positivity)
    have ha0 : 0 ≤ Real.sqrt sc.n := Real.sqrt_nonneg _
    have imaginary_part_inequality : 1 ≤ Real.sqrt sc.n := Real.one_le_sqrt.mpr (by linarith)
    have h_a_le_l : 100 * Real.log sc.T ≤ Real.sqrt sc.n := (le_abs_self _).trans (Real.abs_le_sqrt struct_factor_bound_def)
    have corollary_Q : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
    have valuation_bound_submodule_2 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    have h_free_module_equiv := mul_le_mul_of_nonneg_right epsilon_minus_one_mem corollary_Q
    have term_evmoge : (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o + 1 ≤
        (Real.sqrt sc.n + 4) * Real.sqrt (Fintype.card σ) := by linarith
    have from_membership := mul_le_mul_of_nonneg_left h_a_le_l ha0
    have transfer_prop_a := mul_le_mul_of_nonneg_left imaginary_part_inequality ha0
    have v_le_bound_expr : 10 * (Real.sqrt sc.n + 4) * Real.log sc.T ≤ sc.n := by linarith
    have h1 := mul_le_mul_of_nonneg_right term_evmoge l_pos
    have h2 := mul_le_mul_of_nonneg_left v_le_bound_expr corollary_Q
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10)) valuation_bound_submodule_2
    have h4 := mul_le_mul_of_nonneg_left h2 valuation_bound_submodule_2
    linarith
  have ho' : Real.sqrt N * o + 1 / sc.T ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have : 1 / sc.T ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    linarith
  have hε' : ε + canonical_submodule_pair.o₁ sc ≤ ε + η := by
    have mul_le_mul_bound_2 : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
      unfold zmod_equidistribution_main.sieve_decay_power
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have h0 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
    have h1 : (1 : ℝ) ≤ Θ ^ (cm + 200) := one_le_pow₀ h_defect_lower_bound
    have h2 := mul_le_mul_of_nonneg_right h1 h0
    unfold canonical_submodule_pair.o₁
    linarith
  obtain ⟨s'', -⟩ := approximation_data_admissible_function_sieve.mono hD' hR' ho' hε' s'
  exact ⟨s''⟩

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence
