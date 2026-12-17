module
public import Proofs.galois_field_approximation_2
public import Proofs.galois_field_sieve
public import Proofs.approximation_transfer_3
public import Proofs.ceiling_ratio_bounds
public import Proofs.weighted_analytic_order_sum_2
public import Proofs.truncation_defect_lipschitz
public import Proofs.field_galois_approximation_transfer
public import Proofs.parameter_inequality_bounds
public import Proofs.ceiling_product_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.parameter_and_ceiling_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem bound_monotonicity_in_B_e {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : Unit → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) (hB : B ≤ B')
    (he : e ≤ e') : w.compatibility_condition_extension_data_boundedness ω S n a β q B' e' := fun X hX => (h X hX).mono hB he

private theorem monotone_scale {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S₁ S : ℝ} {n : ℕ} {a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : Unit → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.compatibility_condition_extension_data_boundedness ω S₁ n a β q B e) (h₁ : 1 ≤ S₁)
    (h₂ : S₁ ≤ S) : w.compatibility_condition_extension_data_boundedness ω S n a β q B e := fun X hX => main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.scaling h₁ h₂ (h X hX)

theorem implies_field_galois_approximation (h : main_prop_existence L) : prime_detection_prop L := by
  obtain ⟨c, hc⟩ := h
  refine ⟨3000 * (c + 1) ^ 2 + 60000, ?_⟩
  intro w ω β S G T lo hi Y n j q _ hreg c_lt_length hT hTS volume_real_thin_eq h_sep hj hjn hlo hX hlh hY hΛ hq h_q_exists_4
  set C : ℕ := 3000 * (c + 1) ^ 2 + 60000 with h_c_def_3
  have hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C := le_rfl
  clear_value C
  have spectrum_map_comp_3 : 1 ≤ C := by omega
  have h_witness_76 : c ≤ C := by
    have : c + 1 ≤ (c + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have h_lo_nonneg_2 : (0 : ℝ) < lo := by linarith
  have hhi : (1 : ℝ) ≤ hi := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have h_moller_2 : (Fintype.card w.D : ℝ) ≤ T := w.entropy_admissible.norm_le_total_norm.trans c_lt_length
  have h_unit_decomposition : ∀ x : ℝ, 0 ≤ x → x ≤ T ^ 12 → (Fintype.card w.D : ℝ) * x ≤ T ^ 24 := fun x hx0 hx =>
    calc (Fintype.card w.D : ℝ) * x ≤ T * T ^ 12 := mul_le_mul h_moller_2 hx hx0 valuation_subring_integral.le
      _ = T ^ 13 := by ring
      _ ≤ T ^ 24 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
  have h_support_bound_6 : w.supported_by_K_only ^ 10 ≤ T ^ 24 :=
    (pow_le_pow_left₀ (by linarith [w.entropy_admissible.hundred]) c_lt_length 10).trans (pow_le_pow_right₀ analytic_approx_3 (by norm_num))
  have weight_sq_le_t : w.supported_by_K_only ≤ T ^ 2 := c_lt_length.trans (le_self_pow₀ analytic_approx_3 (by norm_num))
  obtain ⟨twisted_period_cond, norm_eq_self_2, h_covering_3, y_ge_hundred, h_hi_le_g_beta_t_sq⟩ := parameter_bounds_from_constraints spectrum_map_comp_3 hS hhi (hj.trans hjn) h_sep hY hq h_q_exists_4
  have h_j_not_mem_t : (j : ℝ) ≤ T := le_trans (by exact_mod_cast hjn) norm_eq_self_2
  obtain ⟨h_s1_lower_bound, w_obtain, h_param_10, h_param_26, h_s1_le_s, open_set_exists, replace_constant_result, h12⟩ := instantiate_parameters_for_main hC hT twisted_period_cond hTS hhi h_hi_le_g_beta_t_sq hS
  have h_weakly_regular_cons : w.ultrafilter_growth_data ω (T ^ 24) ((hi * (T ^ 24) ^ (c + 20)) ^ 3) :=
    ⟨⟨h_s1_lower_bound, w_obtain, h_param_10, h_param_26.trans hΛ⟩, hreg.2.1, h_support_bound_6⟩
  obtain ⟨prime_ideal_div_tools, etale_lifting_3, h_third_5, h_j1_le_n, h_frac_simplify, coroot_commutes_with_other_e⟩ := polynomial_bounds_in_T hT h_j_not_mem_t
  set N : ℕ := (4 * j + 2) ^ 3 with card_def_2
  set B : ℕ := ⌈300 * (N : ℝ) * T ^ 3⌉₊ with b_def
  set n' : ℕ := 2 * B + 5 with h_n_prime_def_2
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hsq : Real.sqrt (T ^ 24) = T ^ 12 := by
    rw [show T ^ 24 = (T ^ 12) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have h_n_le_sqrt : (n' : ℝ) ≤ Real.sqrt (T ^ 24) := hsq ▸ h_third_5.trans (pow_le_pow_right₀ analytic_approx_3 (by norm_num))
  have hn_apply : (N : ℝ) ≤ Real.sqrt (T ^ 24) := hsq ▸ prime_ideal_div_tools.trans (pow_le_pow_right₀ analytic_approx_3 (by norm_num))
  have h_prime_ideal_approx : w.field_approximation_condition_field_sieve_construction ω Y ((T ^ 24) ^ c)⁻¹ := main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w (by
    apply inv_anti₀ (by positivity)
    calc (T ^ 24) ^ c ≤ S ^ c := pow_le_pow_left₀ (by positivity) h_s1_le_s c
      _ ≤ S ^ C := pow_le_pow_right₀ (by linarith) h_witness_76) volume_real_thin_eq
  have n_inv_s_le_one : (n : ℝ) * (S ^ C)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc (n : ℝ) ≤ T := norm_eq_self_2
      _ ≤ T ^ C := le_self_pow₀ analytic_approx_3 (by omega)
      _ ≤ S := hTS
      _ ≤ S ^ C := le_self_pow₀ (by linarith) (by omega)
  have hP : ∀ P ∈ ω.S, (P : ℝ) ≤ 2 * Y ∧ (P : ℝ) ^ n ≤ 3 * (Y : ℝ) ^ n := fun P hP =>
    bound_P_by_2Y_and_power (hj.trans hjn) (by positivity) (by positivity) n_inv_s_le_one (by positivity) (volume_real_thin_eq.1 P hP).2
  have h_r_bound_le_qy : 1 ≤ Y := by exact_mod_cast (by linarith : (1 : ℝ) ≤ Y)
  set s : ℕ := ⌈T ^ 24⌉₊ with h_sigma_over_sqrt_m
  have hs0 : 0 < s := Nat.ceil_pos.mpr (by positivity)
  have h_pow_le_ceil : T ^ 24 ≤ (s : ℝ) := Nat.le_ceil _
  set q₀ : ℕ := max q (8 * (2 * Y) ^ n') * s ^ 20 with q0_def
  set q₁ : ℕ := q₀ * s ^ 40 with eq_q_one_def
  have q_pos_3 : 0 < q₀ :=
    Nat.mul_pos (lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by omega) _)) (le_max_right _ _)) (pow_pos hs0 _)
  have h_q1_pos : 0 < q₁ := Nat.mul_pos q_pos_3 (pow_pos hs0 _)
  have : NeZero q₀ := ⟨q_pos_3.ne'⟩
  have : NeZero q₁ := ⟨h_q1_pos.ne'⟩
  have h_q_zero_pos : (q₀ : ℝ) = max (q : ℝ) (8 * (2 * Y) ^ n') * (s : ℝ) ^ 20 := by
    simp only [q0_def]; push_cast; rfl
  have q1_formula : (q₁ : ℝ) = (q₀ : ℝ) * (s : ℝ) ^ 40 := by simp only [eq_q_one_def]; push_cast; rfl
  have log_q1_pow_bound : Real.log q₁ ≤ T ^ 12 := log_b_pow6_ceil_S20_bound hT h_q_exists_4 (by linarith) h_covering_3 h_third_5
  have h_q_le_q : (q₀ : ℝ) ≤ q₁ := by
    rw [q1_formula]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hs0))
  have h_pow_ineq_5 : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * (T ^ 24) ^ 20 ≤ q₀ := by
    intro P hP'
    rw [h_q_zero_pos]
    calc 8 * (P : ℝ) ^ n' * (T ^ 24) ^ 20 ≤ 8 * (2 * Y) ^ n' * (s : ℝ) ^ 20 := by
          gcongr; exact (hP P hP').1
      _ ≤ max (q : ℝ) (8 * (2 * Y) ^ n') * (s : ℝ) ^ 20 := by gcongr; exact le_max_right _ _
  have h_degree_bound_13 : w.parameter_size_constraints_complexity_degree_bounds ω (T ^ 24) n (fun _ : Unit => q) := by
    intro _
    refine ⟨?_, fun P hP' => ?_⟩
    · have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      exact h_unit_decomposition _ (Real.log_natCast_nonneg q)
        (((Real.log_le_iff_le_exp zero_character_bounded_denominator).mpr h_q_exists_4).trans (le_self_pow₀ analytic_approx_3 (by norm_num)))
    · calc 4 * (P : ℝ) ^ n * (T ^ 24) ^ 20 ≤ 4 * (3 * (Y : ℝ) ^ n) * (T ^ 24) ^ 20 := by
            gcongr; exact (hP P hP').2
        _ = (Y : ℝ) ^ n * (12 * (T ^ 24) ^ 20) := by ring
        _ ≤ (Y : ℝ) ^ n * (hi * S) ^ C := by gcongr
        _ ≤ q := hq
  have h_param_size_bounds : w.parameter_size_constraints_complexity_degree_bounds ω (T ^ 24) n' (fun _ : Unit => q₀) := fun _ =>
    ⟨h_unit_decomposition _ (Real.log_natCast_nonneg q₀)
      ((Real.log_le_log (by exact_mod_cast q_pos_3) h_q_le_q).trans log_q1_pow_bound), fun P hP' => le_trans (by gcongr; norm_num) (h_pow_ineq_5 P hP')⟩
  have h_param_constraints_3 : w.parameter_size_constraints_complexity_degree_bounds ω (T ^ 24) n' (fun _ : Unit => q₁) := fun _ =>
    ⟨h_unit_decomposition _ (Real.log_natCast_nonneg q₁) log_q1_pow_bound, fun P hP' => ((h_param_size_bounds ()).2 P hP').trans h_q_le_q⟩
  have h_q0_leq_q_sq : (q : ℝ) * (T ^ 24) ^ 20 ≤ q₀ := by
    rw [h_q_zero_pos]; gcongr; exact le_max_left _ _
  have q_s_bound : (q₀ : ℝ) * (⌈T ^ 24⌉₊ : ℝ) ^ 40 ≤ q₁ := q1_formula.symm.le
  have aeval_rename_eq : Real.log Y ≤ T ^ 2 := by
    calc Real.log Y ≤ Real.log (2 * Y) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ T := h_covering_3
      _ ≤ T ^ 2 := le_self_pow₀ analytic_approx_3 (by norm_num)
  have hL2 : (2 : ℝ) ≤ T ^ 2 := (by linarith : (2 : ℝ) ≤ T).trans (le_self_pow₀ analytic_approx_3 (by norm_num))
  have h_polarization : 2 * B + 5 ≤ n' := h_n_prime_def_2.ge
  have one : ∀ (lam : ℝ) (k : ℕ), 0 < lam → 1 ≤ k → (T ^ 24) ^ c ≤ k → ((k : ℝ) * T ^ 24) ^ c ≤ lam / k →
      lam ^ c ≤ Y → lam ≤ hi * (T ^ 24) ^ (c + 2) →
      w.compatibility_condition_extension_data_boundedness ω (T ^ 24) n' (fun _ (_ : Unit) => fold_list (zmod_equidistribution_main.power_param (lam / k) lam) (1 / (2 * (B : ℝ))) N)
        β (fun _ : Unit => q₁) (N * (hi * (T ^ 24) ^ (c + 2)) * T ^ 12 * (T ^ 2) ^ c) (10 * N / T ^ 24) := by
    intro lam k is_homogeneous_2 hk from_membership transfer_prop_a l_ne_one linear_le_tower
    have h_witness_50 : lam ^ 3 ≤ (hi * (T ^ 24) ^ (c + 20)) ^ 3 := by
      gcongr
      exact linear_le_tower.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by linarith))
    have h_defect_zero := hc w ω β (T ^ 24) ((hi * (T ^ 24) ^ (c + 20)) ^ 3) (T ^ 2) (T ^ 12) lam Y n' B N k q₁ h_weakly_regular_cons weight_sq_le_t h_prime_ideal_approx
      hL2 replace_constant_result open_set_exists aeval_rename_eq etale_lifting_3 h_polarization h_n_le_sqrt hn_apply from_membership transfer_prop_a l_ne_one h_witness_50 h_param_constraints_3 (one_le_pow₀ analytic_approx_3) log_q1_pow_bound hsq.ge
    have heq : decay_rate_function k lam = zmod_equidistribution_main.power_param (lam / k) lam :=
      funext fun μ => (zmod_equidistribution_main.explicit_modulus_formula is_homogeneous_2 (by omega) μ).symm
    rw [heq] at h_defect_zero
    exact bound_monotonicity_in_B_e h_defect_zero (by gcongr) le_rfl
  set m : ℕ := ⌈(T ^ 24) ^ c⌉₊ with h_m_def_2
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have h_one_le_pow_14 : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (by linarith)
  have h_embedding_range : ∀ x : ℝ, x ≤ 8 * T ^ 5 * hi → x ≤ 66 * hi * (T ^ 24) ^ (c + 1) := by
    intro x hx
    have h5 : T ^ 5 ≤ (T ^ 24) ^ (c + 1) :=
      (pow_le_pow_right₀ analytic_approx_3 (by norm_num : 5 ≤ 24)).trans (le_self_pow₀ (by linarith) (by omega))
    calc x ≤ 8 * T ^ 5 * hi := hx
      _ = hi * (8 * T ^ 5) := by ring
      _ ≤ hi * (66 * (T ^ 24) ^ (c + 1)) := by gcongr; linarith
      _ = 66 * hi * (T ^ 24) ^ (c + 1) := by ring
  have from_membership : ∀ k : ℕ, (T ^ 24) ^ c ≤ k → 1 ≤ k := fun k hk => by exact_mod_cast h_one_le_pow_14.trans hk
  have hlH : lo ≤ 8 * N * hi := hlh.le.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  have h_bound_le : 8 * (N : ℝ) * hi ≤ 8 * T ^ 5 * hi := by gcongr
  obtain ⟨one_le_h, h_coeff_vanishes_3, h_ge_three⟩ := ceiling_product_bounds (c := c) hT h_lo_nonneg_2 hlH h_bound_le
  obtain ⟨h_iter_bounds, h_nlinarith_bound, h_iteration_bound⟩ := parameter_bounds_for_iteration hC hT h_s1_le_s hlo hlh hX hY (by positivity) h_coeff_vanishes_3 h_ge_three (h_embedding_range _ h_bound_le)
  have h_h_bound := one _ _ (by positivity) (from_membership _ one_le_h) one_le_h h_iter_bounds h_nlinarith_bound h_iteration_bound
  have hH := zmod_equidistribution_main.ceiling_ratio_bounds_truncation_defect_and_composite_approximation h_lo_nonneg_2 (by positivity : (0 : ℝ) < 8 * N * hi) hm1 rfl
  have h_remaining_29 : lo ≤ 2 * hi := by linarith
  have hi_le_poly_t : 2 * hi ≤ 8 * T ^ 5 * hi := by
    have : (1 : ℝ) ≤ T ^ 5 := one_le_pow₀ analytic_approx_3
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  obtain ⟨extension_defect, threshold_bound_indexing_construction, h_cubic⟩ := ceiling_product_bounds (c := c) hT h_lo_nonneg_2 h_remaining_29 hi_le_poly_t
  obtain ⟨h_param_bounds, h_param_bound_2, iteration_threshold⟩ := parameter_bounds_for_iteration hC hT h_s1_le_s hlo hlh hX hY (by positivity) threshold_bound_indexing_construction h_cubic (h_embedding_range _ hi_le_poly_t)
  have u_r_nonneg := one _ _ (by positivity) (from_membership _ extension_defect) extension_defect h_param_bounds h_param_bound_2 iteration_threshold
  have hU := zmod_equidistribution_main.ceiling_ratio_bounds_truncation_defect_and_composite_approximation h_lo_nonneg_2 (by positivity : (0 : ℝ) < 2 * hi) hm1 rfl
  obtain ⟨complexification_tensor_lift_2, h_log_height_eq, pade_approx_main, analytic_coord_subalg, gram_det⟩ := ceiling_product_plus_one_bounds (c := c) hT h_lo_nonneg_2 hlh
  set lqlam_eq_j : ℕ := 8 * ⌈hi / lo⌉₊ * m + 1 with term_gnirld
  have val_ne_zero_x : (lqlam_eq_j : ℝ) ≠ 0 := by positivity
  have hLc := zmod_equidistribution_main.scaled_gap_inequalities h_lo_nonneg_2 hlh complexification_tensor_lift_2
  set h_convex_comb_2 : ℝ := 2 * lo * (1 - 1 / (lqlam_eq_j : ℝ)) with h_radius_def
  have h_intro_39 : (lqlam_eq_j : ℝ) * h_convex_comb_2 / lqlam_eq_j = h_convex_comb_2 := mul_div_cancel_left₀ _ val_ne_zero_x
  have h_exp_growth : lo / (4 * (T ^ 24) ^ c) ≤ (lqlam_eq_j : ℝ) * h_convex_comb_2 / lqlam_eq_j := by
    rw [h_intro_39]; exact (div_le_self h_lo_nonneg_2.le (by linarith)).trans analytic_coord_subalg
  obtain ⟨h_supported_by_k_2, weight_sq_le_t, cube_bound⟩ := parameter_bounds_for_iteration hC hT h_s1_le_s hlo hlh hX hY (hLc.1.trans hLc.2.1) pade_approx_main h_exp_growth gram_det
  have hLr := one _ _ (hLc.1.trans hLc.2.1) (from_membership _ h_log_height_eq) h_log_height_eq h_supported_by_k_2 weight_sq_le_t cube_bound
  rw [h_intro_39] at hLr
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ {t lam : ℝ}, 0 < t → t ≤ lam → ∀ i, n' ≤ i → ∀ μ,
      fold_list (zmod_equidistribution_main.power_param t lam) (1 / (2 * (B : ℝ))) N i μ = 0 := by
    intro t lam ht main_result_with_hypotheses_padic_matrix_lie_algebra i hi μ
    show (iterate_step_gap_bounds.fold_list (zmod_equidistribution_main.power_param t lam μ) (1 / (2 * (B : ℝ))) N i).toNNReal = 0
    rw [iterate_step_gap_bounds.vanishes_explicit (zmod_equidistribution_main.upper_bound_one_truncation_defect_and_composite_approximation_3 ht main_result_with_hypotheses_padic_matrix_lie_algebra μ) (by omega : 1 ≤ B) N (by omega : B ≤ i)]
    simp
  have eval_homogeneous_division_equivalence : ∀ {lam : ℝ} {k : ℕ}, 0 < lam → 1 ≤ k → lam / k ≤ lam := fun hl hk =>
    div_le_self hl.le (by exact_mod_cast hk)
  have hz : ∀ i, n' ≤ i → ∀ μ, fold_list (zmod_equidistribution_main.power_param (8 * N * hi / _) (8 * N * hi)) (1 / (2 * (B : ℝ))) N i μ = 0 ∧
      fold_list (zmod_equidistribution_main.power_param (2 * hi / _) (2 * hi)) (1 / (2 * (B : ℝ))) N i μ = 0 ∧
      fold_list (zmod_equidistribution_main.power_param h_convex_comb_2 (lqlam_eq_j * h_convex_comb_2)) (1 / (2 * (B : ℝ))) N i μ = 0 := fun i hi μ =>
    ⟨house_zero_eq_zero_house_function_and_theta_polynomials hH.1 (eval_homogeneous_division_equivalence (by positivity) (from_membership _ one_le_h)) i hi μ, house_zero_eq_zero_house_function_and_theta_polynomials hU.1 (eval_homogeneous_division_equivalence (by positivity) (from_membership _ extension_defect)) i hi μ,
      house_zero_eq_zero_house_function_and_theta_polynomials hLc.1 hLc.2.1.le i hi μ⟩
  obtain ⟨hfG, h_exists_28, hf1, hfe⟩ := combined_polynomial_inequalities (N := N) hC hT hhi prime_ideal_div_tools h_j_not_mem_t
  have hde : (0 : ℝ) < 1 / (12 * T ^ 3) := by positivity
  have h_one_lt_de : 1 / (12 * T ^ 3) ≤ (1 : ℝ) / 10 := by
    have : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ analytic_approx_3
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h_claim := w.main_approximation_transfer_lemma_field_galois_approximation h_weakly_regular_cons hj hjn h_j1_le_n h_lo_nonneg_2 hlh hde h_one_lt_de h_frac_simplify (by positivity) coroot_commutes_with_other_e
    ⟨hH.1, hH.2, le_rfl⟩ ⟨hU.1, hU.2, rfl⟩ hLc hz h_param_constraints_3 h_param_size_bounds h_degree_bound_13 q_s_bound h_q0_leq_q_sq h_pow_ineq_5 (by positivity) hfG
    (by positivity) hf1 h_h_bound u_r_nonneg hLr
  exact bound_monotonicity_in_B_e (monotone_scale h_claim (by linarith) h_s1_le_s) h_exists_28 hfe

end additive_combinatorics_sieve.Field.field_galois_approximation
