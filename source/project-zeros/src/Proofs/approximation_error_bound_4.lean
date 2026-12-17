module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.approximation_threshold_bound
public import Proofs.product_metric_threshold
public import Proofs.sieve_equidist_bound
public import Proofs.bijective_action_lattice_bound
public import Proofs.free_lattice_independence
public import Proofs.good_point_box_construction
public import Proofs.uniform_approximation_bound_2
public import Proofs.normalized_level_bound
public import Proofs.power_tiny_exponent_bound
public import Proofs.monotone_approximability_radius

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_error_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate
open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure spectral_character_approximation.threshold_monotonicity_and_approximation_bounds

def main_approximation_error_bound_statement : Prop :=
  ∃ c : ℕ, ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {q q₁ q' q₁' select_dimension : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] [NeZero q₁'] [NeZero select_dimension]
    {local_embedding : Φ × Fin (r + 1) → grid_function_type} {k₀ : ℤ} {D R o ν lo U δ δ₁ S Λ e def_growth_condition S₁ radius_val z : ℝ} {R₀ R' : ℕ}
    {Θ h_real_value US zc : ℝ},
    large_params_struct h η β r k₀ → zmod_equidistribution_main.sieve_condition sc →
    ∀ s : sieve_construction_estimates.weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    matrix_word_data.parameter_constraints_predicate_height_bounds def_growth_condition S₁ radius_val → Real.log q ≤ z → 1 ≤ z →
    scaled_height h * total_step_count β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) + C * Real.sqrt (ceiling_step_count β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * total_step_count β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) ≤ S₁ → total_step_count β r * (ceiling_step_count β r + 1) ^ 2 * D ≤ def_growth_condition / 10 ^ 10 →
    main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc δ δ₁ o e Λ →
    (select_dimension : ℝ) * sc.T ^ 4 ≤ q' → 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * select_dimension ≤ q₁' → (q₁' : ℝ) ≤ q →
    Real.log (∏ _x : integral_section_main Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : integral_section_main Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    scaled_height h * total_step_count β r * sc.G ^ 2 + 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ h_approx_struct : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc q₁' ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (h_approx_struct x)) →
    ∀ ε : ℝ, Le zmod_shift_add (lift_scaled_box (β := β) s.y) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (h_approx_struct x).toapproximation_data_field_sieve_construction) ε →
      Le zmod_shift_add (combine_box_elements h q' R₀ (lift_scaled_box (β := β) s.y)) (combine_box_elements h select_dimension R' (approximation_data_field_sieve_construction.iInf_mem_x fun x => (h_approx_struct x).toapproximation_data_field_sieve_construction))
        (ε + (C₀ * zmod_equidistribution_main.sieve_decay_power sc 8 + C₀ * Real.sqrt (ceiling_step_count β r + 1) * o + C₀ * radius_val +
          C₀ * (ceiling_step_count β r + 1) * (e + Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (integral_section_main Φ β r)))

set_option maxHeartbeats 800000 in
theorem sum_type_family : main_approximation_error_bound_statement := by
  obtain ⟨combined_param, hA⟩ := existence_of_good_c_main
  obtain ⟨group_action_orbit_separation, h_orbit_sep, orbit_separation_2⟩ := pairwise_approximation.uniform_constant_C_for
  refine ⟨max combined_param 2, 20 * group_action_orbit_separation + 200, ?_⟩
  intro C hC w sc h η β r Φ _ _ q q₁ q' q₁' select_dimension _ _ _ _ _ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e def_growth_condition S₁ radius_val z R₀ R'
    Θ h_real_value US zc hN hT s hq h_witness_7 h_matrix_eq hz coordinate_satisfies_H hR₀ h_main_result_11 hS₁ hD quadratic_fourier_bound h_valuation_nonneg_3 h_in_weight_le h_log_q_le_sct h_bilinear_bound_2 h_log_repr_bound h_fourth_component_6 p_adic_bound h_approx_struct h_zeta_in_k
    ε hε
  have env := quadratic_fourier_bound.env
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  by_cases omega1_relation : Fintype.card (integral_section_main Φ β r) = 0
  · have hE : IsEmpty (integral_section_main Φ β r) := Fintype.card_eq_zero_iff.mp omega1_relation
    rw [omega1_relation, Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero]
    have hsub : ∀ {m : ℕ} (a b : canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => m), a = b := fun a b =>
      funext fun x => hE.elim x
    refine ⟨fun d => ⟨fun a b _ => hsub a b, fun b => ⟨b, hsub _ _⟩⟩, fun A X h_mul_le_16 => ?_⟩
    have hA' : (fun o => zmod_shift_add (A o) (X o)) = A := funext fun o => hsub _ _
    rw [hA', dist_self]
    let E : (canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => q') × canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => select_dimension)) ≃
        (canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => q) × canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => q₁')) :=
      { toFun := fun _ => (fun x => hE.elim x, fun x => hE.elim x)
        invFun := fun _ => (fun x => hE.elim x, fun x => hE.elim x)
        left_inv := fun p => Prod.ext (hsub _ _) (hsub _ _)
        right_inv := fun p => Prod.ext (hsub _ _) (hsub _ _) }
    have hU := indep_equiv_map h_mul_le_16 E
    have h0 := hε.2 (fun o => (E (A o, X o)).1) (fun o => (E (A o, X o)).2) hU
    exact le_trans dist_nonneg h0
  have hM1 : (1 : ℝ) ≤ Fintype.card (integral_section_main Φ β r) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr omega1_relation
  have norm_inv_two_complex_le_one : 2 ≤ max combined_param 2 := le_max_right _ _
  have beta_ne_zero := hN.beta_pos_x
  have one_le_exp_beta : β ≤ 1 := by linarith [hN.beta_bound_4]
  have h_theta_lower : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ beta_ne_zero]; linarith [hN.beta_bound_4]
    linarith [quadratic_fourier_bound.inv_beta_le_theta]
  have theta_sq_le : Θ ^ 2 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) norm_inv_two_complex_le_one) env.theta_power_bound_5
  have theta_le_theta_sq : Θ ≤ Θ ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have theta_sum_bound : 2 * Θ ≤ Θ ^ 2 := by
    have h1 : 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Θ ^ 2 = Θ * Θ := by ring
    linarith
  have height_product_bound : sc.T ≤ h := le_trans (le_self_pow₀ analytic_approx (by omega)) env.t_upper_bound
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have radius_bound_2 : 2 * (r : ℝ) ≤ ceiling_step_count β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (ceiling_step_count β r : ℝ) := by unfold ceiling_step_count; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ beta_ne_zero]
      have := mul_le_mul_of_nonneg_left one_le_exp_beta (by linarith : (0 : ℝ) ≤ 60 * r)
      linarith
    linarith
  have hρ : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by simp [total_step_count]
  have rho_cont_diff : (1 : ℝ) ≤ total_step_count β r := by rw [hρ]; linarith
  have h_nonneg_product_11 : (ceiling_step_count β r : ℝ) + 2 * r ≤ sc.T := by linarith [quadratic_fourier_bound.ceiling_step_bound]
  have h_ne_zero_4 : (0 : ℝ) ≤ (ceiling_step_count β r : ℝ) := Nat.cast_nonneg _
  have homogeneous_degree : scaled_height h = 7 / 5 * h := rfl
  have h_poly_coeff_nonneg : 0 < scaled_height h * (total_step_count β r : ℝ) := by
    rw [homogeneous_degree]; have := hN.h_pos; positivity
  have ht := Real.coe_toNNReal (scaled_height h * (total_step_count β r : ℝ)) h_poly_coeff_nonneg.le
  obtain ⟨t, t_def⟩ : ∃ t : ℝ≥0, t = Real.toNNReal (scaled_height h * (total_step_count β r : ℝ)) := ⟨_, rfl⟩
  rw [← t_def] at ht
  have h_tendsto_2 : sc.T ≤ (t : ℝ) := by
    rw [ht, homogeneous_degree]
    have h1 := mul_le_mul_of_nonneg_left rho_cont_diff hN.h_pos.le
    have h2 : 0 ≤ h * (total_step_count β r : ℝ) := mul_nonneg hN.h_pos.le (by linarith)
    linarith
  have height_of_finite_family_nonneg : (0 : ℝ) < (t : ℝ) := by linarith
  have t_ne_zero : 0 < t := by exact_mod_cast height_of_finite_family_nonneg
  have q_ne_zero_6 : (0 : ℝ) < q' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q'))
  have h_q1_pos_3 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁'))
  have approximation_bound_4 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by linarith)) (one_le_pow₀ analytic_approx)
    have h2 := mul_le_mul_of_nonneg_right h1 q_ne_zero_6.le
    linarith
  have hq3 : 3 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * (select_dimension : ℝ) * sc.T ^ 4 ≤ q₁' := by
    have im_lower_bound_relaxation : (3 : ℝ) ^ ceiling_step_count β r ≤ 4 ^ ceiling_step_count β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have t_pow_four_le_ten : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
    have h_dim_nonneg : (0 : ℝ) ≤ select_dimension := Nat.cast_nonneg _
    calc 3 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * (select_dimension : ℝ) * sc.T ^ 4
        ≤ 4 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * (select_dimension : ℝ) * sc.T ^ 10 := by gcongr
      _ = 4 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * select_dimension := by ring
      _ ≤ q₁' := h_in_weight_le
  have log_witness_bound : Real.log (∏ _x : integral_section_main Φ β r, (q' : ℝ)) ≤ Real.log (∏ _x : integral_section_main Φ β r, (q : ℝ)) :=
    Real.log_le_log (by simp only [Finset.prod_const]; positivity)
      (by simp only [Finset.prod_const]; exact pow_le_pow_left₀ q_ne_zero_6.le approximation_bound_4 _)
  have nonvanishing_log_representation := sum_le_T_pow hT log_witness_bound h_log_repr_bound
  have h_log_inverse_eq : Real.log q ≤ sc.T := by linarith [quadratic_fourier_bound.kappa_z_bound]
  have log_q_le_sc : Real.log q₁' ≤ sc.T := le_trans (Real.log_le_log h_q1_pos_3 h_log_q_le_sct) h_log_inverse_eq
  have hMod := scaled_preservation (β := β) quadratic_fourier_bound.lam_nonneg quadratic_fourier_bound.error_nonnegativity s.mod
  have boolean_component_weight : ∀ i : Fin 3, ∀ u : ℤ, some (three_point_finset i) = some u → |u| ≤ 2 := by
    intro i u hu
    cases Option.some.inj hu
    fin_cases i <;> simp [three_point_finset]
  have h_shift_add : ∀ i : Fin 3, Le zmod_shift_add (half_sum_def (β := β) (some (three_point_finset i)) q' (lift_scaled_box (β := β) s.y))
      (half_sum_def (β := β) (some (three_point_finset i)) select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (h_approx_struct x).toapproximation_data_field_sieve_construction))
      (ε + ((ceiling_step_count β r : ℝ) + 1) * e + ((ceiling_step_count β r : ℝ) + 1) * Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S +
        zmod_equidistribution_main.sieve_decay_power sc 5) := fun i =>
    main_approximation_bound_threshold_monotonicity_and_approximation_bounds hT hN.h_r_ge_one_2 h_nonneg_product_11 _ _ hε hMod h_bilinear_bound_2 h_valuation_nonneg_3 hq3 nonvanishing_log_representation env.size_le_t_pow _ (boolean_component_weight i)
  have orbit_le_c : group_action_orbit_separation ≤ C := by linarith
  have h_o_nonneg := quadratic_fourier_bound.offset_nonneg
  have h_s1_nonneg : (0 : ℝ) ≤ S₁ := by linarith [h_matrix_eq.h_height_lower_bound_2]
  have replace_constant_result := replace_constant_smaller h_orbit_sep orbit_le_c (by linarith) (by linarith) h_s1_nonneg hS₁
  have hy0 : 0 ≤ C * Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * (o + 1) := by
    have : 0 ≤ C := by linarith
    positivity
  have h_r0_upper_bound : scaled_height h * (total_step_count β r : ℝ) *
      (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) *
        ((ceiling_step_count β r : ℝ) + 1) + C * Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * (o + 1)) + 2 ≤ R₀ := hR₀
  have h_bound_cxr1 := bound_cXr1_by_R0_over_a h_orbit_sep orbit_le_c h_poly_coeff_nonneg (by linarith) hy0 (Nat.cast_nonneg R₀) h_r0_upper_bound
  rw [← ht] at h_bound_cxr1
  have h_nonneg_54 : 0 ≤ radius_val := le_trans (by have := h_matrix_eq.h_height_lower_bound_2; positivity) h_matrix_eq.delta_lower_bound
  have h_nonneg_product_45 : 0 ≤ group_action_orbit_separation * (Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * (o + radius_val)) := by positivity
  have h_nonneg_51 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := Real.rpow_nonneg valuation_subring_integral.le _
  have h_xi_in_r : ∀ i : Fin 3, approximable_by_ball (half_sum_def (β := β) (some (three_point_finset i)) q' (lift_scaled_box (β := β) s.y))
      ((R₀ : ℝ) / (t : ℝ)) (group_action_orbit_separation * (Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * (o + radius_val)) + zmod_equidistribution_main.sieve_decay_power sc 6) := fun i =>
    monotone_in_threshold_threshold_monotonicity_and_approximation_bounds (orbit_separation_2 hN s.rat h_o_nonneg h_matrix_eq hz coordinate_satisfies_H replace_constant_result hD h_bound_cxr1 i) (le_add_of_nonneg_right h_nonneg_51)
  have term_pfijol : sc.G ^ 2 ≤ (R' : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ height_of_finite_family_nonneg, ht]
    have h1 : sc.G ^ 2 * (scaled_height h * (total_step_count β r : ℝ)) = scaled_height h * (total_step_count β r : ℝ) * sc.G ^ 2 := by ring
    linarith
  have hyR : ∀ i : Fin 3, approximable_by_ball (half_sum_def (β := β) (some (three_point_finset i)) select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (h_approx_struct x).toapproximation_data_field_sieve_construction))
      ((R' : ℝ) / (t : ℝ)) (group_action_orbit_separation * (Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * (o + radius_val)) + zmod_equidistribution_main.sieve_decay_power sc 6) := fun i =>
    monotone_in_threshold_threshold_monotonicity_and_approximation_bounds (monotone_approximability_radius.bounded_coeff_monotone_increasing (hA hN (quadratic_fourier_bound.mono (le_max_left _ _)) log_q_le_sc h_approx_struct h_zeta_in_k i) term_pfijol)
      (le_add_of_nonneg_left h_nonneg_product_45)
  have h_separation_2 := matrix_word_data.lattice_distance_bound_predicate_height_bounds coefficient_vector_injective good_point_condition_base_case_main_sieve_estimate (by norm_num) t_ne_zero h_shift_add h_xi_in_r hyR
  have hcard : (Fintype.card (integral_section_main Φ β r) : ℝ) =
      Fintype.card (Φ × Fin (r + 1)) * ((ceiling_step_count β r : ℝ) + 1) := by
    simp [integral_section_main, Fintype.card_prod, Fintype.card_fin]
  have hm1 : 1 ≤ Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  have hΦ : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by
    have h0 : Fintype.card (Φ × Fin (r + 1)) ≠ 0 := by
      intro h0
      have : (Fintype.card (integral_section_main Φ β r) : ℝ) = 0 := by rw [hcard, h0]; simp
      exact omega1_relation (by exact_mod_cast this)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have h_m_le_n_3 : Real.sqrt ((ceiling_step_count β r : ℝ) + 1) ≤ Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    apply Real.sqrt_le_sqrt
    rw [hcard]
    have := mul_le_mul_of_nonneg_right hΦ (by linarith : (0 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1)
    linarith
  have h_exp_nonneg_2 : ∀ k, k ≤ 8 → zmod_equidistribution_main.sieve_decay_power sc k ≤ zmod_equidistribution_main.sieve_decay_power sc 8 := by
    intro k hk
    unfold zmod_equidistribution_main.sieve_decay_power
    apply Real.rpow_le_rpow_of_exponent_le analytic_approx
    have : ((1 : ℝ) / 3) ^ 8 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith
  have h_schanuel_eventually : 1 / (t : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 8 := by
    have h1 := power_tiny_exponent_bound hT (le_refl (1 : ℝ)) (Real.one_le_rpow analytic_approx (by norm_num)) h_tendsto_2
    have h2 : 0 ≤ additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (1 * sc.T ^ (-10 : ℝ)) (sc.T ^ (1 / 2000 : ℝ)) := Real.sqrt_nonneg _
    have h3 : 2 / (t : ℝ) = 2 * (1 / (t : ℝ)) := by ring
    linarith
  have hfin := main_inequality_estimation (ε := ε) (κ := additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S) (r₁ := (ceiling_step_count β r : ℝ) + 1)
    (sq := Real.sqrt ((ceiling_step_count β r : ℝ) + 1)) (m := Real.sqrt (Fintype.card (integral_section_main Φ β r))) (o := o) (radius_val := radius_val)
    (t := (t : ℝ)) h_orbit_sep quadratic_fourier_bound.error_nonnegativity quadratic_fourier_bound.lam_nonneg
    (Real.sqrt_nonneg _) (h_exp_nonneg_2 5 (by norm_num)) (h_exp_nonneg_2 6 (by norm_num)) h_schanuel_eventually
    (Real.rpow_nonneg valuation_subring_integral.le _) (by linarith) (Real.sqrt_nonneg _) h_o_nonneg h_nonneg_54 hm1 h_m_le_n_3
  subst t_def
  unfold combine_box_elements
  exact matrix_word_data.le_monotone_in_delta h_separation_2 hfin

end spectral_character_approximation.main_sieve_estimate.main_approximation_error_bound
