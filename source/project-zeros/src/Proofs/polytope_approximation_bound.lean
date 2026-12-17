module

public import Proofs.sieve_certificate
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.geometric_grid_existence
public import Proofs.geometric_grid_partition
public import Proofs.zeta_approximation_smoothness
public import Proofs.frequency_window_major_arc

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence.monotone_map_inequalities
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.subexponential_matrix

theorem approximation_bound_with_exp {ce c : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h η : ℝ} (hS : spectral_character_approximation.sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50) {k₁ : ℤ} (hk : 0 ≤ k₁)
    (from_membership : Real.exp (k₁ * η) ≤ sc.T) (hK : (k₁ : ℝ) ≤ sc.T) {c' : ℕ} (hc : 2 * c' + 2 ≤ c) :
    integral_section_main c' sc (spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 k₁) sc.T ∧
      ((spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 k₁).β * sc.T) ^ c' ≤ sc.G := by
  have analytic_approx : 1 ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hKc : (((k₁ - 0).toNat : ℕ) : ℝ) = (k₁ : ℝ) := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    rw [sub_zero] at h1 ⊢
    exact_mod_cast h1
  have hβ : (spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 k₁).β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have h_mem_t : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) hS.t_pow_le_h
  have one_le_ht : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_mem_t analytic_approx
  have hcc : c' ≤ c := by omega
  have house_pow_le_pow_house : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ one_le_ht hcc
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hS.lo_is_nat_floor, ?_, hS.Y_sandwich_bound⟩, ?_⟩
  · show (((k₁ - 0).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKc]
    exact hK
  · show Real.exp ((((k₁ - 0).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKc]
    exact from_membership
  · rw [hβ]
    exact (pow_le_pow_right₀ analytic_approx hcc).trans hS.t_pow_le_h
  · rw [hβ]
    exact house_pow_le_pow_house.trans hS.lower_endpoint_bound
  · rw [hβ]
    exact house_pow_le_pow_house.trans hS.scale_bound
  · intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hcc)
    gcongr
  · rw [hβ]
    exact house_pow_le_pow_house.trans hS.threshold_bound_5

theorem log_threshold_existence {sc : sieve_parameter_context} {η : ℝ} (hη : 0 < η) (eta_bound : η ≤ 1 / 50) (h_bounded_dependence_3 : η⁻¹ ≤ sc.T - 1) :
    0 ≤ log_threshold_exponent η ∧ ((log_threshold_exponent η : ℤ) : ℝ) ≤ sc.T ∧ Real.exp ((log_threshold_exponent η : ℝ) * η) ≤ 5 * (1 - 1 / sc.T) ∧
      Real.exp ((log_threshold_exponent η : ℝ) * η) ≤ sc.T := by
  have hT := sc.sc_T_lower_bound
  have hl : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have linear_le_tower : Real.log 1.8 < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlt := Real.log_two_lt_d9
  have hgt := Real.log_two_gt_d9
  have hc := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have hc0 : (0 : ℝ) ≤ Real.log 1.8 / η := div_nonneg hl.le hη.le
  have hw : (log_threshold_exponent η : ℝ) < Real.log 1.8 / η + 1 := hc
  have hw0 : 0 ≤ log_threshold_exponent η := by
    unfold log_threshold_exponent
    exact Int.ceil_nonneg hc0
  have log_height_division_bound : Real.log 1.8 / η ≤ η⁻¹ := by
    rw [div_eq_mul_inv]
    have : Real.log 1.8 ≤ 1 := by linarith
    nlinarith [inv_pos.2 hη]
  have H_product_rule : (log_threshold_exponent η : ℝ) * η ≤ Real.log 1.8 + 1 / 50 := by
    have e1 : (log_threshold_exponent η : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right hw.le hη.le
    have e2 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have exp_nilpotent_intertiner : Real.exp ((log_threshold_exponent η : ℝ) * η) ≤ 1.8 * 2 := by
    calc Real.exp ((log_threshold_exponent η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log 2) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1.8 * 2 := by
          rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  have hinv : 1 / sc.T ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine ⟨hw0, by linarith, by linarith, by linarith⟩

theorem main_existence_theorem_polytope_transform_property_preservation (hH : uniform_nonempty_property) : ∃ mod_Mprime_lift : ℕ, ∀ ce : ℕ, mod_Mprime_lift ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) (P : grid_function_type),
    spectral_character_approximation.sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → 0 < η → η ≤ 1 / 50 → η⁻¹ ≤ sc.T - 1 → m ≤ sc.n → P.valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) →
    (∀ (Q : ℕ) [NeZero Q], sc.Y ^ sc.n * (h * sc.T) ^ c ≤ Q → Real.log Q ≤ sc.T →
        Nonempty (w.field_sieve_data sc Q (P.iterative_join h η))) ∧
      ∀ (q : ℕ) [NeZero q], (5 : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ : spectral_character_approximation.structure_with_cell_distance_bound w sc q (P.iterative_join h η), spectral_character_approximation.zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
  obtain ⟨mod_Mprime_lift, hC⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.main_theorem_zeta_smoothness hH
  refine ⟨mod_Mprime_lift, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.main_existence_theorem_geometric_grid_existence hH ce
  refine ⟨2 * (cF + mod_Mprime_lift) + 2, fun c hc => ?_⟩
  intro B x w sc h η m P hS hη eta_bound h_bounded_dependence_3 hm hP
  have analytic_approx : 1 ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hh : 0 < h := lt_of_lt_of_le (pow_pos valuation_subring_integral c) hS.t_pow_le_h
  have h_mem_t : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) hS.t_pow_le_h
  have one_le_ht : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_mem_t analytic_approx
  obtain ⟨hw0, h_w_mem_t, y_plus_two_pow, h_mem_diff⟩ := log_threshold_existence (sc := sc) hη eta_bound h_bounded_dependence_3
  obtain ⟨h_w_le_truncation, h_option_equiv_eq⟩ := approximation_bound_with_exp hS hh hη eta_bound hw0 h_mem_diff h_w_mem_t (c' := cF) (by omega)
  obtain ⟨h_lex_group_def, galois_equivariance⟩ := approximation_bound_with_exp hS hh hη eta_bound hw0 h_mem_diff h_w_mem_t (c' := mod_Mprime_lift) (by omega)
  have hβ : (spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η)).β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have hτ : (spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η)).β⁻¹ ≤ sc.τ := by
    rw [hβ]
    exact hS.h_inv_le_tau
  obtain ⟨hst, padic_val_bound, h_main_implication_2, h_ball_bound_2⟩ := spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.partition_grid_properties P hP hh hη eta_bound
  have decreasing_sequence : decreasing_truncated_sequence_prop sc.n (P.iterative_join h η) :=
    ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  refine ⟨fun Q _ hQ h_l_bound => ?_, fun q _ hq hlq => ?_⟩
  · refine hF w sc _ h_w_le_truncation h_option_equiv_eq hS.minimal_poly_degree_equals_height hτ (P.iterative_join h η) Q decreasing_sequence h_main_implication_2 padic_val_bound ?_ h_l_bound
    rw [hβ]
    refine le_trans ?_ hQ
    have : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ one_le_ht (by omega)
    have hY : 0 ≤ sc.Y ^ sc.n := by
      have := hS.Y_sandwich_bound
      obtain ⟨well_typed_assignment, h_t_2⟩ :=
        Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
      have h_lo_bounded : sc.lo ≤ sc.Y := ((sc.scaled_component_has well_typed_assignment h_t_2).1).trans (sc.scaled_component_has well_typed_assignment h_t_2).2
      have h_lo_nonneg_2 : 0 ≤ sc.lo := le_trans (by positivity) hS.lower_endpoint_bound
      exact pow_nonneg (h_lo_nonneg_2.trans h_lo_bounded) _
    exact mul_le_mul_of_nonneg_left this hY
  · refine hC w sc _ ⟨⟨?_, hτ⟩, h_lex_group_def⟩ galois_equivariance 5 Nat.prime_five (by push_cast; linarith [sc.sc_T_lower_bound]) 0
      (spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η)).K (by simp) ?_ (P.iterative_join h η) m hm hst padic_val_bound h_main_implication_2 h_ball_bound_2 q
      ?_ (by linarith)
    · rw [hS.minimal_poly_degree_equals_height]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hce)
    · show Real.exp ((((log_threshold_exponent η - 0).toNat : ℕ) : ℝ) * η) ≤ _
      have hKc : (((log_threshold_exponent η - 0).toNat : ℕ) : ℝ) = (log_threshold_exponent η : ℝ) := by
        have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hw0)
        rw [sub_zero] at h1 ⊢
        exact_mod_cast h1
      rw [hKc]
      push_cast
      exact y_plus_two_pow
    · refine le_trans ?_ hq
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by omega)) (by positivity)

end spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence.monotone_map_inequalities
