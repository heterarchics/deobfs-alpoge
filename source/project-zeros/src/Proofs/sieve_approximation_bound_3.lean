module
public import Proofs.weighted_sum_construction_3
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.sieve_bound_inequalities
public import Proofs.approximation_construction
public import Proofs.sieve_approximation_bounds_11
public import Proofs.free_lattice_independence
public import Proofs.sieve_zeta_extension
public import Proofs.sum_reindex_lift
public import Proofs.sieve_threshold_bounds
public import Proofs.parameter_growth_ineq
public import Proofs.exponential_counting_bounds
public import Proofs.cardinality_kappa_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.cone_construction_equidistribution
open spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem main_sieve_approximation_bound (hTS : pairing_pattern_structure.main_complexity_bound_statement) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c₀ sc g →
    integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → zmod_equidistribution_main.sieve_condition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.pairing_map i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ (q q' N₁ R : ℕ) [NeZero q] [NeZero q'] [NeZero N₁],
      Θ ^ ((c : ℝ) * Θ) ≤ N₁ → (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q' → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q ^ c ≤ sc.T → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁ →
      (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 3 →
    ∀ (J : w.field_sieve_data sc q (weighted_indicator_sum_sieve_approximation_2 g f))
      (convexity_majorization_property : ∀ α : Unit × Fin (m + 1),
        w.field_sieve_data sc N₁ (pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))),
      Le zmod_shift_add (construct_from_J m k J q' ϖ R)
        (approximation_data_field_sieve_construction.cycle_add (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Unit × Fin (m + 1) => approximation_data_field_sieve_construction.scaled_cycle ((5 * r - k : ℕ) : ℝ≥0))
          (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (convexity_majorization_property α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))) (Θ ^ (-(A : ℝ))) := by
  obtain ⟨c₀, hE⟩ := pairing_pattern_structure.main_sieve_bound_theorem hTS
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C₀, extend_graph_with_multiplicities, pi_form_sum, hE⟩ := hE ce hce
  let C : ℕ := 2 * (A + C₀ + extend_graph_with_multiplicities + 10)
  let c : ℕ := 10 ^ 5 * (A + C₀ + C + extend_graph_with_multiplicities + pi_form_sum + 10) ^ 2
  refine ⟨C, c, ?_⟩
  intro w sc g parameter_constraints_main h_extra_27 h_beta_in_g h_omega_tends_zero h_pow_le_17 he Θ r m k hm h_intro_var_31 hrn r_le_theta hΘ h_scaled_bound_le_threshold h_sep beta_in_t hη ϖ i₀ hi₀ h_archimedean_val hϖ f bilinear_form_neg_left hf
    q q' N₁ R _ _ _ hN₁ hq' hq h_log_inverse_eq h_ineq_bound_3 convexity_hypothesis hR h_smul_collinear J convexity_majorization_property
  let ε : ℝ := Θ ^ (-(C : ℝ))
  let κ : ℕ := ⌈ε⁻¹ ^ 2⌉₊
  let tiling_type : ℝ := max (Real.log q) (Θ ^ (2 * C + 2 + extend_graph_with_multiplicities))
  let ρ : option_int_type → ℕ := fun v => match v with
    | none => k
    | some _ => 0
  have hρ : ∀ v, ((ρ v : ℕ) : ℝ≥0) = optional_nnreal_val k v := by
    intro v; cases v <;> simp [ρ, optional_nnreal_val]
  let kl : ℕ := ⌈(C : ℝ) * Real.log Θ / g.η⌉₊
  let uniform_zero_bound : ℕ := ⌈Real.log 2 / g.η⌉₊
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_omega_tends_zero.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have hX1 : 1 ≤ A + C₀ + C + extend_graph_with_multiplicities + pi_form_sum + 10 := by omega
  have c_le_x : 10 ^ 5 * (A + C₀ + C + extend_graph_with_multiplicities + pi_form_sum + 10) ≤ c := by
    show _ ≤ 10 ^ 5 * (A + C₀ + C + extend_graph_with_multiplicities + pi_form_sum + 10) ^ 2
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h_sqrt_sq_eq : c = 10 ^ 5 * (A + C₀ + C + extend_graph_with_multiplicities + pi_form_sum + 10) ^ 2 := rfl
  have h_idempotent_eq : ∀ a b : ℕ, a ≤ 10 ^ 4 * (A + C₀ + C + extend_graph_with_multiplicities + pi_form_sum + 10) → b ≤ A + C₀ + C + extend_graph_with_multiplicities + pi_form_sum + 10 → a * b ≤ c := by
    intro a b ha hb
    calc a * b ≤ (10 ^ 4 * (A + C₀ + C + extend_graph_with_multiplicities + pi_form_sum + 10)) * (A + C₀ + C + extend_graph_with_multiplicities + pi_form_sum + 10) := Nat.mul_le_mul ha hb
      _ ≤ c := by
        rw [h_sqrt_sq_eq, sq, Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
  have h_sum_le_c : (2 * C + 2 + extend_graph_with_multiplicities) * pi_form_sum ≤ c := h_idempotent_eq _ _ (by omega) (by omega)
  have extend_mult_bound : (4 * C + 6) * extend_graph_with_multiplicities + 2 * C + 2 * pi_form_sum ≤ c := by
    have e1 : (4 * C + 6) * extend_graph_with_multiplicities ≤ (6 * C + 2 * pi_form_sum + 6) * extend_graph_with_multiplicities := Nat.mul_le_mul_right _ (by omega)
    have e2 : (6 * C + 2 * pi_form_sum + 6) * (extend_graph_with_multiplicities + 1) = (6 * C + 2 * pi_form_sum + 6) * extend_graph_with_multiplicities + (6 * C + 2 * pi_form_sum + 6) := by ring
    have eval_rename_sum_inr_eq_aeval_map := h_idempotent_eq (6 * C + 2 * pi_form_sum + 6) (extend_graph_with_multiplicities + 1) (by omega) (by omega)
    omega
  have obtain_result_6 : 3 ^ 8 * (A + C₀ + 10) ≤ c := by omega
  have h_final_bound_2 : 1000 * (2 * C + 2) ≤ c := by omega
  have term_ewtqht : pi_form_sum ≤ c := by omega
  have h_closure_prop : 2000 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have h_third_3 : Θ ≤ sc.T ^ ((c : ℝ)⁻¹) := by
    have h := Real.rpow_le_rpow (pow_nonneg h_cast_nonneg_4.le c) h_scaled_bound_le_threshold (inv_nonneg.mpr hc0.le)
    rwa [Real.pow_rpow_inv_natCast h_cast_nonneg_4.le (by omega : c ≠ 0)] at h
  have pow_eq_tau : ∀ a : ℕ, 1000 * a ≤ c → Θ ^ a ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    intro a ha
    have h1 : Θ ^ a ≤ (sc.T ^ ((c : ℝ)⁻¹)) ^ a := pow_le_pow_left₀ h_cast_nonneg_4.le h_third_3 a
    rw [← Real.rpow_natCast (sc.T ^ _) a, ← Real.rpow_mul valuation_subring_integral.le] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx ?_)
    rw [inv_mul_le_iff₀ hc0]
    have : ((1000 * a : ℕ) : ℝ) ≤ c := by exact_mod_cast ha
    push_cast at this; linarith
  have pow_le_sc : ∀ a b : ℕ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b h => pow_le_pow_right₀ h_defect_lower_bound h
  have h_eps_inv_mul : ε⁻¹ = Θ ^ C := by
    simp only [ε]; rw [Real.rpow_neg h_cast_nonneg_4.le, inv_inv, Real.rpow_natCast]
  have hε0 : 0 < ε := Real.rpow_pos_of_pos h_cast_nonneg_4 _
  have epsilon_minus_one_mem : ε ≤ 1 / 10 := by
    have h1 : (1 : ℝ) ≤ Θ ^ C := one_le_pow₀ h_defect_lower_bound
    have h2 : (100 : ℝ) ≤ Θ ^ C := le_trans hΘ (by simpa using pow_le_sc 1 C (by omega))
    have : ε = (Θ ^ C)⁻¹ := by rw [← h_eps_inv_mul, inv_inv]
    rw [this]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h_kappa_ge_one : 1 ≤ κ := by
    have : (0 : ℝ) < ε⁻¹ ^ 2 := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
  have h_kappa_prop_2 : (κ : ℝ) ≤ 2 * Θ ^ (2 * C) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ε⁻¹ ^ 2 by positivity)
    have h2 : ε⁻¹ ^ 2 = Θ ^ (2 * C) := by rw [h_eps_inv_mul, ← pow_mul, mul_comm]
    have h3 : (1 : ℝ) ≤ Θ ^ (2 * C) := one_le_pow₀ h_defect_lower_bound
    simp only [κ]; rw [h2] at h1 ⊢; linarith
  have theta_le_max : Θ ^ (2 * C + 2 + extend_graph_with_multiplicities) ≤ tiling_type := le_max_right _ _
  have theta_power_bound_3 : ∀ a : ℕ, a ≤ 2 * C + 2 + extend_graph_with_multiplicities → Θ ^ a ≤ tiling_type := fun a h => (pow_le_sc a _ h).trans theta_le_max
  have h_theta_le_bound_3 : Θ ≤ tiling_type := by simpa using theta_power_bound_3 1 (by omega)
  have h_m_le_n_3 : (m : ℝ) ≤ r := by exact_mod_cast (show m ≤ r by omega)
  have hmn : m ≤ sc.n := by omega
  have m_le_bound : (m : ℝ) ≤ tiling_type := by linarith
  have h_card_eq : (Fintype.card (pairing_pattern_structure.index_type_sieve_approximation_main_theorems Unit κ m) : ℝ) = κ * (m + 1) := by
    simp [pairing_pattern_structure.index_type_sieve_approximation_main_theorems]
  have h_root_card_bound : (κ : ℝ) * (m + 1) ≤ Θ ^ (2 * C + 2) := by
    have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
    have h2 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    calc (κ : ℝ) * (m + 1) ≤ (2 * Θ ^ (2 * C)) * (2 * Θ) := by gcongr
      _ = 4 * Θ * Θ ^ (2 * C) := by ring
      _ ≤ Θ * Θ * Θ ^ (2 * C) := by gcongr; linarith
      _ = Θ ^ (2 * C + 2) := by ring
  have h_kappa_le : (κ : ℝ) ≤ tiling_type := by
    have : (κ : ℝ) ≤ κ * (m + 1) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
    linarith [theta_power_bound_3 (2 * C + 2) (by omega)]
  have h_card_bound_21 : (Fintype.card (pairing_pattern_structure.index_type_sieve_approximation_main_theorems Unit κ m) : ℝ) ≤ tiling_type := by
    rw [h_card_eq]; linarith [theta_power_bound_3 (2 * C + 2) (by omega)]
  have h_obtained_5 : ε⁻¹ ≤ tiling_type := by rw [h_eps_inv_mul]; exact theta_power_bound_3 C (by omega)
  have log_y_bound_2 : sc.n * Real.log sc.Y ≤ tiling_type := by linarith
  have h_hundred_le : 100 ≤ tiling_type := by linarith
  have h_extend_le_bound : (extend_graph_with_multiplicities : ℝ) ≤ tiling_type := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) extend_graph_with_multiplicities
    have h2 : (extend_graph_with_multiplicities : ℝ) ≤ 1 + extend_graph_with_multiplicities * (Θ - 1) := by
      have h0 : (0 : ℝ) ≤ extend_graph_with_multiplicities := Nat.cast_nonneg _
      have h4 : (extend_graph_with_multiplicities : ℝ) * 1 ≤ extend_graph_with_multiplicities * (Θ - 1) := mul_le_mul_of_nonneg_left (by linarith) h0
      linarith
    have h3 : (1 + (Θ - 1)) ^ extend_graph_with_multiplicities = Θ ^ extend_graph_with_multiplicities := by ring_nf
    linarith [theta_power_bound_3 extend_graph_with_multiplicities (by omega)]
  have kl_eq_ceil : kl = ⌈Real.log ε⁻¹ / g.η⌉₊ := by
    rw [h_eps_inv_mul, Real.log_pow]
  have subordinate_pair : (Fintype.card Unit : ℝ) ≤ sc.T := by simpa using analytic_approx
  have rho_le_bound_2 : ∀ v, (ρ v : ℝ) ≤ tiling_type := by
    intro v; cases v
    · show (k : ℝ) ≤ tiling_type
      have : (k : ℝ) ≤ r := by exact_mod_cast (show k ≤ r by omega)
      linarith
    · show ((0 : ℕ) : ℝ) ≤ tiling_type
      simp; linarith
  have h_m_le_theta : (m : ℝ) ≤ Θ := by linarith
  obtain ⟨approximation_bound_4, hQ, nonvanishing_log_representation, nonvanishing_log_witness, h_nonvanishing_13, h_valuation_pow_eq⟩ :=
    parameter_growth_inequality_chain.parameter_inequality_chain_parameter_growth_inequality_chain h_omega_tends_zero h_closure_prop h_defect_lower_bound (show m ≤ r by omega) hq' hq h_log_inverse_eq
  obtain ⟨h_scale_mono, h_scale_param_ineq, h_monotone⟩ := scale_parameter_inequalities.monotone_in_T term_ewtqht parameter_constraints_main h_omega_tends_zero h_extra_27 h_beta_in_g h_pow_le_17
  obtain ⟨h_open_condition, h_varpi_le_sc⟩ := scale_parameter_inequalities.T_le_varpi_le_G parameter_constraints_main h_omega_tends_zero hϖ hR h_smul_collinear
  have h_one_le_t_pow_2 := scale_parameter_inequalities.T_le_exp_Theta parameter_constraints_main h_omega_tends_zero beta_in_t
  obtain ⟨counting_bound, q_prime_witness⟩ := exponential_counting_bounds.counting_bound_pair (κ := κ) extend_mult_bound hΘ rfl h_m_le_theta h_kappa_prop_2 h_one_le_t_pow_2 hN₁ hq'
  have h_pi_form_bound : tiling_type ^ pi_form_sum ≤ sc.T := by
    simp only [tiling_type]
    rcases max_choice (Real.log q) (Θ ^ (2 * C + 2 + extend_graph_with_multiplicities)) with h | h <;> rw [h]
    · exact h_valuation_pow_eq pi_form_sum term_ewtqht
    · rw [← pow_mul]; exact (pow_le_sc _ c h_sum_le_c).trans h_scaled_bound_le_threshold
  have h_m_k_bound : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (m : ℝ) + k = r := by exact_mod_cast h_intro_var_31
    have h2 : Θ + 4 ≤ Θ ^ 2 := by
      have h4 : Θ * 100 ≤ Θ * Θ := mul_le_mul_of_nonneg_left hΘ h_cast_nonneg_4.le
      rw [sq]; linarith
    have h3 := pow_eq_tau 2 (by omega)
    linarith
  have hnm : (Fintype.card ((Unit × Fin κ) × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Fintype.card ((Unit × Fin κ) × Fin (m + 1)) : ℝ) = κ * (m + 1) := by simp
    rw [h1]; exact h_root_card_bound.trans (pow_eq_tau _ h_final_bound_2)
  have h_log_q_le_max : Real.log q ≤ tiling_type := le_max_left _ _
  have hR₁ : Fintype.card (Unit × Fin κ) * R ≤ κ * R := by simp
  haveI : Nonempty (Unit × Fin κ) := ⟨((), ⟨0, h_kappa_ge_one⟩)⟩
  have hcell : ∀ α : pairing_pattern_structure.index_type_sieve_approximation_main_theorems Unit κ m, ∃ z : structure_with_cell_distance_bound w sc N₁ (pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g i₀ kl uniform_zero_bound (α.1.2, α.2)),
      z.toapproximation_data_field_sieve_construction = (convexity_majorization_property ((), α.2)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction ∧ zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main z := fun α =>
    zmod_equidistribution_main.exists_zeta_with_given_properties h_omega_tends_zero nonvanishing_log_witness (convexity_majorization_property ((), α.2))
  choose ζ hζ using hcell
  have exists_good_approximation := normalization_structure.main_construction_approximation (w := w) h_omega_tends_zero (Φ := Unit × Fin κ) (m := m) (k := k) (q := q) (q' := q')
    (a := fun _ => weighted_indicator_sum_sieve_approximation_2 g f) (fun _ => J.iterative_join) (fun _ => J.le_one) (fun _ => J) h_m_k_bound hnm hQ nonvanishing_log_representation h_ineq_bound_3 h_open_condition h_varpi_le_sc
    (R' := R) (R₁ := κ * R) hR hR₁
  let Y : option_int_type → approximation_data_field_sieve_construction w (pairing_pattern_structure.index_type_sieve_approximation_main_theorems Unit κ m → ZMod q) := fun v =>
    sieve_equidistribution.scaled_zmod_module (Q := fun _ : pairing_pattern_structure.index_type_sieve_approximation_main_theorems Unit κ m => q) (optional_nnreal_val k v) fun _ => J
  have h_coeff_filter : ∀ i : Fin 3, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i))
      (sieve_equidistribution.indicator_map (fun _ : pairing_pattern_structure.index_type_sieve_approximation_main_theorems Unit κ m => q') (example_values i) (ρ (example_values i) : ℝ≥0) (Y (example_values i))))
      ((κ * R : ℕ) / ϖ) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
    intro i
    rw [hρ]
    refine exists_good_approximation.2 (example_values i) ?_
    intro u hu
    fin_cases i <;> simp [example_values] at hu <;> subst hu <;> norm_num
  have coeff_hypothesis := hE w sc g parameter_constraints_main h_scale_mono h_scale_param_ineq h_monotone he h_omega_tends_zero ε tiling_type m κ hε0 epsilon_minus_one_mem hη rfl hm hmn m_le_bound h_kappa_le h_obtained_5
    log_y_bound_2 h_hundred_le h_extend_le_bound h_pi_form_bound ϖ i₀ kl uniform_zero_bound hi₀ h_archimedean_val hϖ rfl kl_eq_ceil Unit q q' Y ρ subordinate_pair rho_le_bound_2 approximation_bound_4 h_log_q_le_max h_card_bound_21
    (κ * R) (zmod_equidistribution_main.sieve_decay_power sc 5) h_coeff_filter N₁ q_prime_witness counting_bound ζ (fun α => (hζ α).2)
  have hpc : (5 * m : ℝ≥0) + pairing_pattern_structure.triple_weighted_sum_sieve_approximation_main_theorems (optional_nnreal_val k) = ((5 * r - k : ℕ) : ℝ≥0) := by
    have h5 : 5 * r - k = 5 * m + 4 * k := by omega
    rw [h5]
    simp [pairing_pattern_structure.triple_weighted_sum_sieve_approximation_main_theorems, Fin.sum_univ_three, example_values, mk_renaming_perm, optional_nnreal_val]
  have hζ1 : ∀ α, (ζ α).toapproximation_data_field_sieve_construction = (convexity_majorization_property ((), α.2)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := fun α => (hζ α).1
  simp only [hρ, hζ1] at coeff_hypothesis
  have h1 := matrix_word_data.le_approximate_triangle coeff_hypothesis exists_good_approximation.1
  rw [hpc] at h1
  have h2 := sum_reindexing_and_lifting.lifting_bound_to_fin_kappa (construct_from_J m k J q' ϖ R) (fun β => (convexity_majorization_property β).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) _ _ h1
  have h3 := normalization_structure.action_leq_bound zmod_shift_add _ _ h_kappa_ge_one h2
  refine matrix_word_data.le_monotone_in_delta h3 ?_
  exact cardinality_sqrt_bound.sum_integral_inequality (C := C) rfl obtain_result_6 hΘ h_scaled_bound_le_threshold rfl h_m_le_theta h_kappa_ge_one

end spectral_character_approximation.normalization_structure.cone_construction_equidistribution

end
