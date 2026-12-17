module
public import Proofs.weight_profile_sieve
public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof
public import Proofs.sieve_threshold_existence_2
public import Proofs.parameter_threshold_bounds
public import Proofs.existence_bound_framework
public import Proofs.power_monotonicity_bounds
public import Proofs.existence_framework
public import Proofs.inequality_monotone_ext
public import Proofs.step_function_bounds_2
public import Proofs.equiv_sieve_transfer
public import Proofs.major_minor_arc_lift
public import Proofs.weight_decomposition
public import Proofs.existence_thresholds
public import Proofs.sieve_solution_extension
public import Proofs.entropy_threshold_bounds
public import Proofs.predicate_monotonicity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates.threshold_construction_bounds

open Classical

set_option maxHeartbeats 800000 in
theorem existence_of_structured_object_with_bounds (hH : uniform_nonempty_property) (hT : spectral_character_approximation.pairing_pattern_structure.main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce →
    ∀ cp : ℝ, 0 < cp → ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℝ, 0 ≤ A → ∃ c : ℕ,
    ∀ (c' : ℕ) (galois_orbit_finiteness_2 A₁ β B x η : ℝ) (n m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      (f : Λ → ℤ → ℕ) (e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' : ℕ) (hp_decomp h_witness_76 subgroup_exists real_param : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context)
      (h E ρ o ε U δ : ℝ),
    c ≤ c' → sieve_bootstrap_existence.sieve_certificate_structure ce c' B x sc h → sc.n = n → 0 < β → β ≤ 1 / 500 → parameter_conditions η f → major_minor_arc_condition cp m η f →
    (∀ ℓ k, f ℓ k ≤ m) → e₀ ≤ side → 0 ≤ E → 0 ≤ ε → 0 ≤ δ → 0 ≤ o →
    main_parametric_constraints C galois_orbit_finiteness_2 A A₁ cp c x η n m ⌊cp * m / 2⌋₊ (Fintype.card Λ) side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N''
      ⌊Real.log (x ^ (-A₁)) / η⌋ hp_decomp h_witness_76 subgroup_exists real_param sc.T h sc.Y E ρ o ε U δ →
    existence_of_struct_with_lwe_rounding_property w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ S : weight_structure_sieve_construction_estimates w sc h η β ⌊cp * m / 2⌋₊ (constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin (N₀ * κ * N' * N'')) (2 ^ eq₂) (2 ^ e₃)
        (composed_weight_profile f) ⌊Real.log (x ^ (-A₁)) / η⌋
        (h * total_weight_sum η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f * (eq₂ * Real.log 2) +
          galois_orbit_finiteness_2 * h * Fintype.card (extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) * (E + n ^ 2))
        (x * Real.sqrt (Fintype.card (extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
        (sc.T ^ (-(13 / 20 : ℝ)))
        (Real.sqrt (galois_orbit_finiteness_2 * ⌊cp * m / 2⌋₊ * Fintype.card (extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
        (3 * sc.n * Real.log sc.Y) (U / 2) (galois_orbit_finiteness_2 * δ + x ^ (-(A₁ / 3))) (x ^ (-(A₁ / 3)))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
      ∃ ζ : ∀ α : extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''), structure_with_cell_distance_bound w sc (2 ^ eq₂) ((composed_weight_profile f α).iterative_join h η),
        (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) ∧
        corner_distance_structure S.y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)
          ((galois_orbit_finiteness_2 * ε + x ^ (-(A₁ / 3))) * Real.sqrt (Fintype.card (extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')))) := by
  obtain ⟨param_zero, hK⟩ := main_existence_theorem_main_existence_framework_2_3 hH
  obtain ⟨term_coxbla, hU⟩ := main_existence_bound_main_existence_framework_2 hH hT
  obtain ⟨h_composition, hS⟩ := main_composition_existence_main_existence_framework_2 hH
  obtain ⟨h_main_exists, hM⟩ := main_existence_with_parameters_main_existence_framework_2 hH
  refine ⟨max (max param_zero term_coxbla) (max h_composition h_main_exists), fun ce hce cp hcp => ?_⟩
  obtain ⟨C₁, hC₁, hK⟩ := hK ce (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hce) cp hcp
  obtain ⟨C₂, hC₂, hU⟩ := hU ce (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hce)
  obtain ⟨C₃, nd_coeff_result, hS⟩ := hS ce (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce)
  obtain ⟨C₄, h_transfer_bound, hM⟩ := hM ce (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce)
  refine ⟨max (max C₁ C₂) (max C₃ C₄), le_trans hC₁ ((le_max_left _ _).trans (le_max_left _ _)), fun A hA => ?_⟩
  obtain ⟨c₁, hK⟩ := hK (max (max C₁ C₂) (max C₃ C₄)) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨c₂, hU⟩ := hU (max (max C₁ C₂) (max C₃ C₄)) ((le_max_right _ _).trans (le_max_left _ _)) A hA
  obtain ⟨c₃, hS⟩ := hS (max (max C₁ C₂) (max C₃ C₄)) ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨c₄, hM⟩ := hM (max (max C₁ C₂) (max C₃ C₄)) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro c' galois_orbit_finiteness_2 A₁ β B x η n m Λ _ _ _ f e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' hp_decomp h_witness_76 subgroup_exists real_param w sc h E ρ o ε U δ
    hc' graded_ring_inst hn hβ one_le_exp_beta intro_hypothesis_6 exponential_growth_cond hfm he₀ hE hε hδ ho hN term_kgdqez
  subst hn
  have spectrum_map_comp : (1 : ℝ) ≤ max (max C₁ C₂) (max C₃ C₄) := le_trans hC₁ ((le_max_left _ _).trans (le_max_left _ _))
  have valuation_compat_3 : (0 : ℝ) ≤ max (max C₁ C₂) (max C₃ C₄) := by linarith
  have hx1 : 1 ≤ x := hN.h_x_at_least_one
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := hN.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := by linarith
  have norm_le_one_2 : (1 : ℝ) ≤ h := hN.t_pow_le_h
  have h_cc_nonzero : 0 < η := hN.param_constraints_threshold.coeff_at_shifted_index
  have eta_le_one : η ≤ 1 / 10000 := hN.param_constraints_threshold.eta_le_s_neg_three
  have h_u_exists : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have linear_le_tower : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_case : (0 : ℝ) ≤ (max (max c₁ c₂) (max c₃ c₄) : ℕ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_u_exists
  have h_sum_bound_3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := Real.rpow_nonneg valuation_subring_integral _
  have sieve_certificate_result : sieve_bootstrap_existence.sieve_certificate_structure ce (max (max c₁ c₂) (max c₃ c₄)) B x sc h := spectral_character_approximation.main_sieve_estimate.grid_index_bounds.predicate_monotone_in_c_grid_index_bounds hx1 hc' graded_ring_inst
  have hr1 : 1 ≤ ⌊cp * m / 2⌋₊ := hN.r_lower_bound_2
  have hrm : ⌊cp * m / 2⌋₊ < m := hN.rank_bound_by_U
  have hmn : m ≤ sc.n := hN.m_leq_D_n
  have mul_ineq : exponential_growth_condition η m (fun α : constrained_pair_type m ⌊cp * m / 2⌋₊ Λ => shifted_function_by_pair f α) := lifted_family_satisfies_condition exponential_growth_cond hfm
  have intermediate_field_ratio : m ≤ ((Fin.last m : Fin (m + 1)) : ℕ) + ⌊cp * m / 2⌋₊ := by simp
  haveI h_k_ne_zero : Nonempty (constrained_pair_type m ⌊cp * m / 2⌋₊ Λ) := ⟨⟨(Classical.arbitrary Λ, Fin.last m), intermediate_field_ratio⟩⟩
  have hN₀ : 1 ≤ N₀ := hN.cone_pos
  have gz_nonzero : Nonempty (constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) := by
    obtain ⟨k⟩ := h_k_ne_zero
    exact ⟨(k, ⟨0, hN₀⟩)⟩
  obtain ⟨S₁⟩ := hK (max (max c₁ c₂) (max c₃ c₄)) ((le_max_left _ _).trans (le_max_left _ _)) hp_decomp B x w sc h η
    sc.n m ⌊cp * m / 2⌋₊ Λ f e₀ side N₀ κ E ρ o ε U δ sieve_certificate_result hx1 rfl
    (construction_threshold_construction_bounds hN.param_constraints_threshold rfl le_rfl (by simp [Fintype.card_prod]))
    (by have := hN.clog; have : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _; linarith)
    hN.equiv_mul_right_x hrm hmn intro_hypothesis_6 hfm hN.n_at_least_eight hN.lattice_norm_exp_bound he₀ hN.h_log_bound_17 hN.term_yilrfv hN.eta_bound_3 hE hN.recursive_polynomial_evaluation_main_implication_chain_2 hN.h_degree_bound_25 hε hN.epsilon_upper_bound_one_over_hundred
    ho hN.bound_20beta_times_pow hδ hN.U_at_least_100 hN.upper_monotone_in_level term_kgdqez
  have h_card_product_5 : Fintype.card ((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) = Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ := by
    rw [Fintype.card_prod, Fintype.card_prod, card_formula_main_existence_framework_2 m _ Λ hrm, Fintype.card_fin, Fintype.card_fin]
  have card_sum_bound_3 : (Fintype.card ((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) : ℝ) = Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ := by
    rw [h_card_product_5]; push_cast; ring
  have hX₁ : 0 ≤ X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε := by
    unfold X₁
    have h1 : 0 ≤ ε * (sc.n : ℝ) * ((side : ℝ) * Real.log 2) ^ 2 := by
      have := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) sc.n); positivity
    exact mul_nonneg (mul_nonneg valuation_compat_3 (by positivity)) (by nlinarith [sq_nonneg (sc.n : ℝ)])
  have h_vanishing_implies := sum_weight_bound_main_existence_framework_2 (fun α : (constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ => grid_function_type.exists_J_prime_halved (shifted_function_by_pair f α.1.1))
    (fun α j k => indicator_grid_entry_le_one _ j k) h_cc_nonzero eta_le_one m
  have h_sum_nonneg_9 : 0 ≤ ∑ α : (constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ, grid_function_type.wt (grid_function_type.exists_J_prime_halved (shifted_function_by_pair f α.1.1)) η m 0 (log_threshold_exponent η) :=
    Finset.sum_nonneg fun α _ => weight_nonneg_counting_estimate_sieve _ h_cc_nonzero.le _ _ _
  have h_one_le_norm : (1 : ℝ) ≤ hp_decomp := by linarith [hN.param_constraints_threshold.ge]
  have h_cast_left : (1 : ℝ) ≤ ((N₀ * κ : ℕ) : ℝ) := le_trans (one_le_pow₀ h_one_le_norm) hN.n_at_least_eight
  have h_valuation_bound_6 : exponential_growth_condition η m (fun α : (constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ => shifted_function_by_pair f α.1.1) := by
    unfold exponential_growth_condition at mul_ineq ⊢
    exact ⟨fun α k => mul_ineq.1 α.1.1 k, fun α k => mul_ineq.2 α.1.1 k⟩
  have log_two_nonneg : (0 : ℝ) ≤ side * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) linear_le_tower
  obtain ⟨S₂⟩ := hU (max (max c₁ c₂) (max c₃ c₄)) ((le_max_right _ _).trans (le_max_left _ _)) h_witness_76 B x w sc h η m ⌊cp * m / 2⌋₊ (constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) κ
    (fun α => shifted_function_by_pair f α.1.1) (x ^ (-A₁)) side eq' e₁ _ _ _ _ _ _ (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)
    sieve_certificate_result hx1 (construction_threshold_construction_bounds hN.param_constraint_bound rfl le_rfl h_card_product_5.le) hN.clog hN.c_le_bound_2 hr1 hrm.le (by exact_mod_cast hmn)
    h_valuation_bound_6 gz_nonzero (Real.rpow_pos_of_pos (by linarith) _) hN.x_power_bound hN.x_lower_bound hN.kappa_threshold
    hN.side_eq hN.param_constraint_2 hN.log_two_bound_4 hN.param_constraint_4 hN.e1_2 hN.param_constraint hN.h_y_n_bound
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h_one_le_norm valuation_compat_3) h_cast_left) hN.R₁
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_sum_nonneg_9) log_two_nonneg)
      (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hX₁))
    (by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_vanishing_implies (by linarith : (0 : ℝ) ≤ h)) log_two_nonneg
      have h2 := hN.D₁
      rw [card_sum_bound_3] at h1 ⊢
      linarith)
    hX₁ le_rfl
    (by unfold sqrt_N0_kappa_times_o_plus_T_pow; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) ho) (Real.rpow_nonneg valuation_subring_integral _))
    hN.sqrt_kappa_bound (add_nonneg (mul_nonneg valuation_compat_3 hε) h_sum_bound_3) hN.epsilon_constraint (add_nonneg (mul_nonneg valuation_compat_3 hδ) h_sum_bound_3) hN.log_gap_lower_bound
    (by linarith [hN.upper_monotone_in_level]) S₁
  have o_is_pow_two : 0 ≤ sqrt_N0_kappa_times_o_plus_T_pow N₀ κ sc.T o := by
    unfold sqrt_N0_kappa_times_o_plus_T_pow; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) ho) (Real.rpow_nonneg valuation_subring_integral _)
  have hκ : 0 < κ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero, Nat.cast_zero] at h_cast_left; linarith
  have sigma_nonzero : Nonempty ((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) := by
    obtain ⟨g⟩ := gz_nonzero
    exact ⟨(g, ⟨0, hκ⟩)⟩
  have h_nonneg_40 : (0 : ℝ) ≤ h_witness_76 := by linarith [hN.param_constraint_bound.ge]
  have h_card_eq_3 : Fintype.card (((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1)) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * (⌊cp * m / 2⌋₊ + 1) := by
    rw [Fintype.card_prod, h_card_product_5, Fintype.card_fin]
  have card_ge_two : (Fintype.card (((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * (⌊cp * m / 2⌋₊ + 1) := by
    rw [h_card_eq_3]; push_cast; ring
  have h_circle_avg := sum_weight_bound_main_existence_framework_2 (fun α : ((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1) => piecewise_linear_weight_sieve_construction_estimates ⌊cp * m / 2⌋₊ (shifted_function_by_pair f α.1.1.1) α.2)
    (fun α j k => (support_finite_window_r hr1 (mul_ineq.1 α.1.1.1) (support_bounded_by_log2_over_eta h_cc_nonzero mul_ineq α.1.1.1) α.2).2.1 j k) h_cc_nonzero eta_le_one m
  have h_sum_nonneg_4 : 0 ≤ ∑ α : ((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1),
      grid_function_type.wt (piecewise_linear_weight_sieve_construction_estimates ⌊cp * m / 2⌋₊ (shifted_function_by_pair f α.1.1.1) α.2) η m 0 (log_threshold_exponent η) :=
    Finset.sum_nonneg fun α _ => weight_nonneg_counting_estimate_sieve _ h_cc_nonzero.le _ _ _
  have h_n_plus_one_x_lt_one : 0 ≤ C_times_X_plus_n2 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) := by unfold C_times_X_plus_n2; exact mul_nonneg valuation_compat_3 (by positivity)
  have heq : (0 : ℝ) ≤ eq' * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) linear_le_tower
  have hc_le_n : (0 : ℝ) ≤ (max (max C₁ C₂) (max C₃ C₄)) * sc.n := mul_nonneg valuation_compat_3 (Nat.cast_nonneg _)
  obtain ⟨S₃⟩ := hS (max (max c₁ c₂) (max c₃ c₄)) ((le_max_left _ _).trans (le_max_right _ _)) subgroup_exists B x w sc h η m ⌊cp * m / 2⌋₊ ((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ)
    (fun α => shifted_function_by_pair f α.1.1) N' eq' e₁ e₁' eq₂ e₃ _ _ _ _ _ _ _ _ _ _ _ (C_times_X_plus_n2 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε))
    sieve_certificate_result hx1 (construction_threshold_construction_bounds hN.threshold_bound_3 rfl le_rfl h_card_eq_3.le) hN.clog hN.log_growth_bound hr1 (by exact_mod_cast hmn)
    (by exact_mod_cast hrm.le.trans hmn) h_valuation_bound_6 sigma_nonzero hN.k_nonpositive hN.exp_decay_bound hN.pow_bound_4 hN.N'_le
    hN.power_bound_inequality_2 hN.power_bound_15 hN.h_pow_bound_32 hN.param_constraint_3 hN.parametric_constraint_2 hN.sieve_weight_bound_2 hN.eq_le_eq_add_n hN.log_two_le_bound hN.eta_bound_5
    (Real.one_le_rpow (by linarith [hN.param_constraint_bound.ge]) valuation_compat_3) hN.R₂
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_sum_nonneg_4) heq)
      (mul_nonneg (mul_nonneg (mul_nonneg valuation_compat_3 (by linarith)) (Nat.cast_nonneg _)) (add_nonneg hX₁ (by positivity))))
    (by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hN.D₂
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_circle_avg (by linarith : (0 : ℝ) ≤ h)) heq
      rw [card_ge_two] at h1 ⊢
      unfold C_times_X_plus_n2
      linarith)
    h_n_plus_one_x_lt_one (le_of_eq (by unfold C_times_X_plus_n2; ring))
    (add_nonneg (mul_nonneg (mul_nonneg valuation_compat_3 (by positivity)) o_is_pow_two) (Real.rpow_nonneg valuation_subring_integral _)) hN.combined_bound
    (add_nonneg (add_nonneg (mul_nonneg valuation_compat_3 (add_nonneg (mul_nonneg valuation_compat_3 hε) h_sum_bound_3))
      (mul_nonneg (mul_nonneg valuation_compat_3 (by positivity)) o_is_pow_two)) (Real.rpow_nonneg h_nonneg_40 _)) hN.weighted_degree_bound_valuation_degree_coefficient_bounds hN.parametric_constraint_5
    (add_nonneg (add_nonneg (mul_nonneg valuation_compat_3 (add_nonneg (mul_nonneg valuation_compat_3 hδ) h_sum_bound_3))
      (mul_nonneg (mul_nonneg valuation_compat_3 (by positivity)) o_is_pow_two)) (Real.rpow_nonneg h_nonneg_40 _))
    (by linarith [hN.parametric_bound_2]) (by linarith [hN.upper_monotone_in_level])
    (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg valuation_compat_3 (by positivity)) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg valuation_compat_3 (by positivity)) o_is_pow_two)) h_sum_bound_3)
    (div_nonneg valuation_compat_3 valuation_subring_integral) (by norm_num) (by linarith [hN.t_upper_bound_2]) S₂
  have h_one_le_w : (1 : ℝ) ≤ subgroup_exists := by linarith [hN.threshold_bound_3.ge]
  have h_natural_bound : (1 : ℝ) ≤ N' := le_trans (Real.one_le_rpow h_one_le_w (by positivity)) hN.pow_bound_4
  have nat_between_bounds : 0 < N' := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.cast_zero] at h_natural_bound; linarith
  have h_nonempty_2 : Nonempty (((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') := by
    obtain ⟨g⟩ := sigma_nonzero
    exact ⟨(g, ⟨0, nat_between_bounds⟩)⟩
  have h_fintype_card_eq : Fintype.card ((((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1) := by
    rw [Fintype.card_prod, Fintype.card_prod, h_card_product_5, Fintype.card_fin, Fintype.card_fin]
  have h_card_sum_4 : (Fintype.card ((((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1) := by
    rw [h_fintype_card_eq]; push_cast; ring
  have base_sieve_def_2 := sum_weight_bound_main_existence_framework_2 (fun α : (((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1) =>
      subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates ⌊cp * m / 2⌋₊ (shifted_function_by_pair f α.1.1.1.1) α.2) (1 / 2))
    (fun α j k => le_trans tsub_le_self
      ((support_finite_window_r hr1 (mul_ineq.1 α.1.1.1.1) (support_bounded_by_log2_over_eta h_cc_nonzero mul_ineq α.1.1.1.1) α.2).2.1 j k)) h_cc_nonzero eta_le_one m
  have h_sum_nonneg_14 : 0 ≤ ∑ α : (((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1),
      grid_function_type.wt (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates ⌊cp * m / 2⌋₊ (shifted_function_by_pair f α.1.1.1.1) α.2) (1 / 2)) η m 0 (log_threshold_exponent η) :=
    Finset.sum_nonneg fun α _ => weight_nonneg_counting_estimate_sieve _ h_cc_nonzero.le _ _ _
  have order_top_nonneg : 0 ≤ C_times_X_plus_n2 (max (max C₁ C₂) (max C₃ C₄)) sc.n (C_times_X_plus_n2 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
    unfold C_times_X_plus_n2 at h_n_plus_one_x_lt_one ⊢; exact mul_nonneg valuation_compat_3 (add_nonneg h_n_plus_one_x_lt_one (by positivity))
  have h_log_nonneg_29 : (0 : ℝ) ≤ eq₂ * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) linear_le_tower
  have exponential_growth : exponential_growth_condition η m (fun α : (((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') => shifted_function_by_pair f α.1.1.1) := by
    unfold exponential_growth_condition at mul_ineq ⊢
    exact ⟨fun α k => mul_ineq.1 α.1.1.1 k, fun α k => mul_ineq.2 α.1.1.1 k⟩
  have valuation_descend : h * (∑ α : (((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1),
        grid_function_type.wt (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates ⌊cp * m / 2⌋₊ (shifted_function_by_pair f α.1.1.1.1) α.2) (1 / 2)) η m 0 (log_threshold_exponent η)) * (eq₂ * Real.log 2) +
      (max (max C₁ C₂) (max C₃ C₄)) * h * Fintype.card ((((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) * (C_times_X_plus_n2 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) + sc.n ^ 2) ≤
      h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * m * (eq₂ * Real.log 2) +
        h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * C_times_X_plus_n2 (max (max C₁ C₂) (max C₃ C₄)) sc.n (C_times_X_plus_n2 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left base_sieve_def_2 (by linarith : (0 : ℝ) ≤ h)) h_log_nonneg_29
    rw [h_card_sum_4] at h1 ⊢
    have h2 : (max (max C₁ C₂) (max C₃ C₄)) * h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) *
        (C_times_X_plus_n2 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) + sc.n ^ 2) =
        h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * C_times_X_plus_n2 (max (max C₁ C₂) (max C₃ C₄)) sc.n (C_times_X_plus_n2 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
      conv_rhs => rw [C_times_X_plus_n2]
      ring
    linarith
  obtain ⟨S₄, ζ, hζ, box_extension_bound⟩ := hM (max (max c₁ c₂) (max c₃ c₄)) ((le_max_right _ _).trans (le_max_right _ _)) real_param B x w sc h η β m ⌊cp * m / 2⌋₊
    (((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') (fun α => shifted_function_by_pair f α.1.1.1) N'' eq₂ e₃ _ _ _ _ _ _ _ _ _ _ _ (C_times_X_plus_n2 (max (max C₁ C₂) (max C₃ C₄)) sc.n (C_times_X_plus_n2 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)))
    sieve_certificate_result hx1 (construction_threshold_construction_bounds hN.threshold_bound_7 rfl le_rfl h_fintype_card_eq.le) hN.clog hβ one_le_exp_beta hr1 hrm.le (by exact_mod_cast hmn)
    exponential_growth (fun α k hk => lifted_family_lower_bound hcp h_cc_nonzero eta_le_one hβ one_le_exp_beta exponential_growth_cond α.1.1.1 k hk) h_nonempty_2 hN.k_nonpositive hN.exp_bound_6
    hN.pow_t_leq_pow_e hN.h_size_bound_8 hN.log_two_bound
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h_one_le_w valuation_compat_3) h_natural_bound) hN.R₃
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_sum_nonneg_14) h_log_nonneg_29)
      (mul_nonneg (mul_nonneg (mul_nonneg valuation_compat_3 (by linarith)) (Nat.cast_nonneg _)) (add_nonneg h_n_plus_one_x_lt_one (by positivity))))
    (le_trans valuation_descend hN.D₃) order_top_nonneg (le_of_eq (by unfold C_times_X_plus_n2; ring))
    hN.h_param_constraint_2 hN.h_npp_le_t
    (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [valuation_descend]) (by norm_num))
      (Nat.cast_nonneg _)) hN.parametric_constraint)
    (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg valuation_compat_3 (by positivity)) o_is_pow_two) (Real.rpow_nonneg valuation_subring_integral _)) (mul_nonneg (by norm_num) (Real.rpow_nonneg valuation_subring_integral _))))
    hN.sqrt_bound_9 (mul_nonneg valuation_compat_3 (add_nonneg (add_nonneg (add_nonneg (mul_nonneg valuation_compat_3 (add_nonneg (mul_nonneg valuation_compat_3 hε) h_sum_bound_3)) (mul_nonneg (mul_nonneg valuation_compat_3 (by positivity)) o_is_pow_two)) (Real.rpow_nonneg h_nonneg_40 _)) h_sum_bound_3)) hN.c_times_t_le_one (mul_nonneg valuation_compat_3 (add_nonneg (add_nonneg (add_nonneg (mul_nonneg valuation_compat_3 (add_nonneg (mul_nonneg valuation_compat_3 hδ) h_sum_bound_3)) (mul_nonneg (mul_nonneg valuation_compat_3 (by positivity)) o_is_pow_two)) (Real.rpow_nonneg h_nonneg_40 _)) h_sum_bound_3))
    (by linarith [hN.u_upper_bound]) (by linarith [hN.upper_monotone_in_level])
    (mul_nonneg valuation_compat_3 (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg valuation_compat_3 (by positivity)) (Real.sqrt_nonneg _)) (mul_nonneg (mul_nonneg valuation_compat_3 (by positivity)) o_is_pow_two)) h_sum_bound_3) (div_nonneg valuation_compat_3 valuation_subring_integral)) h_sum_bound_3))
    (mul_nonneg (mul_nonneg valuation_compat_3 (Nat.cast_nonneg _)) (div_nonneg valuation_compat_3 valuation_subring_integral))
    (mul_nonneg (mul_nonneg valuation_compat_3 (Nat.cast_nonneg _)) (by positivity)) hN.parametric_bound S₃
  let lift_upper_half_plane : Fin (N₀ * κ * N' * N'') ≃ ((Fin N₀ × Fin κ) × Fin N') × Fin N'' :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (finProdFinEquiv.symm.trans
      (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))) (Equiv.refl _))
  let e' : constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin (N₀ * κ * N' * N'') ≃ (((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'' :=
    (Equiv.prodCongr (Equiv.refl _) lift_upper_half_plane).trans ((Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
        (Equiv.prodCongr (Equiv.prodAssoc _ _ _).symm (Equiv.refl _))) (Equiv.refl _)))
  let nonvanishing_product_lambda_action_and_filtration : extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'') ≃ ((((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1) := Equiv.prodCongr e' (Equiv.refl _)
  have card_le_four_x : (Fintype.card (((((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card (extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) := by rw [Fintype.card_congr nonvanishing_product_lambda_action_and_filtration]
  have h_coeff_sum_bound : (∑ α : ((((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1),
      grid_function_type.wt (capped_linear_profile ⌊cp * m / 2⌋₊ (shifted_function_by_pair f α.1.1.1.1.1) α.2) η ⌊cp * m / 2⌋₊ 0 ⌈Real.log 1.9 / η⌉) =
      total_weight_sum η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f := by
    unfold total_weight_sum
    exact (Fintype.sum_equiv nonvanishing_product_lambda_action_and_filtration _ _ fun α => rfl).symm
  have hc0 : (0 : ℝ) ≤ Fintype.card (extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ (⌊cp * m / 2⌋₊ : ℝ) + 1 := by positivity
  letI : DecidableEq ((((constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') := instDecidableEqProd
  obtain ⟨I', hI'⟩ := structure_equiv_transfer e' S₄
  obtain ⟨I'', h_index_monotone⟩ := inequality_system_monotone_extension I'
    (D' := h * total_weight_sum η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f * (eq₂ * Real.log 2) +
      galois_orbit_finiteness_2 * h * Fintype.card (extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) * (E + sc.n ^ 2))
    (U' := U / 2)
    (R' := x * Real.sqrt (Fintype.card (extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
    (ν' := Real.sqrt (galois_orbit_finiteness_2 * ⌊cp * m / 2⌋₊ * Fintype.card (extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
    (by
      rw [h_coeff_sum_bound, card_le_four_x]
      have := mul_le_mul_of_nonneg_left hN.height_bound_5
        (mul_nonneg (by linarith : (0 : ℝ) ≤ h) hc0)
      linarith)
    (by
      rw [card_le_four_x, Real.sqrt_mul hr0]
      have := mul_le_mul_of_nonneg_right hN.sqrt_log_bound (Real.sqrt_nonneg (Fintype.card (extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ))
      linarith)
    hN.h_sqrt_bound_3
    (by
      rw [card_le_four_x, show (max (max C₁ C₂) (max C₃ C₄)) * Real.sqrt ((⌊cp * m / 2⌋₊ + 1) * (Fintype.card (extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ)) =
        Real.sqrt ((max (max C₁ C₂) (max C₃ C₄)) ^ 2 * ((⌊cp * m / 2⌋₊ + 1) * (Fintype.card (extended_index_type_sieve_construction_estimates m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ))) by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq valuation_compat_3]]
      apply Real.sqrt_le_sqrt
      have := mul_le_mul_of_nonneg_right hN.sieve_degree_constraint hc0
      linarith)
    (by linarith [hN.h_ineq]) hN.h_convexity_bound hN.cubic_r3_bound hN.h_param_bound_9 hN.parametric_constraint_3
  refine ⟨I'', fun α => ζ (e' α.1, α.2), fun α => hζ _, ?_⟩
  rw [h_index_monotone]
  have h_n_ge_four := hI' ζ _ box_extension_bound
  refine fun X hX => (h_n_ge_four X hX).trans ?_
  rw [card_le_four_x]
  exact mul_le_mul_of_nonneg_right hN.parametric_constraint_4 (Real.sqrt_nonneg _)

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework
