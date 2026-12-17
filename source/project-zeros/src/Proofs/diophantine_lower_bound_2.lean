module

public import Proofs.filtration_measure_construction
public import Proofs.sieve_construction_bounds_2
public import Proofs.weighted_sum_norm_bound
public import Proofs.list_decoding_error

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_lower_bound_estimate_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ δ : ℝ,
    (∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r δ (E.weighted_step_function F.v) →
      F.γ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.S.b F.top_element_construction_elements_and_measures (E.S.base_point (E.weighted_sum_motive F.σ F.r F.X.select_vector))) →
    ∀ (m m' r q : ℕ) [NeZero q] (σ α : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (v : weight_function_type L) (X : product_finite_type → vec_mod_q E.w.D q),
      1 ≤ m → m ≤ m' → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n → i < E.alg_closure_zmod_p_unitary_approximation_setup →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j, r ≤ j → α j = 0) → (∀ j, α j ≤ σ j) →
      (∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.exponential_threshold_diophantine_approximation_main_10 i)) →
      E.parameter_size_constraints_complexity_degree_bounds m (E.weighted_step_function v) q → E.closeness_condition m r δ (E.weighted_step_function v) → E.good_norm_condition m r q →
      (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → uniform_random_variable X →
      E.eta_times_n1_minus_one * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.sieve_map_definition (E.weighted_step_function v) q X) (E.S.base_point (E.weighted_sum_motive σ r X)) := by
  intro k
  obtain ⟨cS, hS⟩ := sieve_construction_2.main_sieve_construction_sieve_construction (L := L)
  obtain ⟨mixed_convex_flow, hM⟩ := weighted_sum_norm_and_distance_bounds.approximation_error_decay (L := L) k
  refine ⟨max (max cS mixed_convex_flow) 1, fun E hE δ hF m m' r q _ σ α τ i v X hm1 hmm' h_intro_32 h_m_le_z_2 h_bound_83 hi sigma_a_def h_sigma_le h_sigma_cond alpha_vanishes_2 h_alpha_bound
    alpha_shift_formula unit_factorization_2 val_approximation h_domain h_upsilon_sq_bound hX => ?_⟩
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have h_extra_27 := E.beta_T_bounds.1.2
  have one_le_exp_beta : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ analytic_approx) h_extra_27.2.2.1
  have beta_ne_zero : (0 : ℝ) ≤ E.g.β := le_trans zero_le_one one_le_exp_beta
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  ·
    have h0 : E.weighted_sum_motive σ 0 X = 0 := by simp [main_structure_spectral_character_approximation.weighted_sum_motive]
    rw [h0, Finset.sum_range_zero, mul_zero, zero_sub]
    simp only [dense_embedding_data.base_point, dense_embedding_data.b, theory_with_continuous_lub.zero_equals_origin, theory_with_continuous_lub.b_at_origin_is_zero]
    have : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg beta_ne_zero (inv_nonneg.mpr (pow_nonneg h_z_nonneg.le k))
    linarith
  obtain ⟨S, hP, ratio_eq_first_third, hr, h_mem_omega_2, h_aeval_zero_3, h_poly_coeff_nonneg, h_alg_map_injective_2, coeff_tsum_eq, hAU, h_sum_def_2, h_mem_omega, hUle, h_u_at_least_100, term_zkocte, htop, h_omega_le⟩ :=
    hS E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m m' r q hm1 hmm' hr1 h_intro_32 h_m_le_z_2 h_bound_83
      unit_factorization_2.2.2.2.2 h_domain h_upsilon_sq_bound
  obtain ⟨Lt, h_exp_growth⟩ := list_decoding_error_bound.list_decoding_error_bound_2 S h_mem_omega_2 X hX
  let F : E.filtration_data_diophantine_approximation_main_10 :=
    { m := m, m' := m', r := r, σ := σ, α := α, τ := τ, i := i, v := v, S := S, X := Lt, m_ge_one := hm1,
      m_leq_D_n := hmm', r_le := h_intro_32, m_le_z_2 := h_m_le_z_2, m_le_sc_n := h_bound_83, relfinrank_bounded_by_prime := hi, sigma_antitone := sigma_a_def, filtration_bound := h_sigma_le,
      flow_inv_invariant := h_sigma_cond, alpha_vanishes := alpha_vanishes_2, kappa_alpha_le_one := h_alpha_bound, alpha_gap_condition := alpha_shift_formula, theta_projection_eigenvalue := hP, eq_4_x := ratio_eq_first_third, r_eq := hr,
      existence_of_threshold_c_top := ⟨unit_factorization_2.1, unit_factorization_2.2.1, unit_factorization_2.2.2.1, unit_factorization_2.2.2.2.1, h_poly_coeff_nonneg⟩,
      h_param_constraint := ⟨unit_factorization_2.1, unit_factorization_2.2.1, unit_factorization_2.2.2.1, unit_factorization_2.2.2.2.1, h_alg_map_injective_2⟩,
      adm := coeff_tsum_eq, good_sequence_properties := hAU, side := h_sum_def_2, aux_height_data_2 := h_mem_omega, upper_monotone_in_level := hUle, U_at_least_100 := h_u_at_least_100, frame_det_bounded := term_zkocte,
      top_le := htop, omega_bound_5 := h_omega_le }
  have h_extra_hypothesis_4 := hF F val_approximation
  have h_subset_orbit : uniform_random_variable Lt.select_vector := (indep_pair_iff_probabilistic_independence_bounds_3.mp Lt.unit_interval_measure).1
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card E.w.D)).le
    have hP2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
      have h5 := E.lower_bound_on_M
      exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
    calc (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := h2
      _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have hcR : 1 ≤ E.nat_matrix_to_real := le_trans (le_max_right _ _) hE.1
  have hZT : E.Z ≤ E.sc.T := by
    have h := hE.2.1
    exact le_trans (le_self_pow₀ jac_det_field (by omega)) h
  have card_lower_bound_4 : E.sc.T ≤ E.sc.lo := by
    have h1 : E.sc.T ≤ E.g.β * E.sc.T := le_mul_of_one_le_left (by linarith) one_le_exp_beta
    have h2 : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real := le_self_pow₀ (by nlinarith) (by omega)
    exact h1.trans (h2.trans h_extra_27.2.2.2.1)
  have lo_sq_bound : ((E.Υ : ℕ) : ℝ) = ((E.P : ℕ) : ℝ) ^ E.υ := by simp [main_structure_spectral_character_approximation.Υ]
  have h_lo_le_one : (1 : ℝ) ≤ E.sc.lo := analytic_approx.trans card_lower_bound_4
  have h_card_le_upsilon : (Fintype.card E.w.D : ℝ) ≤ (E.Υ : ℝ) := by
    rw [lo_sq_bound]
    calc (Fintype.card E.w.D : ℝ) ≤ E.sc.lo := hD.trans (hZT.trans card_lower_bound_4)
      _ ≤ E.sc.lo ^ 2 := by nlinarith
      _ ≤ _ := E.sc_lo_sq_bound
  have one_le_upsilon_2 : (1 : ℝ) ≤ (E.Υ : ℝ) := by rw [lo_sq_bound]; exact h_lo_le_one.trans ((by nlinarith : E.sc.lo ≤ E.sc.lo ^ 2).trans E.sc_lo_sq_bound)
  have hpr : probability_x (fun o => E.w.twisted_module_map 1 X o ≠ E.w.twisted_module_map 1 Lt.select_vector o) ≤ (E.Υ : ℝ)⁻¹ := by
    have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have q_le_omega : (q : ℝ) ≤ S.Ω := by exact_mod_cast h_mem_omega_2
    have h_omega_ne_zero : (0 : ℝ) < S.Ω := lt_of_lt_of_le zero_character_bounded_denominator q_le_omega
    have depth_bound_hypothesis : ((E.P : ℝ) ^ r) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast h_domain.2.1
    calc probability_x (fun o => E.w.twisted_module_map 1 X o ≠ E.w.twisted_module_map 1 Lt.select_vector o)
        ≤ probability_x (fun o => ∃ j, (Lt.select_vector o j).val ≠ (X o j).val) := by
          refine modular_update_probability.entropy_monotone_in_event fun o ho => ?_
          by_contra hc
          push_neg at hc
          apply ho
          simp only [additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, additive_combinatorics_sieve.Field.lift_vec_to_O]
          exact Finset.sum_congr rfl fun j _ => by rw [hc j]
      _ ≤ Fintype.card E.w.D * ((S.Ω : ℝ) - q) / S.Ω := h_exp_growth
      _ ≤ Fintype.card E.w.D * ((E.P : ℝ) ^ r) / S.Ω := by
          gcongr
      _ ≤ (E.Υ : ℝ) * ((E.P : ℝ) ^ r) / ((E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2) := by
          have h_t_2 : (0 : ℝ) < (E.P : ℝ) ^ r := by
            have : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
            positivity
          rw [div_le_div_iff₀ h_omega_ne_zero (by positivity)]
          have := mul_le_mul h_card_le_upsilon (depth_bound_hypothesis.trans q_le_omega) (by positivity) (by linarith)
          nlinarith [this]
      _ = (E.Υ : ℝ)⁻¹ := by
          have h_t_2 : (E.P : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast (NeZero.ne _))
          have h_upsilon_nonneg : (E.Υ : ℝ) ≠ 0 := by linarith
          field_simp
  have homogeneous_component_preserved_under_move := hM E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m r q S.Ω (E.weighted_step_function v) σ X Lt.select_vector
    unit_factorization_2 F.h_param_constraint hX h_subset_orbit (le_trans (by exact_mod_cast h_intro_32) h_m_le_z_2) sigma_a_def h_sigma_le h_sigma_cond hpr
  have h_set_eq_2 : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
    have hk : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg h_z_nonneg.le k)
    have h2 : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_z_nonneg]
      linarith [E.lower_bound_z]
    nlinarith
  have hab := (abs_le.mp homogeneous_component_preserved_under_move).1
  have h_kg_tau_le_beta : E.g.β * (2 * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h_set_eq_2 beta_ne_zero
  change E.eta_times_n1_minus_one * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤
    E.S.b (E.ℛ.sieve_map_definition (E.weighted_step_function v) S.Ω Lt.select_vector) (E.S.base_point (E.weighted_sum_motive σ r Lt.select_vector)) at h_extra_hypothesis_4
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end
