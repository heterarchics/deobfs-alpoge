module
public import Proofs.extension_data_structure
public import Proofs.elliptic_curve_bounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.good_tower_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_good_tower : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c' →
    ∀ (m r : ℕ) (approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      ∃ G : field_data_structure_field_valuation_galois (E.w.basis_poly_term 1) E.w.supported_by_K_only, (G.q₀ : ℕ) = E.P ∧ G.n = r ∧ G.N = 2 ∧
        (∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) ∧ G.M 0 = E.top ∧
        auxiliary_hypotheses_structure E.w G c (sieve_parameter_context.depth E.sc m) E.g E.p approximation_step_frobenius_approximation_convergence ∧
        ∀ k < G.n, is_admissible_packing E.w E.sc m (G.modulus_exponent_shifted k) ∧ is_admissible_packing E.w E.sc m (G.M k) := by
  intro c
  refine ⟨c + 12, ?_⟩
  intro E intro_hypothesis m r approximation_step_frobenius_approximation_convergence hm1 witt_map_eq hmn hr1 h_lin_indep_3
  obtain ⟨hcR, hZT, -⟩ := intro_hypothesis
  have h_one_le_entry : 1 ≤ E.nat_matrix_to_real := by omega
  have hcc : c ≤ E.nat_matrix_to_real := by omega
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, lam_pow_bound, h_poly_cond, moller_column_decomposition, h_d_exists, open_set_result⟩ := elliptic_curve_parameter_bounds.basic_open_set E
  obtain ⟨h_one_le_upsilon, upsilon_bound_2, h_exists_bounded, h_sc_lo_ge_100⟩ := elliptic_curve_parameter_bounds.upsilon_bounds E h_one_le_entry
  obtain ⟨h_lo_bounded, hY⟩ := elliptic_curve_parameter_bounds.Y_sandwich_bound E h_one_le_entry
  obtain ⟨hN1, hN2⟩ := elliptic_curve_parameter_bounds.ceiling_bounds_for_m_r E h_one_le_entry witt_map_eq h_lin_indep_3
  have hT : E.Z ^ 12 ≤ E.sc.T := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hZT
  obtain ⟨hu_basis, h_u_tau_zero, hu⟩ := elliptic_curve_parameter_bounds.triple_bound_with_T E h_one_le_entry hcc h_lin_indep_3 hT
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have h_ideal_neq : E.P ≠ 0 := (E.p.1.P).2.ne_zero
  have h_assoc_mul : 4 * E.υ * r = 4 * (E.υ * r) := by ring
  rw [h_assoc_mul] at hN1
  have h_mul_assoc : 2 * E.υ * r = 2 * (E.υ * r) := by ring
  have h_ceil_lt_add_2 : (⌈E.Z ^ 5⌉₊ : ℝ) < E.Z ^ 5 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_z_bound_2 : E.Z ^ 5 + 1 ≤ E.Z ^ 5 * 3 / 2 := by
    have : (100 : ℝ) ≤ E.Z ^ 5 := le_trans one_point_weighted_sum_probabilistic_independence_bounds (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have hB0 : NeZero (E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) := ⟨pow_ne_zero _ h_ideal_neq⟩
  have hR' : NeZero (E.P ^ ⌈E.Z ^ 2⌉₊) := ⟨pow_ne_zero _ h_ideal_neq⟩
  have h_coeff_bound_2 : ∀ k, NumberField.house ((((fun _ : ℕ => ((E.P : ℕ) : 𝓞 L)) k : 𝓞 L)) : L) ≤ (E.P : ℝ) := by
    intro k
    have : ((((E.P : ℕ) : 𝓞 L)) : L) = (((E.P : ℕ) : ℤ) : L) := by push_cast; rfl
    simp only [this, NumberField.house_intCast]
    simp
  have support_bound : E.w.supported_by_K_only ^ 4 * (E.P : ℝ) ≤ ((((E.p.1.P : ℕ)) ^ E.υ : ℕ) : ℝ) := by
    push_cast
    exact hu
  have h_supported_bound_2 : E.w.supported_by_K_only ^ 4 * (E.P : ℝ) * ((((E.p.1.P : ℕ)) ^ (2 * E.υ * r) * E.P ^ ⌈E.Z ^ 2⌉₊ : ℕ) : ℝ) ≤
      ((E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) : ℕ) : ℝ) := by
    push_cast
    calc E.w.supported_by_K_only ^ 4 * (E.P : ℝ) * ((E.P : ℝ) ^ (2 * E.υ * r) * (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊)
        ≤ (E.P : ℝ) ^ E.υ * ((E.P : ℝ) ^ (2 * E.υ * r) * (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊) := by gcongr
      _ = (E.P : ℝ) ^ (E.υ + 2 * E.υ * r + ⌈E.Z ^ 2⌉₊) := by ring
      _ ≤ _ := pow_le_pow_right₀ hP1 (by rw [h_mul_assoc]; omega)
  have hdvd : (E.p.1.P : ℕ) ^ E.υ ∣ E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) :=
    pow_dvd_pow _ (by rw [h_mul_assoc]; omega)
  obtain ⟨G, hq, he, hn, hN, hB, hR, hπ, -, -⟩ := field_data_structure_field_valuation_galois.exists_independent_rename (b := E.w.basis_poly_term 1) (c := E.w.supported_by_K_only)
    E.p.1.P E.υ r 2 (E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) (E.P ^ ⌈E.Z ^ 2⌉₊)
    (fun _ => ((E.P : ℕ) : 𝓞 L)) (E.P : ℝ) (E.w.entropy_admissible.galois_invariance_of_property 1) h_one_le_upsilon (by linarith) h_coeff_bound_2 support_bound h_supported_bound_2 hdvd
    (fun _ : product_finite_type => ()) ⟨∅, fun _ _ _ => rfl⟩
  have depth_n_eq_m : (sieve_parameter_context.depth E.sc m).n = m := by
    simp [sieve_parameter_context.depth, min_eq_left hmn, max_eq_right hm1]
  have hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ ((G.field_R_bound : ℕ) : ℝ) := by
    simp only [field_data_structure_field_valuation_galois.field_R_bound, hq, he, hn, hR]
    push_cast
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP1)
  have hadm : ∀ a ≤ 2 * (E.υ * r), is_admissible_packing E.w E.sc m (E.P ^ a * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) := by
    intro a ha
    refine ⟨?_, ?_⟩
    · push_cast
      calc E.sc.Y ^ m * E.sc.lo ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
            have eval_option_bound : E.sc.Y ^ m ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) := by
              rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hY m
            exact mul_le_mul eval_option_bound h_exists_bounded (by linarith) (by positivity)
        _ = (E.P : ℝ) ^ ((E.υ + 1) * m + E.υ) := by ring
        _ ≤ (E.P : ℝ) ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) := pow_le_pow_right₀ hP1 (by rw [h_mul_assoc]; omega)
        _ ≤ (E.P : ℝ) ^ a * (E.P : ℝ) ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) :=
            le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP1)
    · have h1 := elliptic_curve_parameter_bounds.log_q_card_bound E (a := 1) (by norm_num) (by nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ E.Z) 3])
        (k := ⌈E.Z ^ 5⌉₊) (q := E.P ^ a * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) (by linarith)
        (Nat.pos_of_ne_zero (by simp [h_ideal_neq])) (by
          push_cast
          rw [← pow_add]
          exact pow_le_pow_right₀ hP1 (by rw [h_mul_assoc] at *; omega))
      linarith
  refine ⟨G, by rw [hq], hn, hN, fun k => by rw [hπ, hq], ?_, ?_, ?_⟩
  · simp only [field_data_structure_field_valuation_galois.M, hq, he, hn, hB, Nat.sub_zero]
    show _ = E.P ^ ⌈E.Z ^ 5⌉₊
    rw [← pow_add]
    congr 1
    rw [h_mul_assoc]
    omega
  · refine
      { beta_T_bounds := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.property_invariant_under_params E.w (additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono E.w hcc E.beta_T_bounds)
          rfl rfl rfl rfl rfl rfl
        p_eq_q := hq.symm
        h_vanish_2 := ?_
        q_le_two_x := ?_
        card_le := ?_
        tendsto_bound := ?_
        cubic_bound_inequality_2 := ?_
        exists_good_approximation := ?_
        cubic_bound_inequality_3 := ?_
        size_le := ?_ }
    · intro k _
      rw [hπ]
      have hs : approximation_step_frobenius_approximation_convergence (G.n - 1 - k) • ((E.P : ℕ) : 𝓞 L) = ((E.P : ℕ) : 𝓞 L) :=
        map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (approximation_step_frobenius_approximation_convergence (G.n - 1 - k))) E.P
      rw [hs, map_natCast]
      exact CharP.cast_eq_zero _ _
    · rw [hq]
      show (E.P : ℝ) ≤ E.sc.T
      have : E.Z ≤ E.Z ^ 12 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    · rw [hn]
      show ((r : ℝ) + 2) * (Fintype.card E.w.D : ℝ) ≤ E.sc.T
      have h_last_result : 2 ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans one_point_weighted_sum_probabilistic_independence_bounds (le_self_pow₀ (by linarith) (by norm_num)))
      have h1 : ((r : ℝ) + 2) * (Fintype.card E.w.D : ℝ) ≤ (2 * E.Z ^ 3) * E.Z := by
        gcongr
        linarith
      have h2 : (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 12 := by
        have z_sub_x_ne_zero : 2 ≤ E.Z ^ 8 := le_trans (by norm_num) (le_trans one_point_weighted_sum_probabilistic_independence_bounds (le_self_pow₀ (by linarith) (by norm_num)))
        calc (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 8 * E.Z ^ 4 := by
              rw [show (2 * E.Z ^ 3) * E.Z = 2 * E.Z ^ 4 by ring]
              gcongr
          _ = E.Z ^ 12 := by ring
      linarith
    · simp only [field_data_structure_field_valuation_galois.u, hq, he]
      push_cast
      exact hu_basis
    · simp only [field_data_structure_field_valuation_galois.u, hq, he, hn]
      push_cast
      exact h_u_tau_zero
    · intro P' hP'
      rw [depth_n_eq_m, hn]
      exact elliptic_curve_parameter_bounds.tau_bound_with_Q E h_one_le_entry witt_map_eq h_lin_indep_3 hQ (by positivity) (E.sc.scaled_component_has P' hP').2
    · rw [depth_n_eq_m]
      exact elliptic_curve_parameter_bounds.beta_T_power_bound E h_one_le_entry hcc witt_map_eq h_lin_indep_3 hQ
    · simp only [field_data_structure_field_valuation_galois.S, field_data_structure_field_valuation_galois.u, field_data_structure_field_valuation_galois.field_R_bound, hq, he, hn, hB, hR]
      show ((r : ℝ) + 2) * (Fintype.card E.w.D : ℝ) * Real.log
        (((E.P ^ (2 * E.υ * r) * E.P ^ E.υ * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) *
          (E.P ^ (2 * E.υ * r) * E.P ^ ⌈E.Z ^ 2⌉₊) : ℕ) : ℝ)) ≤ E.sc.T
      have hk : 2 * E.υ * r + E.υ + (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) + (2 * E.υ * r + ⌈E.Z ^ 2⌉₊) ≤
          2 * ⌈E.Z ^ 5⌉₊ := by rw [h_mul_assoc]; omega
      have h_ker_finrank_eq : ((2 * E.υ * r + E.υ + (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) + (2 * E.υ * r + ⌈E.Z ^ 2⌉₊) : ℕ) : ℝ) ≤
          3 * E.Z ^ 5 := by
        have : ((2 * E.υ * r + E.υ + (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) + (2 * E.υ * r + ⌈E.Z ^ 2⌉₊) : ℕ) : ℝ) ≤
            2 * (⌈E.Z ^ 5⌉₊ : ℝ) := by exact_mod_cast hk
        linarith
      have h1 := elliptic_curve_parameter_bounds.log_q_card_bound E (a := (r : ℝ) + 2) (by positivity) (by linarith) h_ker_finrank_eq
        (q := E.P ^ (2 * E.υ * r) * E.P ^ E.υ * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) *
          (E.P ^ (2 * E.υ * r) * E.P ^ ⌈E.Z ^ 2⌉₊))
        (Nat.pos_of_ne_zero (by simp [h_ideal_neq])) (by push_cast; apply le_of_eq; ring)
      linarith
  · intro k hk
    rw [hn] at hk
    refine ⟨?_, ?_⟩
    · simp only [field_data_structure_field_valuation_galois.modulus_exponent_shifted, hq, he, hn, hB]
      apply hadm
      have : 1 + 2 * (r - k - 1) ≤ 2 * r := by omega
      calc E.υ + 2 * E.υ * (r - k - 1) = E.υ * (1 + 2 * (r - k - 1)) := by ring
        _ ≤ E.υ * (2 * r) := Nat.mul_le_mul_left _ this
        _ = 2 * (E.υ * r) := by ring
    · simp only [field_data_structure_field_valuation_galois.M, hq, he, hn, hB]
      apply hadm
      calc 2 * E.υ * (r - k) ≤ 2 * E.υ * r := Nat.mul_le_mul_left _ (Nat.sub_le r k)
        _ = 2 * (E.υ * r) := by ring

end spectral_character_approximation.good_tower_construction

end
