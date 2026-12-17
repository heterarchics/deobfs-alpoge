module

public import Proofs.sieve_weighted_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.lifting_expression_lower_bound

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem round_gamma_bounds : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ)
    (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ →
      (R.L' p).alg_closure_zmod_p_unitary_approximation_setup * (R.L' p).g.η + (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).eta_times_n1_minus_one + 2 * (R.L' p).g.η) ≤
        8 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ) := by
  intro β₀ A a K₀ Q cH
  have hlo : (fun x : ℝ => (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧
      (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
        |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2)] with x hx hx2
    refine ⟨hx2, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp homogeneous_form_eval_diophantine_approximation_main_2
  refine ⟨x₀, ?_⟩
  intro scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c B tendsto_to_zero_transverse_tendsto R hx
  obtain ⟨hxe, hxl⟩ := hx₀ _ hx
  have hx3 : 3 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hxpos : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have h_height_bound_23 : 2 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have ha := R.a_nonneg
  have h_card_mul_le : (1 : ℝ) ≤ cH := by exact_mod_cast R.c_h_lower_bound
  set carlson_lucks_ideal : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with quotient_group_bound
  set h_structure : ℝ := 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) with hDz
  have h_ge_one : 1 ≤ carlson_lucks_ideal := by
    have : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
    linarith
  have h_d_bound_2 : 0 ≤ |h_structure| * Real.log tendsto_to_zero_transverse_tendsto.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_log_nonneg_37 : 0 ≤ |carlson_lucks_ideal| * Real.log tendsto_to_zero_transverse_tendsto.x := mul_nonneg (abs_nonneg _) (by linarith)
  have pair_correct : 3 * (|carlson_lucks_ideal| * Real.log tendsto_to_zero_transverse_tendsto.x) + |h_structure| * Real.log tendsto_to_zero_transverse_tendsto.x + 3 ≤ tendsto_to_zero_transverse_tendsto.x := by
    have e : (3 * |carlson_lucks_ideal| + |h_structure|) * Real.log tendsto_to_zero_transverse_tendsto.x = 3 * (|carlson_lucks_ideal| * Real.log tendsto_to_zero_transverse_tendsto.x) + |h_structure| * Real.log tendsto_to_zero_transverse_tendsto.x := by ring
    linarith
  have h_nat_between : tendsto_to_zero_transverse_tendsto.x ≤ R.q₀ := by
    have h1 : tendsto_to_zero_transverse_tendsto.x ^ (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ carlson_lucks_ideal := Real.rpow_le_rpow_of_exponent_le hx1 h_ge_one
    rw [Real.rpow_one] at h1
    exact h1.trans R.analytic_closure_bound
  have q_pos_4 : (0 : ℝ) < R.q₀ := by linarith
  have h_log_inverse_eq : 2 ≤ Real.log R.q₀ := h_height_bound_23.trans (Real.log_le_log hxpos h_nat_between)
  intro p hP
  have norm_bound_6 : (R.L' p).N₁ = ⌈tendsto_to_zero_transverse_tendsto.x ^ (2 * (a + 30))⌉₊ := R.n_one_eq p.1 p.2
  have h_m1_eq_ceil : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * tendsto_to_zero_transverse_tendsto.x ^ (a + 30)⌉₊ := R.m_one_def p.1 p.2
  rw [hP] at h_m1_eq_ceil
  have h_shifted_arg_fin : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log R.q₀ := by
    rw [← hP]; exact (R.L' p).eta_decay_rate
  have h_intersection_eq : (R.L' p).g.K = (R.L' p).N₁ * (R.L' p).alg_closure_zmod_p_unitary_approximation_setup := (R.L' p).frame_K_transformation
  have exp_nilpotent_intertiner : Real.exp ((R.L' p).g.K * (R.L' p).g.η) ≤ R.Z := (R.L' p).exp_neg_keta_le_three_pow
  have h_eta_times_n1 : (R.L' p).eta_times_n1_minus_one = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
  have squared_norm_bound_3 : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).h_n1_lower_bound
  have m1_ge_one : (1 : ℝ) ≤ (R.L' p).m₁ := by exact_mod_cast (R.L' p).m_one_ge_one
  set n1 : ℝ := ((R.L' p).N₁ : ℝ) with hn1
  set m1 : ℝ := ((R.L' p).m₁ : ℝ) with hm1
  set derivation_value_valuation_bound : ℝ := ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup : ℝ) with hkp
  set η : ℝ := (R.L' p).g.η with eta_def_3
  set t : ℝ := tendsto_to_zero_transverse_tendsto.x ^ (a + 30) with ht
  have log_prime_pos : 0 < Real.log R.q₀ := by linarith
  have h_eta_pos : 0 < η := by
    have h0 : 0 < n1 * m1 * η := h_shifted_arg_fin ▸ log_prime_pos
    exact pos_of_mul_pos_right h0 (by positivity)
  have log_bound_5 : Real.log R.q₀ * t ≤ m1 := by rw [hm1, h_m1_eq_ceil]; exact Nat.le_ceil _
  have h_n1_eta_t_le : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left log_bound_5 (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log R.q₀ * t) = n1 * η * t * Real.log R.q₀ := by ring
    have e2 : n1 * η * m1 = 1 * Real.log R.q₀ := by rw [← h_shifted_arg_fin]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h log_prime_pos
  have h_x_pow_le_n1 : tendsto_to_zero_transverse_tendsto.x ^ (60 : ℕ) ≤ n1 := by
    have h1 : tendsto_to_zero_transverse_tendsto.x ^ ((60 : ℕ) : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (2 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hn1, norm_bound_6]
    exact h1.trans (Nat.le_ceil _)
  have k_eta_bound_2 : derivation_value_valuation_bound * η * n1 ≤ Real.log R.Z := by
    have hK : ((R.L' p).g.K : ℝ) = n1 * derivation_value_valuation_bound := by rw [h_intersection_eq]; push_cast; rfl
    have h := Real.log_le_log (Real.exp_pos _) exp_nilpotent_intertiner
    rw [Real.log_exp, hK] at h
    linarith
  have norm_sum_pos : 0 < R.Z := by linarith [R.lower_bound_z]
  have h_log_bound_166 : Real.log R.Z ≤ |h_structure| * Real.log tendsto_to_zero_transverse_tendsto.x := by
    have h := Real.log_le_log norm_sum_pos R.Z_O_i_le_S
    rw [Real.log_rpow hxpos] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have x_pow_pos_x : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) := by positivity
  have h_n1_pos : 0 < n1 := by linarith
  have house_pow_le_pow_house : tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (60 : ℕ) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
  have hA : derivation_value_valuation_bound * η * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) ≤ 1 := by
    have h1 : derivation_value_valuation_bound * η * n1 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
    have h2 : derivation_value_valuation_bound * η * n1 * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) ≤ 1 * n1 := by
      linarith [mul_le_mul_of_nonneg_right h1 x_pow_pos_x.le]
    have h3 : derivation_value_valuation_bound * η * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) * n1 ≤ 1 * n1 := by linarith [h2]
    exact le_of_mul_le_mul_right h3 h_n1_pos
  have hu1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have left_kernel_of_one_minus_eps : (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 3))
    linarith
  have hut : tendsto_to_zero_transverse_tendsto.x ^ (a + 3) * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) = t := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_add hxpos]; congr 1; push_cast; ring
  have hlen : (R.L' p).eta_times_n1_minus_one + 2 * η ≤ 2 * (n1 * η) := by
    rw [h_eta_times_n1]
    have e : (n1 - 1) * η = n1 * η - η := by ring
    have := le_mul_of_one_le_left h_eta_pos.le (by linarith : (1 : ℝ) ≤ n1)
    linarith
  have hB : (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).eta_times_n1_minus_one + 2 * η) * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) ≤ 4 := by
    have h_last_bound_3 : 0 ≤ (R.L' p).eta_times_n1_minus_one + 2 * η := by
      rw [h_eta_times_n1]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ n1 - 1) h_eta_pos.le
      linarith
    calc (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).eta_times_n1_minus_one + 2 * η) * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ)
        ≤ (2 * tendsto_to_zero_transverse_tendsto.x ^ (a + 3)) * (2 * (n1 * η)) * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) := by gcongr
      _ = 4 * (n1 * η * (tendsto_to_zero_transverse_tendsto.x ^ (a + 3) * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ))) := by ring
      _ = 4 * (n1 * η * t) := by rw [hut]
      _ ≤ 4 := by linarith
  have hrhs : 8 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ) = 8 / tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) := by
    rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; push_cast; ring
  rw [hrhs, le_div_iff₀ x_pow_pos_x]
  have e : (derivation_value_valuation_bound * η + (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).eta_times_n1_minus_one + 2 * η)) * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) =
      derivation_value_valuation_bound * η * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) + (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).eta_times_n1_minus_one + 2 * η) * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) := by ring
  rw [e]
  linarith

end spectral_character_approximation.lifting_expression_lower_bound
