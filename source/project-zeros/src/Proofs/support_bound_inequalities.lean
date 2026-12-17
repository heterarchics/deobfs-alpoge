module
public import Proofs.sieve_weighted_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.support_cardinality_bound.support_exponential_bound

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


theorem support_bound_exponential : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ)
    (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ p : R.supp,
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
  have h_d_bound_2 : 0 ≤ |h_structure| * Real.log tendsto_to_zero_transverse_tendsto.x := mul_nonneg (abs_nonneg _) (by linarith)
  have h_log_nonneg_37 : 0 ≤ |carlson_lucks_ideal| * Real.log tendsto_to_zero_transverse_tendsto.x := mul_nonneg (abs_nonneg _) (by linarith)
  have pair_correct : 3 * (|carlson_lucks_ideal| * Real.log tendsto_to_zero_transverse_tendsto.x) + |h_structure| * Real.log tendsto_to_zero_transverse_tendsto.x + 3 ≤ tendsto_to_zero_transverse_tendsto.x := by
    have e : (3 * |carlson_lucks_ideal| + |h_structure|) * Real.log tendsto_to_zero_transverse_tendsto.x = 3 * (|carlson_lucks_ideal| * Real.log tendsto_to_zero_transverse_tendsto.x) + |h_structure| * Real.log tendsto_to_zero_transverse_tendsto.x := by ring
    linarith
  intro p
  have norm_bound_6 : (R.L' p).N₁ = ⌈tendsto_to_zero_transverse_tendsto.x ^ (2 * (a + 30))⌉₊ := R.n_one_eq p.1 p.2
  have h_m1_eq_ceil : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * tendsto_to_zero_transverse_tendsto.x ^ (a + 30)⌉₊ := R.m_one_def p.1 p.2
  have h_shifted_arg_fin : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).eta_decay_rate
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
  have log_prime_pos : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have h_eta_pos : 0 < η := by
    have h0 : 0 < n1 * m1 * η := h_shifted_arg_fin ▸ log_prime_pos
    exact pos_of_mul_pos_right h0 (by positivity)
  have log_bound_5 : Real.log ((p.1.1.P : ℕ) : ℝ) * t ≤ m1 := by rw [hm1, h_m1_eq_ceil]; exact Nat.le_ceil _
  have h_n1_eta_t_le : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left log_bound_5 (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log ((p.1.1.P : ℕ) : ℝ) * t) = n1 * η * t * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : n1 * η * m1 = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by rw [← h_shifted_arg_fin]; ring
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


theorem sieve_error_term_bounds {x G polynomial_coefficients_and_size I P single_element r n : ℝ} (hx : 1 ≤ x) (h_min_spec : 0 ≤ G) (hG : 320 * G ≤ x) (h_poly_coeff_nonneg : 0 ≤ polynomial_coefficients_and_size)
    (hI : 1 ≤ I) (hP0 : 0 < P) (hP : P ≤ 2 * I * x) (b_pos_x : 0 ≤ single_element) (commutator_in_r : single_element ≤ 10 * x ^ (-27 : ℝ))
    (hr0 : 0 ≤ r) (hr : r ≤ 2 * x ^ 2) (quadratic_form_real_part_nonnegativity : 0 ≤ n) (hn : n ≤ 2 * x) :
    G * (r * n * polynomial_coefficients_and_size * single_element) ≤ I * polynomial_coefficients_and_size * x ^ (-8 : ℝ) / (4 * P) := by
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < x ^ (-27 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have z_sub_x_ne_zero : x ^ (-8 : ℝ) = x ^ (-27 : ℝ) * x ^ 19 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
  have hx2 : 0 ≤ 2 * x ^ 2 := by positivity
  have h1 : r * n ≤ (2 * x ^ 2) * (2 * x) := mul_le_mul hr hn quadratic_form_real_part_nonnegativity hx2
  have h2 : r * n * polynomial_coefficients_and_size ≤ (2 * x ^ 2) * (2 * x) * polynomial_coefficients_and_size := mul_le_mul_of_nonneg_right h1 h_poly_coeff_nonneg
  have h3 : r * n * polynomial_coefficients_and_size * single_element ≤ (2 * x ^ 2) * (2 * x) * polynomial_coefficients_and_size * (10 * x ^ (-27 : ℝ)) :=
    mul_le_mul h2 commutator_in_r b_pos_x (mul_nonneg (mul_nonneg hx2 (by linarith)) h_poly_coeff_nonneg)
  have h4 : G * (r * n * polynomial_coefficients_and_size * single_element) ≤ G * ((2 * x ^ 2) * (2 * x) * polynomial_coefficients_and_size * (10 * x ^ (-27 : ℝ))) :=
    mul_le_mul_of_nonneg_left h3 h_min_spec
  have hI0 : 0 < I := by linarith
  have hnum : 0 ≤ I * polynomial_coefficients_and_size * x ^ (-8 : ℝ) := by
    rw [z_sub_x_ne_zero]; exact mul_nonneg (mul_nonneg hI0.le h_poly_coeff_nonneg) (mul_nonneg hu0.le (pow_nonneg hx0.le _))
  have h5 : I * polynomial_coefficients_and_size * x ^ (-8 : ℝ) / (8 * I * x) ≤ I * polynomial_coefficients_and_size * x ^ (-8 : ℝ) / (4 * P) :=
    div_le_div_of_nonneg_left hnum (by linarith) (by linarith)
  have reduction_coordinate_height_dichotomy : I * polynomial_coefficients_and_size * x ^ (-8 : ℝ) / (8 * I * x) = polynomial_coefficients_and_size * x ^ (-27 : ℝ) * x ^ 18 / 8 := by
    rw [z_sub_x_ne_zero]
    field_simp
  have h7 : 320 * G * x ^ 3 ≤ x ^ 18 := by
    have hundred_ux_bound : x ≤ x ^ 15 := le_self_pow₀ hx (by norm_num)
    calc 320 * G * x ^ 3 ≤ x * x ^ 3 := mul_le_mul_of_nonneg_right hG (by positivity)
      _ ≤ x ^ 15 * x ^ 3 := mul_le_mul_of_nonneg_right hundred_ux_bound (by positivity)
      _ = x ^ 18 := by ring
  have lex_value_group : 0 ≤ polynomial_coefficients_and_size * x ^ (-27 : ℝ) := mul_nonneg h_poly_coeff_nonneg hu0.le
  have h_sub_ne_zero := mul_le_mul_of_nonneg_left h7 lex_value_group
  have eval_sum_result : G * ((2 * x ^ 2) * (2 * x) * polynomial_coefficients_and_size * (10 * x ^ (-27 : ℝ))) ≤ polynomial_coefficients_and_size * x ^ (-27 : ℝ) * x ^ 18 / 8 := by
    nlinarith [h_sub_ne_zero]
  linarith

end spectral_character_approximation.support_cardinality_bound.support_exponential_bound

namespace spectral_character_approximation.support_cardinality_bound

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem sqrt_k_tau_S_upper_bound :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ p ∈ R.special_primes_attached,
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((R.r' : ℝ) * tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.a₀ *
          (2 * ((R.L' p).N₁ * (R.L' p).g.η) * Real.log tendsto_to_zero_transverse_tendsto.x + (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).eta_times_n1_minus_one +
            (R.L' p).alg_closure_zmod_p_unitary_approximation_setup * (R.L' p).g.η)) ≤
        tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / (4 * (Fintype.card R.irreducible_complex_representation_data : ℝ)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨x₁, hx₁⟩ := support_exponential_bound.support_bound_exponential (L := L) β₀ A a K₀ Q cH
  refine ⟨0, fun threshold_n _ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  have hlo : (fun x : ℝ => 3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log x + 3 * Real.log 2)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧ 320 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ x ∧
      3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log x + 3 * Real.log 2 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2),
      Filter.eventually_ge_atTop (320 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ))] with x hx hx2 h_g_def
    refine ⟨hx2, h_g_def, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp homogeneous_form_eval_diophantine_approximation_main_2
  refine ⟨max x₁ x₂, ?_⟩
  intro tendsto_to_zero_transverse_tendsto R hx p hp
  obtain ⟨hxe, h_g_def, hxl⟩ := hx₂ _ (le_trans (le_max_right _ _) hx)
  have hb := hx₁ scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c B tendsto_to_zero_transverse_tendsto R (le_trans (le_max_left _ _) hx) p
  have hx3 : 3 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hxpos : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have h_log_ge_two : 2 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have h_log_le_x : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have ha := R.a_nonneg
  have h_card_mul_le : (1 : ℝ) ≤ cH := by exact_mod_cast R.c_h_lower_bound
  have hPQ : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2
  have h_m1_eq_ceil : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * tendsto_to_zero_transverse_tendsto.x ^ (a + 30)⌉₊ := R.m_one_def p.1 p.2
  have h_shifted_arg_fin : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).eta_decay_rate
  have squared_norm_bound_3 : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).h_n1_lower_bound
  have log_prime_pos : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have h_eta_pos : 0 < (R.L' p).g.η := (R.L' p).g.h_eta_pos_4
  have h_n1_eta_t_le : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * tendsto_to_zero_transverse_tendsto.x ^ (a + 30) ≤ 1 := by
    have log_bound_5 : Real.log ((p.1.1.P : ℕ) : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ (a + 30) ≤ (R.L' p).m₁ := by
      rw [h_m1_eq_ceil]; exact Nat.le_ceil _
    have h := mul_le_mul_of_nonneg_left log_bound_5
      (by positivity : (0 : ℝ) ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η)
    have e1 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((p.1.1.P : ℕ) : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ (a + 30)) =
        ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * tendsto_to_zero_transverse_tendsto.x ^ (a + 30) * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (R.L' p).m₁ = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by
      rw [← h_shifted_arg_fin]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h log_prime_pos
  have is_homogeneous : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ) := by
    have x_pow_pos_x : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) := by positivity
    have h_is_integral_12 : tendsto_to_zero_transverse_tendsto.x ^ (28 : ℕ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 30) := by
      have h1 : tendsto_to_zero_transverse_tendsto.x ^ ((28 : ℕ) : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 30) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
      rwa [Real.rpow_natCast] at h1
    have n_mul_bound : (0 : ℝ) ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η := by positivity
    have hk : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) ≤ 1 := by
      have e : tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) = tendsto_to_zero_transverse_tendsto.x ^ (28 : ℕ) := by ring
      calc ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ)
          ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ) := by gcongr
        _ = ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * tendsto_to_zero_transverse_tendsto.x ^ (28 : ℕ) := by rw [mul_assoc _ tendsto_to_zero_transverse_tendsto.x, e]
        _ ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * tendsto_to_zero_transverse_tendsto.x ^ (a + 30) := mul_le_mul_of_nonneg_left h_is_integral_12 n_mul_bound
        _ ≤ 1 := h_n1_eta_t_le
    have alpha_maps_27 : tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ (27 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; norm_num
    rw [alpha_maps_27, ← one_div, le_div_iff₀ x_pow_pos_x]
    exact hk
  have j_squared_eq_neg_one : (0 : ℝ) ≤ (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) := Nat.cast_nonneg _
  have hlen0 : 0 ≤ (R.L' p).eta_times_n1_minus_one := by
    have e : (R.L' p).eta_times_n1_minus_one = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
    rw [e]; exact mul_nonneg (by linarith) h_eta_pos.le
  have b_pos_x : 0 ≤ 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log tendsto_to_zero_transverse_tendsto.x +
      (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).eta_times_n1_minus_one + ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup : ℝ) * (R.L' p).g.η := by
    have h1 : 0 ≤ 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log tendsto_to_zero_transverse_tendsto.x := by positivity
    have h2 : 0 ≤ (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).eta_times_n1_minus_one := mul_nonneg j_squared_eq_neg_one hlen0
    have h3 : 0 ≤ ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup : ℝ) * (R.L' p).g.η := by positivity
    linarith
  have commutator_in_r : 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log tendsto_to_zero_transverse_tendsto.x +
      (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).eta_times_n1_minus_one + ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup : ℝ) * (R.L' p).g.η ≤
      10 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ) := by
    have v_sub_eta_le : 0 ≤ (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * (2 * (R.L' p).g.η) := mul_nonneg j_squared_eq_neg_one (by linarith)
    have e : 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log tendsto_to_zero_transverse_tendsto.x =
        2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log tendsto_to_zero_transverse_tendsto.x) := by ring
    have e2 : (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).eta_times_n1_minus_one + 2 * (R.L' p).g.η) =
        (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).eta_times_n1_minus_one + (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * (2 * (R.L' p).g.η) := by ring
    rw [e2] at hb
    rw [e]
    linarith
  have analytic_approx : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.T := by linarith [tendsto_to_zero_transverse_tendsto.sc.sc_T_lower_bound]
  have norm_le_one_2 : 1 ≤ tendsto_to_zero_transverse_tendsto.h := le_trans (one_le_pow₀ analytic_approx) tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_poly_coeff_nonneg : 0 ≤ tendsto_to_zero_transverse_tendsto.a₀ := by unfold sieve_data_spectral_character_approximation.a₀; positivity
  have hr : (R.r' : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 := by
    have h_mem_t : 1 ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
    have h_lo_le_one : 1 ≤ tendsto_to_zero_transverse_tendsto.sc.lo := le_trans (one_le_pow₀ h_mem_t) tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.lower_endpoint_bound
    have zero_character_bounded_denominator : (1 : ℝ) ≤ (R.q₀ : ℝ) := by exact_mod_cast R.q0_prime.one_lt.le
    have h_pow_ineq_5 : (5 : ℝ) ≤ Q := by exact_mod_cast R.q_lower_bound_2
    have q_rpow_pos : (Q : ℝ) ^ R.r' ≤ tendsto_to_zero_transverse_tendsto.q := by
      have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ zero_character_bounded_denominator) (one_le_pow₀ h_lo_le_one)
      have h2 : (Q : ℝ) ^ R.r' ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3) :=
        le_mul_of_one_le_right (by positivity) h1
      rw [← mul_assoc] at h2
      exact h2.trans R.q_bound
    have h_log_eq : 1 ≤ Real.log Q := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have q_pos_3 : (0 : ℝ) < Q := by linarith
    have h3 := Real.log_le_log (by positivity) q_rpow_pos
    rw [Real.log_pow] at h3
    have h4 : (R.r' : ℝ) ≤ R.r' * Real.log Q := le_mul_of_one_le_right (Nat.cast_nonneg _) h_log_eq
    linarith [tendsto_to_zero_transverse_tendsto.log_cubic_upper_bound_nested_product_and_log_cubic_bounds]
  have hn : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x := by
    rw [tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.n_eq]
    have := Nat.ceil_lt_add_one hxpos.le
    linarith
  have hcard : Fintype.card R.irreducible_complex_representation_data = tendsto_to_zero_transverse_tendsto.N + tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index := by
    simp [full_sieve_construction.irreducible_complex_representation_data, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h_factorial_bound : (tendsto_to_zero_transverse_tendsto.N : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin tendsto_to_zero_transverse_tendsto.N)))
      (t := (Finset.univ : Finset (Fin tendsto_to_zero_transverse_tendsto.I))) (f := tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure) (fun _ _ => Finset.mem_univ _)
    have e : (tendsto_to_zero_transverse_tendsto.N : ℝ) = ((Finset.univ : Finset (Fin tendsto_to_zero_transverse_tendsto.N)).card : ℝ) := by simp
    rw [e, h]
    push_cast
    calc ∑ b : Fin tendsto_to_zero_transverse_tendsto.I, ((Finset.univ.filter fun ν => tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b).card : ℝ)
        ≤ ∑ _b : Fin tendsto_to_zero_transverse_tendsto.I, tendsto_to_zero_transverse_tendsto.x := Finset.sum_le_sum fun b _ => tendsto_to_zero_transverse_tendsto.fiber_card_bound_2 b
      _ = tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x := by simp
  have h_eta_positive : 0 < tendsto_to_zero_transverse_tendsto.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
  have h_continuous_bound : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.h_m0_pos
  have h_setoid_ker_pos : 0 < R.rescaled_eta := by unfold full_sieve_construction.rescaled_eta; exact div_pos h_eta_positive (by linarith)
  have h_ker_bound : R.rescaled_eta ≤ 1 / 10 := by
    unfold full_sieve_construction.rescaled_eta
    have := div_le_self h_eta_positive.le h_continuous_bound
    linarith [tendsto_to_zero_transverse_tendsto.eta_bound_7]
  have fourier_parity : (1 : ℝ) ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by nlinarith
  have upper_tail_sup_3 := R.analytic_closure_bound
  have h_prime_le_2 := R.q_le_two_x
  have hxE : 0 < tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := Real.rpow_pos_of_pos hxpos _
  have h_shift : 2 ≤ R.log_q_zero := by
    unfold full_sieve_construction.log_q_zero
    have h := Real.log_le_log hxE upper_tail_sup_3
    rw [Real.log_rpow hxpos] at h
    nlinarith
  have h_lift_endo_bound : R.log_q_zero ≤ Real.log 2 + |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log tendsto_to_zero_transverse_tendsto.x := by
    unfold full_sieve_construction.log_q_zero
    have h_q0_norm_pos : (0 : ℝ) < R.q₀ := by exact_mod_cast R.q0_prime.pos
    have h := Real.log_le_log h_q0_norm_pos h_prime_le_2
    rw [Real.log_mul (by norm_num) hxE.ne', Real.log_rpow hxpos] at h
    have := mul_le_mul_of_nonneg_right (le_abs_self ((a + 12) * (cH : ℝ) + 10 * (a + 8))) (by linarith : (0 : ℝ) ≤ Real.log tendsto_to_zero_transverse_tendsto.x)
    linarith
  have hpc : (R.chain_module_at_index : ℝ) ≤ 3 * R.log_q_zero := by
    unfold full_sieve_construction.chain_module_at_index
    exact grid_count_bound h_setoid_ker_pos h_ker_bound h_shift
  have chain_index_ge_one : 1 ≤ R.chain_module_at_index := by unfold full_sieve_construction.chain_module_at_index grid_index_bound; omega
  have hI1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := by exact_mod_cast R.I_pos
  have hP0 : (0 : ℝ) < (Fintype.card R.irreducible_complex_representation_data : ℝ) := by
    rw [hcard]
    have : 1 ≤ tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := R.I_pos; omega) (by omega))
    exact_mod_cast (by omega : 0 < tendsto_to_zero_transverse_tendsto.N + tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index)
  have hP : (Fintype.card R.irreducible_complex_representation_data : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x := by
    rw [hcard]
    push_cast
    have h3 : 3 * R.log_q_zero ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
    have : (tendsto_to_zero_transverse_tendsto.I : ℝ) * R.chain_module_at_index ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x := mul_le_mul_of_nonneg_left (hpc.trans h3) (Nat.cast_nonneg _)
    linarith
  exact support_exponential_bound.sieve_error_term_bounds hx1 (Nat.cast_nonneg _) h_g_def h_poly_coeff_nonneg hI1 hP0 hP b_pos_x commutator_in_r (Nat.cast_nonneg _) hr
    (Nat.cast_nonneg _) hn

end spectral_character_approximation.support_cardinality_bound

end
