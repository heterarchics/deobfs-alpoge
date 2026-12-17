import Proofs.sieve_bilinear_implication_chain

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions

open NumberField Module

private theorem real_pow_fractional_identity {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (k : ℕ) :
    J ^ ((k : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul left_kernel_of_one_minus_eps]
  congr 1
  ring

private theorem omega_degree_bound (F : Type) [Field F] [NumberField F] (Ω : bounded_basis_structure F) :
    Ω.r ≤ bit_decode F := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Ω.r ≤ 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by
    calc 2 ^ Ω.r ≤ 4 * finrank ℚ F := Ω.card
      _ ≤ 4 * 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

theorem condition_j_equivalence_main_implication_chain_2 : condition_j_as_parameter_bounds := by
  intro A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨hc₀, -, -, is_homogeneous_5, -, quadratic_fourier_bound, h_sum_le_height, hη⟩ := h.above.eq
  have hb : 20 ≤ b := h.sigma_tendsto_at_top.b_lower_bound
  have alternative_bound_from_bundle_holds : 11 * (n : ℝ) + 20 ≤ t := h.sigma_tendsto_at_top.t_lower_bound.2.1
  have t_lower_bound_3 : (20 : ℝ) ≤ t := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have flat_subproperty_from_valuation_separation : (1 : ℝ) ≤ t := by linarith
  have h_j_ge_twenty : (20 : ℝ) ≤ J := h.sigma_tendsto_at_top.U36_one_plus_U_bound
  have j_squared_eq_neg_one : (0 : ℝ) < J := by linarith
  have hp : t ^ (10 * (b + 30)) ≤ J := h.sigma_tendsto_at_top.growth_bound_ineq
  have h_lam_eq : (S.lam : ℝ) = (S₀.lam : ℝ) := by rw [is_homogeneous_5]
  have l_ne_one : t ^ b ≤ (S.lam : ℝ) := by rw [h_lam_eq, h.num.lam]; exact Nat.le_ceil _
  have path_extension_with_constraints : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [h_lam_eq, h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    nlinarith [one_le_pow₀ (n := b) flat_subproperty_from_valuation_separation]
  set c : ℝ := J ^ (1 / 20 : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have house_pow_le_pow_house (k : ℕ) (e : ℝ) (he : e = (k : ℝ) / 20) : J ^ e = c ^ k := by
    rw [he, real_pow_fractional_identity j_squared_eq_neg_one.le]
  have height_sum_bound_4 : J = c ^ 20 := by
    rw [← house_pow_le_pow_house 20 1 (by norm_num), Real.rpow_one]
  have hx : t ^ (b + 30) ≤ c ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (c ^ 2) ^ 10 :=
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ J := hp
        _ = (c ^ 2) ^ 10 := by rw [height_sum_bound_4]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have norm_inv_two_complex_le_one : 4000 ≤ c ^ 2 := by
    have h3 : (20 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) t_lower_bound_3 3
    have h4 : t ^ 3 ≤ t ^ (b + 30) := pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by omega)
    linarith
  have hc1 : 2 ≤ c := by nlinarith
  have w_fourier_bound : (S.quadratic_fourier_condition : ℝ) ≤ c ^ 5 := by
    rw [quadratic_fourier_bound, h.num.quadratic_fourier_condition, ← house_pow_le_pow_house 5 (1 / 4) (by norm_num)]
    exact Nat.floor_le (by positivity)
  have c_pow_four_le_fourier : c ^ 4 ≤ (S.quadratic_fourier_condition : ℝ) := by
    have hf := Nat.lt_floor_add_one (c ^ 5)
    rw [← house_pow_le_pow_house 5 (1 / 4) (by norm_num), ← h.num.quadratic_fourier_condition, ← quadratic_fourier_bound, house_pow_le_pow_house 5 (1 / 4) (by norm_num)] at hf
    have h4 : 1 ≤ c ^ 4 := one_le_pow₀ (by linarith)
    have e : c ^ 5 = c ^ 4 * c := pow_succ c 4
    nlinarith
  have exists_homogeneous_representative : S.entropy_bound_m ≤ c ^ 12 := by
    have hsq : (S.quadratic_fourier_condition : ℝ) ^ 2 ≤ (c ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) w_fourier_bound 2
    have e : c ^ 12 = (c ^ 5) ^ 2 * c ^ 2 := by ring
    rw [algebraic_cocycle_data.entropy_bound_m, hc₀, e]
    nlinarith [mul_le_mul_of_nonneg_left norm_inv_two_complex_le_one (by positivity : (0 : ℝ) ≤ (c ^ 5) ^ 2)]
  have h_entropy_nonneg : 0 ≤ S.entropy_bound_m := by rw [algebraic_cocycle_data.entropy_bound_m, hc₀]; positivity
  have entropy_bound_le_cubed : S.entropy_bound_m ≤ J ^ 3 := by
    rw [height_sum_bound_4, ← pow_mul]
    exact exists_homogeneous_representative.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_sq_le : (S.quadratic_fourier_condition : ℝ) ≤ J := by
    rw [height_sum_bound_4]; exact w_fourier_bound.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hn : 0 < n := h.par.q_lower_bound.2.1
  have h_factorization_13 (r : ℕ) (hr : r ≤ 40 * n * bit_decode A.F) : Q ^ 100 * V * (r + 1) ≤ U := by
    have h1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow n (p + 1) (Nat.succ_pos p)
    have h2 : r + 1 ≤ (r + 1) ^ n := Nat.le_self_pow hn.ne' _
    calc Q ^ 100 * V * (r + 1) = Q ^ 100 * V * (1 * (r + 1)) := by ring
      _ ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ ≤ U := h.par.count r hr
  have term_znvzjw : 1 ≤ Q ^ 100 * V :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by have := h.par.q_lower_bound.1; omega))
      (by have := h.par.q_lower_bound.2.2.2.1; omega))
  refine ⟨(pow_le_pow_right₀ flat_subproperty_from_valuation_separation hb).trans l_ne_one, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    alternative_bound_from_bundle_holds⟩
  ·
    rw [house_pow_le_pow_house 2 (1 / 10) (by norm_num)]
    have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 :=
      mul_le_mul_of_nonneg_right path_extension_with_constraints (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  ·
    have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log j_squared_eq_neg_one).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.sigma_tendsto_at_top.log2_le_level
    rw [Real.exp_neg]
    exact inv_anti₀ j_squared_eq_neg_one hle
  ·
    simpa using h_factorization_13 0 (Nat.zero_le _)
  ·
    calc G.r + 1 ≤ Q ^ 100 * V * (G.r + 1) := Nat.le_mul_of_pos_left _ term_znvzjw
      _ ≤ U := h_factorization_13 G.r G.r_le
  ·
    exact (omega_degree_bound A.F Ω).trans h.par.degree.1
  ·
    rw [house_pow_le_pow_house 12 (3 / 5) (by norm_num)]
    exact exists_homogeneous_representative
  ·
    rw [algebraic_cocycle_data.sieve_constant, h_sum_le_height, hη, h.num.data_structure_height_bounds_and_theta_series_approximation, h.num.η]
    positivity
  ·
    rw [algebraic_cocycle_data.sieve_constant, h_sum_le_height, hη, h.num.data_structure_height_bounds_and_theta_series_approximation, h.num.η, inv_pow, div_inv_eq_mul]
    have e : 24 * J ^ 5 = 12 * (J ^ 3 + J ^ 3) * J ^ 2 := by ring
    rw [e]
    gcongr
  ·
    rw [algebraic_cocycle_data.sqrt_eight_lambda_eta, hη, h.num.η]
    have height_of_triple_le_sum : 8 * t ^ 2 ≤ J := by
      have h3 : t ^ 3 ≤ J := (pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by omega)).trans hp
      have e : t ^ 3 = t ^ 2 * t := pow_succ t 2
      nlinarith [mul_le_mul_of_nonneg_left t_lower_bound_3 (by positivity : (0 : ℝ) ≤ t ^ 2)]
    have h' : 8 * (S.quadratic_fourier_condition : ℝ) * J⁻¹ ^ 2 ≤ (1 / t) ^ 2 :=
      calc 8 * (S.quadratic_fourier_condition : ℝ) * J⁻¹ ^ 2 ≤ 8 * J * J⁻¹ ^ 2 := by gcongr
        _ = 8 / J := by field_simp
        _ ≤ (1 / t) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ j_squared_eq_neg_one (by positivity)]
          linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / t)]
    exact Real.sqrt_le_sqrt h'
  ·
    have h1 := h.above.card
    have h2 := h.num.card
    have h3 : normalized_log_discriminant_algebraic_number_theory_minkowski A.F ≤ J := by
      obtain ⟨hdiff, hfl, hsum⟩ := h.par.size.2
      have threshold_le_u : 0 ≤ threshold_H A.F n := by unfold threshold_H; positivity
      have hQ : (1 : ℝ) ≤ (Q : ℝ) ^ 100 :=
        one_le_pow₀ (by exact_mod_cast (by have := h.par.q_lower_bound.1; omega : 1 ≤ Q))
      by_cases hs : 0 ≤ log_three_times_bound_plus_house A.F + degree_dependent_constant A.F + threshold_H A.F n
      · nlinarith
      · linarith
    have cubic_bound : J ≤ J ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
    have e : J ^ 9 = J ^ 8 * J := pow_succ J 8
    nlinarith [mul_le_mul_of_nonneg_left h_j_ge_twenty (by positivity : (0 : ℝ) ≤ J ^ 8)]
  ·
    rw [house_pow_le_pow_house 4 (1 / 5) (by norm_num)]
    exact c_pow_four_le_fourier
  ·
    rw [house_pow_le_pow_house 5 (1 / 4) (by norm_num)]
    exact w_fourier_bound

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
