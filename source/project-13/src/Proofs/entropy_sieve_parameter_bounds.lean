import Proofs.shear_variance_parameters
import Proofs.lattice_approximation_ladder

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds
open bounded_height_framework.schanuel_constants_2 (growth_parameters scale_param inv_sq)

private theorem entropy_bound_under_lambda_J_constraints {s : Sc} {p : ℕ} {η : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 2 ≤ s.lam)
    (left_kernel_of_one_minus_eps : 768 * s.lam ^ 2 ≤ s.J) (hp : s.J ^ 10 ≤ p) : sieve_parameter_conditions p η s.lam := by
  have hJ1 : 1 ≤ s.J := by nlinarith
  have h_hp_exists : s.J ≤ p := (le_self_pow₀ hJ1 (by norm_num)).trans hp
  refine ⟨?_, h0, h4, hl, by nlinarith⟩
  exact_mod_cast (show (7 : ℝ) ≤ p by nlinarith)

private theorem entropy_bound_for_large_sieve {s : Sc} (hl : 2 ≤ s.lam) (left_kernel_of_one_minus_eps : 768 * s.lam ^ 2 ≤ s.J) :
    16 * (s.s_eq_lam : ℝ) * √(Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J) ≤ 1 := by
  have j_squared_eq_neg_one : 0 < s.J := by nlinarith
  have hx0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 j_squared_eq_neg_one.le
  have hx : 2 * s.J⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one j_squared_eq_neg_one]; nlinarith
  have hH := modular_update_probability.bin_entropy_le_sqrt_modular_update_probability (q := 2 * s.J⁻¹ ^ 3) (by positivity)
      (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ s.J⁻¹ :=
      Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ : s.J⁻¹ * s.J = 1 := inv_mul_cancel₀ j_squared_eq_neg_one.ne'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * s.J⁻¹ := by
    have : 2 * s.J⁻¹ ^ 3 * s.J = 2 * s.J⁻¹ ^ 2 := by
      rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹]))
        (by positivity)
  have h_compat : 768 * s.lam ^ 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one j_squared_eq_neg_one]; exact left_kernel_of_one_minus_eps
  rw [Sc.s_eq_lam, Real.coe_toNNReal _ (by linarith)]
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hy0]
  nlinarith

section Bounds
variable [K : growth_parameters] {n a : ℕ} {s : Sc}

private theorem sieve_parameter_bounds_2 [hn : schanuel_constants_2.bounded_by_m (n : ℝ)] (h : valid_params_structure n a s) :
    11 * (n : ℝ) + 4 ≤ scale_param s ∧ scale_param s ^ 2 ≤ s.lam ∧ 768 * s.lam ^ 2 ≤ s.J ∧
      (2 * s.J ^ 10) ^ (n + 3) * s.J ^ 20 ≤ s.pair_def n 10 := by
  have ev {q : Sc → Prop} (hq : ∀ᶠ s' in schanuel_constants_2.sc_filter, q s') : q s :=
      schanuel_constants_2.sc_filter_eventually_iff.1 hq s h.ok
  refine ⟨ev (schanuel_constants_2.sc_t_lower_bound_eventually _ (schanuel_constants_2.bound_by_million_times_m_plus_one (by linarith [hn.le, K.m.cast_nonneg (α := ℝ)]))), ?_,
    ev (schanuel_constants_2.J_dominates_poly_in_lam 768 2 (schanuel_constants_2.bound_by_million (by norm_num)) (schanuel_constants_2.pair_lift_map (by intro _ _; omega))),
    (ev (schanuel_constants_2.combined_triple_inequality n (C₀ := 10) (by norm_num))).2.2⟩
  simpa using ev (schanuel_constants_2.lam_dominates_poly_in_t 1 2 (schanuel_constants_2.bound_by_million (by norm_num)) (schanuel_constants_2.pair_lift_map (by intro _ _; omega)))

private theorem eta_parameter_in_open_interval (h : valid_params_structure n a s) (ht : 4 ≤ scale_param s) :
    0 < offset_param n a s ∧ offset_param n a s < 1 / 4 := by
  have height_eq_one_when_in_ring : 1 ≤ scale_param s := by linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have house_pow_le_pow_house : scale_param s ^ 2 ≤ scale_param s ^ (2 * a) := pow_le_pow_right₀ height_eq_one_when_in_ring (by linarith [h.accuracy])
  have h_frac_simplify : (scaled_variance_param n a s : ℝ) = 8 * n * scale_param s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
  have height_of_pair_u_one : 16 ≤ scale_param s ^ 2 := by nlinarith
  have hA : 8 * scale_param s ^ 2 ≤ (scaled_variance_param n a s : ℝ) := by rw [h_frac_simplify]; nlinarith
  have hq : 2 / (scaled_variance_param n a s : ℝ) ≤ 1 / 64 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have he : inv_sq s = (scale_param s ^ 2)⁻¹ := by rw [schanuel_constants_2.inv_sq, inv_pow]
  have coroot_commutes_with_other_e : inv_sq s ≤ 1 / 16 := by rw [he]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  refine ⟨add_pos (by rw [he]; positivity) (div_pos two_pos (by linarith)), ?_⟩
  rw [offset_param]; linarith

end Bounds

theorem main_theorem_lattice_approximation_construction_5 : index_bound_condition_lattice_approximation_construction := by
  intro _ n a s _ _ h p
  obtain ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, left_kernel_of_one_minus_eps, hbase⟩ := sieve_parameter_bounds_2 h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have galois_descent_main_group_action_analytic_chart_data : 4 ≤ scale_param s := by linarith
  have hl : 2 ≤ s.lam := by nlinarith
  have hJ1 : 1 ≤ s.J := by nlinarith
  obtain ⟨hp1, hp2⟩ : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) ∧ ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2
  obtain ⟨hu0, eta_in_interval⟩ := eta_parameter_in_open_interval h galois_descent_main_group_action_analytic_chart_data
  have he : inv_sq s = (scale_param s ^ 2)⁻¹ := by rw [schanuel_constants_2.inv_sq, inv_pow]
  have he0 : 0 < inv_sq s := by rw [he]; positivity
  have h_component_weight_3 : inv_sq s < 1 / 4 := by rw [he]; exact inv_lt_of_inv_lt₀ (by norm_num) (by nlinarith)
  have hP := entropy_bound_under_lambda_J_constraints hu0 eta_in_interval hl left_kernel_of_one_minus_eps hp1
  have h_mem_cast : (s.s_eq_lam : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hθ : (epsilon_bound_probabilistic_independence_bounds (offset_param n a s) s.lam : ℝ) = s.lam * (2 - offset_param n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  have hR : (epsilon_bound_v2 (offset_param n a s) s.lam : ℝ) = s.lam * (1 + offset_param n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  rw [h_mem_cast]
  refine ⟨⟨hP.prime_bound, ?_, ?_, ⟨?_, galois_descent_main_group_action_analytic_chart_data, ?_⟩, entropy_bound_for_large_sieve hl left_kernel_of_one_minus_eps⟩, entropy_bound_under_lambda_J_constraints he0 h_component_weight_3 hl left_kernel_of_one_minus_eps hp1, hP, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, hθ, hR, h_mem_cast]
    push_cast; ring
  · rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [hθ, hR, h_mem_cast]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hp0 : 0 < ((p.1 : ℕ) : ℝ) := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    have nonvanishing_log_representation : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + 10 * scale_param s :=
      calc Real.log ((p.1 : ℕ) : ℝ) ≤ Real.log (2 * s.J ^ 10) := Real.log_le_log hp0 hp2
        _ = Real.log 2 + 10 * Real.log s.J := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + 10 * scale_param s := by linarith [Real.log_two_lt_d9, h.ok.2.2.2]
    calc (n : ℝ) * Real.log ((p.1 : ℕ) : ℝ) ≤ n * (1 + 10 * scale_param s) := by gcongr
      _ ≤ scale_param s ^ 2 := by nlinarith
  · nlinarith
  · have h_ineq_4 : 1 ≤ 2 * s.J ^ 10 := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    rw [Sc.S_bound, pow_one]
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n ≤ (2 * s.J    ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp2 n
      _ ≤ (2 * s.J ^ 10) ^ (n + 3) * s.J   ^ 20 :=
        (pow_le_pow_right₀ h_ineq_4 (by omega)).trans
            (le_mul_of_one_le_right (by    positivity) (one_le_pow₀ hJ1))
      _ ≤ s.pair_def n 10 := hbase
      _ ≤ (s.pair_def n 10 : ℝ) + 2 := by linarith

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds
open bounded_height_framework.schanuel_constants_2 (growth_parameters scale_param inv_sq scaled_lambda)

private theorem lipschitz_on_unit_interval {η η' : ℝ} (h0 : 0 ≤ η) (hle : η ≤ η') (h1 : η' ≤ 1) :
    eval_option_pl_u η' - eval_option_pl_u η ≤ η' - η := by
  have hA : 0 < 1 + η / 2 := by linarith
  have hB : 0 < 1 - η / 4 := by linarith
  have hA' : 0 < 1 + η' / 2 := by linarith
  have hB' : 0 < 1 - η' / 4 := by linarith
  unfold eval_option_pl_u
  rw [← Real.log_div (div_pos hA' hB').ne' (div_pos hA hB).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (div_pos hA' hB') (div_pos hA hB))).trans ?_
  rw [div_div_div_eq, sub_le_iff_le_add, div_le_iff₀ (mul_pos hB' hA)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hle) h0) (by linarith : (0 : ℝ) ≤ 4 - η'),
    mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 h1)]

private theorem le_eta {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : eval_option_pl_u η ≤ η := by
  have h := lipschitz_on_unit_interval le_rfl h0 h1
  simpa [eval_option_pl_u] using h

section Bounds
variable [K : growth_parameters] {n a : ℕ} {s : Sc}

private theorem sieve_lower_bound_cubic [hn : schanuel_constants_2.bounded_by_m (n : ℝ)] (h : valid_params_structure n a s) : 10 ^ 6 * ((n : ℝ) + 1) ^ 3 ≤
    scale_param s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold growth_parameters.T
  gcongr

private theorem lower_bound_on_s_via_schanuel_constants [schanuel_constants_2.bounded_by_m (n : ℝ)] (h : valid_params_structure n a s) : 10 ^ 6 * ((n : ℝ) + 1) ≤
    scale_param s := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith [sieve_lower_bound_cubic h]

private theorem upper_bound_by_sJ [schanuel_constants_2.bounded_by_m (n : ℝ)] (h : valid_params_structure n a s) : scale_param s ≤ s.J := by
  have ht : 1 ≤ scale_param s := by linarith [lower_bound_on_s_via_schanuel_constants h, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have implies_hecke_eigenvec_and_sl2_triple_3 : K.al ≠ 0 := by have := h.exponent; omega
  have hl : scale_param s ≤ s.lam := (le_self_pow₀ ht implies_hecke_eigenvec_and_sl2_triple_3).trans h.ok.2.1
  have hbe : K.be ≠ 0 := by have := K.h_be_lower_bound; omega
  exact hl.trans ((le_self_pow₀ (ht.trans hl) hbe).trans h.ok.2.2.1)

private theorem formula_lattice_approximation_construction (h : 0 ≤ scale_param s) : (scaled_variance_param n a s : ℝ) = 8 * n * scale_param s ^ (2 * a) :=
  Real.coe_toNNReal _ (by positivity)

omit K in
private theorem doubling_growth_inequality (left_kernel_of_one_minus_eps : 6 ≤ s.J) (k : ℕ) : 2 * (s.S_bound n 10 k : ℝ) * s.J ^ 45 ≤
    s.S_bound n 10 (k + 1) := by
  simp only [Sc.S_bound]
  push_cast
  have hJ1 : 1 ≤ s.J := by linarith
  have hB : s.J ^ 60 ≤ (s.pair_def n 10 : ℝ) := by
    refine (pow_le_pow_right₀ hJ1 (show 60 ≤ (n + 4) * 10 + 20 by omega)).trans ?_
    simp only [Sc.pair_def]
    exact Nat.le_ceil _
  have hX : 1 ≤ (s.pair_def n 10 : ℝ) ^ k := one_le_pow₀ ((one_le_pow₀ hJ1).trans hB)
  have hY : 0 ≤ s.J ^ 45 := by positivity
  have linear_bound_sq : 6 ≤ s.J ^ 15 := left_kernel_of_one_minus_eps.trans (le_self_pow₀ hJ1 (by norm_num))
  have h1 : 6 * ((s.pair_def n 10 : ℝ) ^ k * s.J ^ 45) ≤ (s.pair_def n 10 : ℝ) ^ k * s.pair_def n 10 := by
    have : s.J ^ 60 = s.J ^ 45 * s.J ^ 15 := by rw [← pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ (s.pair_def n 10 : ℝ) ^ k),
      mul_le_mul_of_nonneg_left linear_bound_sq (mul_nonneg (by linarith : (0 : ℝ) ≤ (s.pair_def n 10 : ℝ) ^ k) hY)]
  have h2 : s.J ^ 45 ≤ (s.pair_def n 10 : ℝ) ^ k * s.J ^ 45 := by nlinarith
  calc 2 * ((s.pair_def n 10 : ℝ) ^ k + 2) * s.J ^ 45 =
        2 * ((s.pair_def n 10 : ℝ) ^ k * s.J ^ 45) + 4 * s.J ^ 45 := by ring
    _ ≤ (s.pair_def n 10 : ℝ) ^ k * s.pair_def n 10 := by linarith
    _ ≤ (s.pair_def n 10 : ℝ) ^ (k + 1) + 2 := by rw [pow_succ]; linarith

omit K in
private theorem polynomial_power_inequality_witt_vector_valuation_filtration_3 (left_kernel_of_one_minus_eps : 3 ≤ s.J) :
    (size n s 0 : ℝ) ≤ s.J ^ ((10 * n + 61) * (3 * n + 51) + 1) := by
  have hJ1 : 1 ≤ s.J := by linarith
  simp only [size, Sc.S_bound, Nat.sub_zero]
  push_cast
  have hb : (s.pair_def n 10 : ℝ) ≤ s.J ^ (10 * n + 61) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20))
    have h2 : (1 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20) := one_le_pow₀ hJ1
    have h3 : s.J ^ (10 * n + 61) = s.J ^ ((n + 4) * 10 + 20) * s.J := by
      rw [← pow_succ]; ring_nf
    simp only [Sc.pair_def] at *
    nlinarith
  have corollary_Q : (0 : ℝ) ≤ s.pair_def n 10 := Nat.cast_nonneg _
  have hp : (s.pair_def n 10 : ℝ) ^ (3 * n + 51) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) :=
      pow_le_pow_left₀ corollary_Q hb _
  have hq : (1 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps
      (by linarith : (0 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51))]

end Bounds

theorem base_parameter_bounds_under_tightness : base_parameter_bounds := by
  intro K n a s hn _ h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have main_result_with_hypotheses_padic_matrix_lie_algebra := lower_bound_on_s_via_schanuel_constants h
  have height_eq_one_when_in_ring : 1 ≤ scale_param s := by linarith
  have height_of_finite_family_nonneg : 0 < scale_param s := by linarith
  have left_kernel_of_one_minus_eps := upper_bound_by_sJ h
  have h_frac_simplify := formula_lattice_approximation_construction (n := n) (a := a) (s := s) height_of_finite_family_nonneg.le
  have hpa : 1 ≤ scale_param s ^ (2 * a) := one_le_pow₀ height_eq_one_when_in_ring
  have height_of_pair_u_one : scale_param s ≤ scale_param s ^ 2 := le_self_pow₀ height_eq_one_when_in_ring (by norm_num)
  have h_nonneg_9 : 0 ≤ inv_sq s := by unfold bounded_height_framework.schanuel_constants_2.inv_sq; positivity
  have hinv : (scale_param s)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ height_of_finite_family_nonneg (by norm_num)]; linarith
  have inv_log_sq_bound : inv_sq s ≤ 1 / 4 := by
    unfold bounded_height_framework.schanuel_constants_2.inv_sq
    calc (scale_param s)⁻¹ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 height_of_finite_family_nonneg.le) hinv 2
      _ = 1 / 4 := by norm_num
  have bound_monotone_exponent : n * (offset_param n a s - inv_sq s) = scaled_lambda s a ^ 2 / 4 := by
    rw [offset_param, h_frac_simplify]; unfold bounded_height_framework.schanuel_constants_2.scaled_lambda; simp only [inv_pow]; field_simp; ring
  have hga : 0 ≤ offset_param n a s - inv_sq s := by
    rw [offset_param, h_frac_simplify]; simp only [add_sub_cancel_left]; positivity
  have positive_definite_lattice_reduction_holds : scaled_lambda s a ^ 2 ≤ 1 := by
    unfold bounded_height_framework.schanuel_constants_2.scaled_lambda
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have h_update_col : offset_param n a s - inv_sq s ≤ 1 / 4 := by
    have : n * (offset_param n a s - inv_sq s) ≤ 1 / 4 := by rw [bound_monotone_exponent]; linarith
    nlinarith
  have quadratic_form_real_part_nonnegativity : (n : ℝ) * inv_sq s ≤ 1 / 2 := by
    unfold bounded_height_framework.schanuel_constants_2.inv_sq
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hP : (4 * a + 4) * (n + 1) + 1 = 2 * ((2 * a + 2) * (n + 1)) + 1 := by ring
  have eigenvalue_ratio : scale_param s * sqrt_expression_nr n a s = ((scale_param s)⁻¹ ^ ((2 * a + 2) * (n + 1))) ^ 2 := by
    rw [sqrt_expression_nr]; unfold bounded_height_framework.schanuel_constants_2.scaled_lambda; rw [hP]; simp only [inv_pow]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k => doubling_growth_inequality (by linarith) k, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_one, h_frac_simplify]; nlinarith
  · rw [h_frac_simplify, power_param, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 1616 * (n : ℝ) ≤ scale_param s ^ 2 by linarith)
      (show (0 : ℝ) ≤ scale_param s ^ (2 * a) by positivity)]
  · have hl : scale_param s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
      (pow_le_pow_right₀ height_eq_one_when_in_ring h.exponent).trans h.ok.2.1
    have he : scale_param s ^ 6 = sqrt_expression_nr n a s ^ 3 * scale_param s ^ ((12 * a + 12) * (n + 1) + 9) := by
      rw [sqrt_expression_nr]; unfold bounded_height_framework.schanuel_constants_2.scaled_lambda; simp only [inv_pow]; field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hl (by rw [sqrt_expression_nr]; unfold bounded_height_framework.schanuel_constants_2.scaled_lambda; positivity)
  · rw [eigenvalue_ratio, Real.sqrt_sq (by positivity), power_param, ← pow_mul, ← mul_pow, mul_inv_cancel₀ height_of_finite_family_nonneg.ne',
        one_pow]
  · rw [← bound_monotone_exponent]
    exact mul_le_mul_of_nonneg_left (lipschitz_on_unit_interval h_nonneg_9 (by linarith) (by linarith)) (by linarith)
  · have h1 := le_eta (η := offset_param n a s) (by linarith) (by linarith)
    nlinarith
  · have hs := polynomial_power_inequality_witt_vector_valuation_filtration_3 (n := n) (s := s) (by linarith)
    have hpos : (0 : ℝ) < size n s 0 := by
      have := Sc.sc_lower_bound_sc_parameter_definitions s n 10 (3 * n + 51 - 0); simp only [size]; positivity
    have nonvanishing_log_representation := (Real.log_le_log hpos hs).trans_eq (Real.log_pow _ _)
    have hM : (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * Real.log s.J ≤
        (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * scale_param s :=
      mul_le_mul_of_nonneg_left h.ok.2.2.2 (Nat.cast_nonneg _)
    push_cast at hM nonvanishing_log_representation
    have coefficients_realizable_as_mvpolynomials : 400 * (n : ℝ) * ((10 * n + 61) * (3 * n + 51) + 1) ≤ scale_param s := by
      have := sieve_lower_bound_cubic h
      nlinarith [mul_nonneg (mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg) n.cast_nonneg,
        mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg]
    calc 400 * (n : ℝ) * Real.log (size n s 0 : ℝ)
        ≤ 400 * n * (((10 * n + 61) * (3 * n + 51) + 1) * scale_param s) := by
          gcongr; linarith
      _ = 400 * n * ((10 * n + 61) * (3 * n + 51) + 1) * scale_param s := by ring
      _ ≤ scale_param s * scale_param s := by gcongr
      _ = scale_param s ^ 2 := by ring

end bounded_height_framework.E.lattice_approximation_construction

end

end

noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem independent_transform_existence : indep_local_factorization := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.shifted_pair h.2.1).shifted_pair hE
  have formal_derivative_coeffwise : DependsOn T (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have single_derivation : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have h_depends_on : DependsOn (shifted_pair E T) (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', exists_independent_single_family, hσ⟩ := exists_disjoint_renaming I ∅
  have h_dep_4 : DependsOn (loc_rename σ Z) (I' : Set pair_index_type_entropy_decomposition_determinant) := by
    simpa using hσ.depends_on_renaming_transfer (Finset.disjoint_empty_left _) (Z := Z) (by simpa using single_derivation)
  have disjoint_spans_preserved : Disjoint I I' := (exists_independent_single_family.mono_right Finset.subset_union_left).symm
  have law : vector_disagreement_negligible (shifted_pair T (loc_rename σ Z)) (shifted_pair T Z) :=
    independent_family_measure.independent_pair_equivalence (indep_of_disjoint_supports_probabilistic_independence_bounds formal_derivative_coeffwise h_dep_4 disjoint_spans_preserved) h (fun _ => rfl)
      (independent_family_measure.local_transform_preserves_independence h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.shifted_pair (h.2.1.loc_rename σ)) (h.1.shifted_pair h.2.1) law
  have hT : loc_rename g T = T := congrArg (fun W ω => (W ω).1) hg
  have morphism_evaluation_at_points : loc_rename g (loc_rename σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (indep_of_disjoint_supports_probabilistic_independence_bounds h_depends_on h_dep_4 disjoint_spans_preserved).loc_rename g
  rwa [show loc_rename g (shifted_pair E T) = shifted_pair (loc_rename g E) (loc_rename g T) from rfl, hT, morphism_evaluation_at_points] at key

end bounded_height_framework.E.lattice_approximation_construction

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space

namespace ball_measurable

variable {p : ℕ} [Fact p.Prime] [NeZero p] {weight_bracket_coefficients : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {lam η : ℝ}

theorem ball_is_measurable (S : dense_embedding_data weight_bracket_coefficients n lam η) (r : weight_bracket_coefficients.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.map_2 y) ≤ e) : closed_convex_nonempty {v : S.W.M.F | dist r (S.map_2 v) ≤ e} := by
  have iso : Isometry S.map_2 := finite_strict_complete_distance.isometry_is_isometry S.φ S.log_cubed_bound
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [isometry_preserves_geodesic_convex_geometry_busemann iso a b ht]
  have cn := convex_combination_distance_bound_convex_geometry_busemann_2 (S.map_2 a) (S.map_2 b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (is_isometric_embedding_convex_comb (S.map_2 a) (S.map_2 b) t) ^ 2 ≤ e ^ 2 := by
    have property_B_monotone_in_R := pow_le_pow_left₀ dist_nonneg ha 2
    have eval_sum_poly := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.map_2 a) (S.map_2 b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end ball_measurable

theorem metric_space_measurable_balls : ball_measurable := by
  intro p _ _ weight_bracket_coefficients n lam η e Γ Δ S Z T y r morphism_evaluation_at_points hT hy h
  obtain ⟨I, hI⟩ := morphism_evaluation_at_points
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hT
  have one : dist r (S.map_2 y) ≤ e := by simpa using h 1 rfl
  exact renaming_stabilizer_and_projections.depends_on_membership_transfer (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.atom_in_empty_support left_kernel_of_one_minus_eps).mono Finset.subset_union_right)
    (ball_measurable.ball_is_measurable S r one) fun g _ hg _ _ => h g hg

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation entropy_decomposition_determinant.probabilistic_independence_bounds.renaming_stabilizer_and_projections normed_smul_metric_space

private theorem shift_commutativity {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Γ Δ : Type}
    [Fintype Γ]
    {x y : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y) {A D : product_finite_type → Γ} {Z : product_finite_type → Δ}
    {z : W.M.F} (hz : stabilizer_of_fixed_point Z z) (t : independent_pair_structure A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.flat_implies t.proper_action_data).mono (relation_left_projection A Z)
  have cubic_polynomial_log_height_main_inequality := hz.mono (relation_right_projection A Z)
  have n := hy.top_and_satisfy D t.proper_action_data_2
  have successor_x := hy.eqv.flat_implies t.proper_action_data_2
  exact ⟨by rw [(isometry_and_assoc_independent t.indep_pair_D_vs_AD_Z n successor_x fx cubic_polynomial_log_height_main_inequality).2, add2_comm (y D)],
    by rw [add2_comm (x A), (isometry_and_assoc_independent t.indep_pair_D_vs_AD_Z n successor_x cubic_polynomial_log_height_main_inequality fx).2]⟩

private theorem shift_perturbation_bound {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Γ Δ : Type}
    [Fintype Γ]
    [AddCommGroup Γ] {x y : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y) {A D : product_finite_type → Γ} {Z : product_finite_type → Δ}
    {z : W.M.F} {a : ℝ} (hz : stabilizer_of_fixed_point Z z) (h : pairwise_approximate_independence a x y) (t : independent_pair_structure A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(shift_commutativity hx hy hz (t.left Prod.fst)).1, (shift_commutativity hx hy hz t).1]
  exact (boxop_contractive_left _ _ _).trans (h _ _ t.bool_generator)

private theorem shift_function_perturbation_bound {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]
    {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y) {A D : product_finite_type → Γ} {Z : product_finite_type → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : stabilizer_of_fixed_point Z z) (h : approximate_independence_bound b y Z f z) (t : independent_pair_structure A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(shift_commutativity hx hy hz (t.right f)).2, (shift_commutativity hx hy hz t).2]
  exact (boxop_contractive_left _ _ _).trans (h _ t.proper_action_data_2 t.derivation_poly_independence_multi)

theorem equivalence_distance_composition_lattice_approximation_construction_3 : equivalence_distance_composition_lattice_approximation_construction_2 := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := exists_complement_independent_pair hE hi
  have sum_type_reassoc : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) :=
      funext fun _ => by abel
  have f₁ : stabilizer_of_fixed_point (shifted_pair E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.flat_implies (shift hE hi f).1).mono (relation_composition_right (fun q : Γ × Δ => q.1 + f q.2) (shifted_pair E Z))
  have cubic_polynomial_log_height_main_inequality := hz.mono (relation_right_projection E Z)
  rw [← (isometry_and_assoc_independent t.indep_pair_D_vs_AD_Z (hy.top_and_satisfy D t.proper_action_data_2) (hy.eqv.flat_implies t.proper_action_data_2) ((config_range_nonempty_closed _).1.box _ f₁ _ cubic_polynomial_log_height_main_inequality)
    ((config_range_nonempty_closed _).1.box _ ((hx.flat_implies hE).mono (relation_left_projection E Z)) _ cubic_polynomial_log_height_main_inequality)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    shift_perturbation_bound hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    shift_function_perturbation_bound hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    shift_perturbation_bound hx hy hz h (t.right f)
  have s₄ := shift_function_perturbation_bound hx hy hz h' t (x := x) (A := E)
  rw [sum_type_reassoc] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
        (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end bounded_height_framework.E.lattice_approximation_construction

end

end
