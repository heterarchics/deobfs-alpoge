import Proofs.matrix_mixing_variance

open scoped NNReal
noncomputable section
namespace bounded_height_framework_2.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds
open bounded_height_framework_2.schanuel_constants_2 (growth_parameters tower_monotonicity_hilbert_irreducibility_nullstellensatz inv_sq)

private theorem entropy_bound_under_lambda_J_constraints {s : Sc} {p : ℕ} {η : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 2 ≤ s.lam)
    (left_kernel_of_one_minus_eps : 768 * s.lam ^ 2 ≤ s.J) (hp : s.J ^ 10 ≤ p) : sieve_parameter_conditions p η s.lam := by
  have hJ1 : 1 ≤ s.J := by nlinarith
  have h_hp_exists : s.J ≤ p := (le_self_pow₀ hJ1 (by norm_num)).trans hp
  refine ⟨?_, h0, h4, hl, by nlinarith⟩
  exact_mod_cast (show (7 : ℝ) ≤ p by nlinarith)

private theorem binomial_entropy_root_inequality {s : Sc} (hl : 2 ≤ s.lam) (left_kernel_of_one_minus_eps : 768 * s.lam ^ 2 ≤ s.J) :
    16 * (s.s_eq_lam : ℝ) * √(Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J) ≤ 1 := by
  have j_squared_eq_neg_one : 0 < s.J := by nlinarith
  have hx0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 j_squared_eq_neg_one.le
  have hx : 2 * s.J⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one j_squared_eq_neg_one]; nlinarith
  have hH := modular_update_probability.bin_entropy_le_sqrt_modular_update_probability (q := 2 * s.J⁻¹ ^ 3) (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ s.J⁻¹ := Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ : s.J⁻¹ * s.J = 1 := inv_mul_cancel₀ j_squared_eq_neg_one.ne'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * s.J⁻¹ := by
    have : 2 * s.J⁻¹ ^ 3 * s.J = 2 * s.J⁻¹ ^ 2 := by rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])) (by positivity)
  have h_compat_2 : 768 * s.lam ^ 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one j_squared_eq_neg_one]; exact left_kernel_of_one_minus_eps
  rw [Sc.s_eq_lam, Real.coe_toNNReal _ (by linarith)]
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hy0]
  nlinarith

section Bounds
variable [K : growth_parameters] {n a : ℕ} {s : Sc}

private theorem polynomial_inequalities_for_d_D_L [hn : schanuel_constants_2.bounded_by_m (n : ℝ)] (h : pos_def_separated_adjoint_bounded n a s) :
    11 * (n : ℝ) + 4 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ∧ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2 ≤ s.lam ∧ 768 * s.lam ^ 2 ≤ s.J ∧
      (2 * s.J ^ 10) ^ (n + 3) * s.J ^ 20 ≤ s.lift_to_extended_index n 10 := by
  have ev {q : Sc → Prop} (hq : ∀ᶠ s' in schanuel_constants_2.good_filter, q s') : q s := schanuel_constants_2.eventually_iff_forall_good.1 hq s h.ok
  refine ⟨ev (schanuel_constants_2.eventually_c_le_t _ (schanuel_constants_2.bound_by_million_times_m_plus_one (by linarith [hn.le, K.m.cast_nonneg (α := ℝ)]))), ?_,
    ev (schanuel_constants_2.J_dominates_poly_in_lam 768 2 (schanuel_constants_2.bound_by_million (by norm_num)) (schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))),
    (ev (schanuel_constants_2.triple_bound_on_w_and_v n (C₀ := 10) (by norm_num))).2.2⟩
  simpa using ev (schanuel_constants_2.lam_dominates_poly_in_t 1 2 (schanuel_constants_2.bound_by_million (by norm_num)) (schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)))

private theorem eta_parameter_in_open_interval (h : pos_def_separated_adjoint_bounded n a s) (ht : 4 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s) :
    0 < offset_param n a s ∧ offset_param n a s < 1 / 4 := by
  have flat_subproperty_from_valuation_separation : 1 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s := by linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have house_pow_le_pow_house : tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ (2 * a) := pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by linarith [h.accuracy])
  have h_frac_simplify : (N_j_criterion n a s : ℝ) = 8 * n * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
  have height_of_pair_u_one : 16 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2 := by nlinarith
  have hA : 8 * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2 ≤ (N_j_criterion n a s : ℝ) := by rw [h_frac_simplify]; nlinarith
  have hq : 2 / (N_j_criterion n a s : ℝ) ≤ 1 / 64 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have he : inv_sq s = (tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2)⁻¹ := by rw [schanuel_constants_2.inv_sq, inv_pow]
  have coroot_commutes_with_other_e : inv_sq s ≤ 1 / 16 := by rw [he]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  refine ⟨add_pos (by rw [he]; positivity) (div_pos two_pos (by linarith)), ?_⟩
  rw [offset_param]; linarith

end Bounds

theorem base_point_existence_lattice_approximation_construction_2 : base_point_existence_lattice_approximation_construction_3 := by
  intro _ n a s _ _ h p
  obtain ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, left_kernel_of_one_minus_eps, hbase⟩ := polynomial_inequalities_for_d_D_L h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have galois_descent_main_group_action_analytic_chart_data : 4 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s := by linarith
  have hl : 2 ≤ s.lam := by nlinarith
  have hJ1 : 1 ≤ s.J := by nlinarith
  obtain ⟨hp1, hp2⟩ : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) ∧ ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2
  obtain ⟨hu0, eta_in_interval⟩ := eta_parameter_in_open_interval h galois_descent_main_group_action_analytic_chart_data
  have he : inv_sq s = (tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2)⁻¹ := by rw [schanuel_constants_2.inv_sq, inv_pow]
  have he0 : 0 < inv_sq s := by rw [he]; positivity
  have h_component_weight_4 : inv_sq s < 1 / 4 := by rw [he]; exact inv_lt_of_inv_lt₀ (by norm_num) (by nlinarith)
  have hP := entropy_bound_under_lambda_J_constraints hu0 eta_in_interval hl left_kernel_of_one_minus_eps hp1
  have h_mem_cast : (s.s_eq_lam : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hθ : (epsilon_bound_probabilistic_independence_bounds (offset_param n a s) s.lam : ℝ) = s.lam * (2 - offset_param n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  have hR : (epsilon_bound_v2 (offset_param n a s) s.lam : ℝ) = s.lam * (1 + offset_param n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  rw [h_mem_cast]
  refine ⟨⟨hP.prime_bound, ?_, ?_, ⟨?_, galois_descent_main_group_action_analytic_chart_data, ?_⟩, binomial_entropy_root_inequality hl left_kernel_of_one_minus_eps⟩, entropy_bound_under_lambda_J_constraints he0 h_component_weight_4 hl left_kernel_of_one_minus_eps hp1, hP, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, hθ, hR, h_mem_cast]
    push_cast; ring
  · rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [hθ, hR, h_mem_cast]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hp0 : 0 < ((p.1 : ℕ) : ℝ) := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    have nonvanishing_log_representation : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + 10 * tower_monotonicity_hilbert_irreducibility_nullstellensatz s :=
      calc Real.log ((p.1 : ℕ) : ℝ) ≤ Real.log (2 * s.J ^ 10) := Real.log_le_log hp0 hp2
        _ = Real.log 2 + 10 * Real.log s.J := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + 10 * tower_monotonicity_hilbert_irreducibility_nullstellensatz s := by linarith [Real.log_two_lt_d9, h.ok.2.2.2]
    calc (n : ℝ) * Real.log ((p.1 : ℕ) : ℝ) ≤ n * (1 + 10 * tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by gcongr
      _ ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2 := by nlinarith
  · nlinarith
  · have h_ineq_5 : 1 ≤ 2 * s.J ^ 10 := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    rw [Sc.weight_function_sieve_bilinear_intersection_axioms, pow_one]
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n ≤ (2 * s.J    ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp2 n
      _ ≤ (2 * s.J ^ 10) ^ (n + 3) * s.J   ^ 20 :=
        (pow_le_pow_right₀ h_ineq_5 (by omega)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ1))
      _ ≤ s.lift_to_extended_index n 10 := hbase
      _ ≤ (s.lift_to_extended_index n 10 : ℝ) + 2 := by linarith

end bounded_height_framework_2.E.lattice_approximation_construction
