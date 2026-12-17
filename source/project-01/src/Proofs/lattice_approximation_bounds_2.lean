import Proofs.matrix_mixing_variance

open scoped NNReal
noncomputable section
namespace bounded_height_framework_2.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds
open bounded_height_framework_2.schanuel_constants_2 (growth_parameters tower_monotonicity_hilbert_irreducibility_nullstellensatz inv_sq scaled_lambda)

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

private theorem lower_bound_cubic_lattice_approximation_construction [hn : schanuel_constants_2.bounded_by_m (n : ℝ)] (h : pos_def_separated_adjoint_bounded n a s) : 10 ^ 6 * ((n : ℝ) + 1) ^ 3 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold growth_parameters.T
  gcongr

private theorem lower_bound_linear_lattice_approximation_construction [schanuel_constants_2.bounded_by_m (n : ℝ)] (h : pos_def_separated_adjoint_bounded n a s) : 10 ^ 6 * ((n : ℝ) + 1) ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith [lower_bound_cubic_lattice_approximation_construction h]

private theorem upper_bound_by_sJ [schanuel_constants_2.bounded_by_m (n : ℝ)] (h : pos_def_separated_adjoint_bounded n a s) : tower_monotonicity_hilbert_irreducibility_nullstellensatz s ≤ s.J := by
  have ht : 1 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s := by linarith [lower_bound_linear_lattice_approximation_construction h, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have implies_hecke_eigenvec_and_sl2_triple_3 : K.al ≠ 0 := by have := h.exponent; omega
  have hl : tower_monotonicity_hilbert_irreducibility_nullstellensatz s ≤ s.lam := (le_self_pow₀ ht implies_hecke_eigenvec_and_sl2_triple_3).trans h.ok.2.1
  have hbe : K.be ≠ 0 := by have := K.h_be_lower_bound; omega
  exact hl.trans ((le_self_pow₀ (ht.trans hl) hbe).trans h.ok.2.2.1)

private theorem formula_lattice_approximation_construction (h : 0 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s) : (N_j_criterion n a s : ℝ) = 8 * n * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ (2 * a) :=
  Real.coe_toNNReal _ (by positivity)

omit K in
private theorem growth_bound_lattice_approximation_construction (left_kernel_of_one_minus_eps : 6 ≤ s.J) (k : ℕ) : 2 * (s.weight_function_sieve_bilinear_intersection_axioms n 10 k : ℝ) * s.J ^ 45 ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (k + 1) := by
  simp only [Sc.weight_function_sieve_bilinear_intersection_axioms]
  push_cast
  have hJ1 : 1 ≤ s.J := by linarith
  have hB : s.J ^ 60 ≤ (s.lift_to_extended_index n 10 : ℝ) := by
    refine (pow_le_pow_right₀ hJ1 (show 60 ≤ (n + 4) * 10 + 20 by omega)).trans ?_
    simp only [Sc.lift_to_extended_index]
    exact Nat.le_ceil _
  have hX : 1 ≤ (s.lift_to_extended_index n 10 : ℝ) ^ k := one_le_pow₀ ((one_le_pow₀ hJ1).trans hB)
  have hY : 0 ≤ s.J ^ 45 := by positivity
  have linear_bound_sq : 6 ≤ s.J ^ 15 := left_kernel_of_one_minus_eps.trans (le_self_pow₀ hJ1 (by norm_num))
  have h1 : 6 * ((s.lift_to_extended_index n 10 : ℝ) ^ k * s.J ^ 45) ≤ (s.lift_to_extended_index n 10 : ℝ) ^ k * s.lift_to_extended_index n 10 := by
    have : s.J ^ 60 = s.J ^ 45 * s.J ^ 15 := by rw [← pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ (s.lift_to_extended_index n 10 : ℝ) ^ k),
      mul_le_mul_of_nonneg_left linear_bound_sq (mul_nonneg (by linarith : (0 : ℝ) ≤ (s.lift_to_extended_index n 10 : ℝ) ^ k) hY)]
  have h2 : s.J ^ 45 ≤ (s.lift_to_extended_index n 10 : ℝ) ^ k * s.J ^ 45 := by nlinarith
  calc 2 * ((s.lift_to_extended_index n 10 : ℝ) ^ k + 2) * s.J ^ 45 = 2 * ((s.lift_to_extended_index n 10 : ℝ) ^ k * s.J ^ 45) + 4 * s.J ^ 45 := by ring
    _ ≤ (s.lift_to_extended_index n 10 : ℝ) ^ k * s.lift_to_extended_index n 10 := by linarith
    _ ≤ (s.lift_to_extended_index n 10 : ℝ) ^ (k + 1) + 2 := by rw [pow_succ]; linarith

omit K in
private theorem polynomial_power_inequality_witt_vector_valuation_filtration_3 (left_kernel_of_one_minus_eps : 3 ≤ s.J) :
    (size n s 0 : ℝ) ≤ s.J ^ ((10 * n + 61) * (3 * n + 51) + 1) := by
  have hJ1 : 1 ≤ s.J := by linarith
  simp only [size, Sc.weight_function_sieve_bilinear_intersection_axioms, Nat.sub_zero]
  push_cast
  have hb : (s.lift_to_extended_index n 10 : ℝ) ≤ s.J ^ (10 * n + 61) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20))
    have h2 : (1 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20) := one_le_pow₀ hJ1
    have h3 : s.J ^ (10 * n + 61) = s.J ^ ((n + 4) * 10 + 20) * s.J := by
      rw [← pow_succ]; ring_nf
    simp only [Sc.lift_to_extended_index] at *
    nlinarith
  have corollary_Q : (0 : ℝ) ≤ s.lift_to_extended_index n 10 := Nat.cast_nonneg _
  have hp : (s.lift_to_extended_index n 10 : ℝ) ^ (3 * n + 51) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := pow_le_pow_left₀ corollary_Q hb _
  have hq : (1 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (by linarith : (0 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51))]

end Bounds

theorem parameter_constraints_base_case : parameter_constraints_lattice_approximation_construction := by
  intro K n a s hn _ h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have main_result_with_hypotheses_padic_matrix_lie_algebra := lower_bound_linear_lattice_approximation_construction h
  have flat_subproperty_from_valuation_separation : 1 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s := by linarith
  have height_of_finite_family_nonneg : 0 < tower_monotonicity_hilbert_irreducibility_nullstellensatz s := by linarith
  have left_kernel_of_one_minus_eps := upper_bound_by_sJ h
  have h_frac_simplify := formula_lattice_approximation_construction (n := n) (a := a) (s := s) height_of_finite_family_nonneg.le
  have hpa : 1 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ (2 * a) := one_le_pow₀ flat_subproperty_from_valuation_separation
  have height_of_pair_u_one : tower_monotonicity_hilbert_irreducibility_nullstellensatz s ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2 := le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num)
  have h_nonneg_23 : 0 ≤ inv_sq s := by unfold bounded_height_framework_2.schanuel_constants_2.inv_sq; positivity
  have hinv : (tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ height_of_finite_family_nonneg (by norm_num)]; linarith
  have inv_log_sq_bound : inv_sq s ≤ 1 / 4 := by
    unfold bounded_height_framework_2.schanuel_constants_2.inv_sq
    calc (tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 height_of_finite_family_nonneg.le) hinv 2
      _ = 1 / 4 := by norm_num
  have homogeneous_poly_norm_bound_variety_ideal_tools : n * (offset_param n a s - inv_sq s) = scaled_lambda s a ^ 2 / 4 := by
    rw [offset_param, h_frac_simplify]; unfold bounded_height_framework_2.schanuel_constants_2.scaled_lambda; simp only [inv_pow]; field_simp; ring
  have hga : 0 ≤ offset_param n a s - inv_sq s := by
    rw [offset_param, h_frac_simplify]; simp only [add_sub_cancel_left]; positivity
  have positive_definite_lattice_reduction_holds : scaled_lambda s a ^ 2 ≤ 1 := by
    unfold bounded_height_framework_2.schanuel_constants_2.scaled_lambda
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have h_update_col : offset_param n a s - inv_sq s ≤ 1 / 4 := by
    have : n * (offset_param n a s - inv_sq s) ≤ 1 / 4 := by rw [homogeneous_poly_norm_bound_variety_ideal_tools]; linarith
    nlinarith
  have quadratic_form_real_part_nonnegativity : (n : ℝ) * inv_sq s ≤ 1 / 2 := by
    unfold bounded_height_framework_2.schanuel_constants_2.inv_sq
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hP : (4 * a + 4) * (n + 1) + 1 = 2 * ((2 * a + 2) * (n + 1)) + 1 := by ring
  have eigenvalue_ratio : tower_monotonicity_hilbert_irreducibility_nullstellensatz s * sqrt_expression_nr n a s = ((tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ^ ((2 * a + 2) * (n + 1))) ^ 2 := by
    rw [sqrt_expression_nr]; unfold bounded_height_framework_2.schanuel_constants_2.scaled_lambda; rw [hP]; simp only [inv_pow]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k => growth_bound_lattice_approximation_construction (by linarith) k, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_one, h_frac_simplify]; nlinarith
  · rw [h_frac_simplify, modified_energy_functional, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 1616 * (n : ℝ) ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2 by linarith)
      (show (0 : ℝ) ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ (2 * a) by positivity)]
  · have hl : tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
      (pow_le_pow_right₀ flat_subproperty_from_valuation_separation h.exponent).trans h.ok.2.1
    have he : tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 6 = sqrt_expression_nr n a s ^ 3 * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ ((12 * a + 12) * (n + 1) + 9) := by
      rw [sqrt_expression_nr]; unfold bounded_height_framework_2.schanuel_constants_2.scaled_lambda; simp only [inv_pow]; field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hl (by rw [sqrt_expression_nr]; unfold bounded_height_framework_2.schanuel_constants_2.scaled_lambda; positivity)
  · rw [eigenvalue_ratio, Real.sqrt_sq (by positivity), modified_energy_functional, ← pow_mul, ← mul_pow, mul_inv_cancel₀ height_of_finite_family_nonneg.ne', one_pow]
  · rw [← homogeneous_poly_norm_bound_variety_ideal_tools]
    exact mul_le_mul_of_nonneg_left (lipschitz_on_unit_interval h_nonneg_23 (by linarith) (by linarith)) (by linarith)
  · have h1 := le_eta (η := offset_param n a s) (by linarith) (by linarith)
    nlinarith
  · have hs := polynomial_power_inequality_witt_vector_valuation_filtration_3 (n := n) (s := s) (by linarith)
    have hpos : (0 : ℝ) < size n s 0 := by
      have := Sc.sc_lower_bound_sc_parameter_definitions s n 10 (3 * n + 51 - 0); simp only [size]; positivity
    have nonvanishing_log_representation := (Real.log_le_log hpos hs).trans_eq (Real.log_pow _ _)
    have hM : (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * Real.log s.J ≤
        (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * tower_monotonicity_hilbert_irreducibility_nullstellensatz s :=
      mul_le_mul_of_nonneg_left h.ok.2.2.2 (Nat.cast_nonneg _)
    push_cast at hM nonvanishing_log_representation
    have coefficients_realizable_as_mvpolynomials : 400 * (n : ℝ) * ((10 * n + 61) * (3 * n + 51) + 1) ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s := by
      have := lower_bound_cubic_lattice_approximation_construction h
      nlinarith [mul_nonneg (mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg) n.cast_nonneg,
        mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg]
    calc 400 * (n : ℝ) * Real.log (size n s 0 : ℝ)
        ≤ 400 * n * (((10 * n + 61) * (3 * n + 51) + 1) * tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by
          gcongr; linarith
      _ = 400 * n * ((10 * n + 61) * (3 * n + 51) + 1) * tower_monotonicity_hilbert_irreducibility_nullstellensatz s := by ring
      _ ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s * tower_monotonicity_hilbert_irreducibility_nullstellensatz s := by gcongr
      _ = tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2 := by ring

end bounded_height_framework_2.E.lattice_approximation_construction
