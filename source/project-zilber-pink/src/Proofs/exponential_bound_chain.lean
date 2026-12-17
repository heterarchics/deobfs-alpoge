import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.sieve_parameter_context
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.structure_lt_m

theorem exp_bound_by_half_power {J t k x : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J) (ht : 3 ≤ t) (hk : k ≤ t)
    (exp_nilpotent_intertiner : Real.exp (-t) ≤ J⁻¹) (hx : x ≤ -t ^ 2) : k * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have j_squared_eq_neg_one : 0 < J := by linarith
  have h1 : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ left_kernel_of_one_minus_eps
  have kernel_preservation_bounded_height_polynomials_and_eigenform_existence : 0 ≤ J⁻¹ := inv_nonneg.2 j_squared_eq_neg_one.le
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le left_kernel_of_one_minus_eps (by norm_num)
  have e0 := (Real.exp_pos (-t)).le
  calc k * Real.exp x ≤ t * Real.exp x := mul_le_mul_of_nonneg_right hk (Real.exp_pos x).le
    _ ≤ t * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (t * Real.exp (-t)) * (Real.exp (-t) * Real.exp (-t)) := by ring
    _ ≤ 1 * (J⁻¹ * J⁻¹) := mul_le_mul h2 (mul_le_mul exp_nilpotent_intertiner exp_nilpotent_intertiner e0 kernel_preservation_bounded_height_polynomials_and_eigenform_existence) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3

theorem ht_bound_by_three_half_power {J : ℝ} (left_kernel_of_one_minus_eps : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have j_squared_eq_neg_one : 0 < J := by linarith
  have e : ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [ht]
  rw [e]
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add j_squared_eq_neg_one, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  rw [h32]
  nlinarith

theorem log_quadratic_bound_main_implication_chain_2 {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (from_membership : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (t_pow_bound_2 : t ^ 30 ≤ J ^ (1 / 10 : ℝ)) (exp_nilpotent_intertiner : Real.exp (-t) ≤ J⁻¹)
    (left_kernel_of_one_minus_eps : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
  have j_squared_eq_neg_one : 0 < J := by linarith
  set w := J ^ (1 / 10 : ℝ) with hw
  have j_eq_formula : J = w ^ 10 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul j_squared_eq_neg_one.le]
    norm_num
  have main_hypothesis_bundle_instance : 1 ≤ t := by linarith
  have height_of_pair_u_one : t ^ 2 ≤ w := (pow_le_pow_right₀ main_hypothesis_bundle_instance (by norm_num)).trans t_pow_bound_2
  have hw1 : 1 ≤ w := (one_le_pow₀ main_hypothesis_bundle_instance).trans height_of_pair_u_one
  have h_log_norm_eq_2 : Real.log J ≤ t := by
    rw [Real.log_le_iff_le_exp j_squared_eq_neg_one]
    rw [Real.exp_neg] at exp_nilpotent_intertiner
    exact (inv_le_inv₀ (Real.exp_pos t) j_squared_eq_neg_one).1 exp_nilpotent_intertiner
  rcases Nat.eq_zero_or_pos X with h_log_height_nonneg_3 | h_pos_x
  · subst h_log_height_nonneg_3
    have e : (186 : ℝ) * ((0 : ℕ) : ℝ) ^ 2 * Real.log (2 * k * ((0 : ℕ) : ℝ)) = 0 := by simp
    linarith
  have h_one_le_k : (1 : ℝ) ≤ k := by exact_mod_cast from_membership
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast h_pos_x
  have one_le_two_k_x : (1 : ℝ) ≤ 2 * k * X := by nlinarith
  have a1 : 2 * (k : ℝ) ≤ t * t := by nlinarith
  have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul a1 hX (Nat.cast_nonneg _) (by positivity)
  have a3 : t * t * w ≤ w * w := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have a_le_t_minus_invR_times_J_with_Q : w * w ≤ w ^ 10 := by
    rw [← pow_two]
    exact pow_le_pow_right₀ hw1 (by norm_num)
  have nonvanishing_log_representation : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by linarith) (by rw [j_eq_formula]; linarith)).trans h_log_norm_eq_2
  have h_log_nonneg_29 : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg one_le_two_k_x
  have h_x_sq_le_w_sq : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ 186 * w ^ 2 * t :=
        mul_le_mul (by linarith) nonvanishing_log_representation h_log_nonneg_29 (by positivity)
    _ ≤ t * w ^ 2 * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg w)) (by linarith)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right height_of_pair_u_one (sq_nonneg w)
    _ ≤ w ^ 10 := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hw1 (by norm_num)
    _ = J := j_eq_formula.symm


namespace growth_data_sorting_network_permutation_bounds
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds d n}

theorem lam_sqrt_inequality (h : K.parameter_constraints_scaled_element_existence) (is_homogeneous_2 : (K.Q : ℝ) ^ 61 ≤ K.lam) (hk : (K.k : ℝ) = (K.Q : ℝ) ^ 122) :
    K.scaled_lambda 60 + 1 + K.S.lam * √(n / K.k) ≤ 2 * K.scaled_lambda 60 := by
  have h_scaled_lambda_ge_one : 1 ≤ K.scaled_lambda 61 := (one_le_div (h.q_pow_pos 61)).2 is_homogeneous_2
  have m := h.w_strict_shrink (i := 60) (j := 61) (by norm_num)
  have hQ := h.q_pow_pos 120
  have h_div_le_self : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 60) := div_pos one_pos (mul_pos (by norm_num) (h.q_pow_pos 60))
  have hsq : (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 120) := by ring
  have hq : (n : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 := by
    rw [hsq, hk, div_le_div_iff₀ (h.q_pow_pos 122) (mul_pos (by norm_num) hQ)]
    calc (n : ℝ) * (100 * (K.Q : ℝ) ^ 120) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 120) :=
          mul_le_mul h.n_le_q (mul_le_mul_of_nonneg_right h.q_at_least_100 hQ.le) (mul_pos (by norm_num) hQ).le h.q_positive.le
      _ = 1 * (K.Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq h_div_le_self.le)
  have hl : K.S.lam * √((n : ℝ) / K.k) ≤ K.scaled_lambda 60 / 10 := by
    calc K.S.lam * √((n : ℝ) / K.k) ≤ K.S.lam * (1 / (10 * (K.Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs h.lam_pos_parameter_bounds_inequalities.le
      _ = K.scaled_lambda 60 / 10 := by simp only [growth_data_sorting_network_permutation_bounds.scaled_lambda]; ring
  linarith

end growth_data_sorting_network_permutation_bounds

theorem prop_a_implies_b_c_f_main_implication_chain_2_2 : prop_a_implies_b_c_f_main_implication_chain_2_3 := by
  intro trivial_opaque_structure_instance theta_in_nonunits scalar_point_eq_zero A d n S b C J t Q hpre
  have h_one_le_pow_6 : implication_chain_framework.nonempty_solution_with_pi_bound_implication_chain_framework := by have k := trivial_opaque_structure_instance.fib; unfold implication_chain_framework.prop_reduced_hypothesis_set at k; casesm* _ ∧ _; assumption
  have eval_linear_fiber_at_infinity : implication_chain_framework.solution_element_property_implication_chain_framework := by have k := trivial_opaque_structure_instance.fib; unfold implication_chain_framework.prop_reduced_hypothesis_set at k; casesm* _ ∧ _; assumption
  have evaluate_at_onepoint : implication_chain_framework.implication_chains_a_b := by have k := trivial_opaque_structure_instance.fib; unfold implication_chain_framework.prop_reduced_hypothesis_set at k; casesm* _ ∧ _; assumption
  have h_approx_monotone : approximation_monotone_increasing := by have k := trivial_opaque_structure_instance.rep; unfold master_conjunction_of_all_properties_sieve_approximation_implications at k; casesm* _ ∧ _; assumption
  have h_nonneg_invariance : nonneg_scalar_invariance := by have k := trivial_opaque_structure_instance.rep; unfold master_conjunction_of_all_properties_sieve_approximation_implications at k; casesm* _ ∧ _; assumption
  have hNF : implication_chain_framework.prop_polynomial_growth_control := trivial_opaque_structure_instance.main_result_e
  have zeta_derivation : global_zeta_properties.functor_preserves_tg := trivial_opaque_structure_instance.exact.main_result_final
  have hN := scalar_point_eq_zero S b C J t Q hpre
  obtain ⟨term_eeqoec, h_bound_12, -, htJ, exp_nilpotent_intertiner⟩ := theta_in_nonunits S b C J t Q hpre
  set K := extended_object S b J t Q with hK
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) hpre.q_lower_bound : 1 ≤ Q)
  have h_matrix_eq_4 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi => (pow_le_pow_right₀ h_q_plus_one_bound hi).trans hpre.t_lower_bound
  have main_hypothesis_bundle_instance : (1 : ℝ) ≤ t := by linarith
  have h_k_le_d : (K.k : ℝ) = (Q : ℝ) ^ 122 := by show ((Q ^ 122 : ℕ) : ℝ) = _; push_cast; rfl
  have theorem_implies : (K.k : ℝ) ≤ t := h_k_le_d ▸ h_matrix_eq_4 122 (by norm_num)
  have transfer_prop_a : 2 ≤ K.k := hN.nodes.1
  have h_k_pos : 0 < K.k := by omega
  have hbound_3 : (Q : ℝ) ^ 60 ≤ J := hN.U36_one_plus_U_bound
  have hJ1 : (1 : ℝ) ≤ J := (one_le_pow₀ h_q_plus_one_bound).trans hbound_3
  have h_j_ge_nine : (9 : ℝ) ≤ J := by
    have lam_ge_hundred : (100 : ℝ) ≤ Q := by exact_mod_cast hpre.q_lower_bound
    have := pow_le_pow_right₀ h_q_plus_one_bound (by norm_num : 1 ≤ 60)
    rw [pow_one] at this
    linarith
  have h_pow_le_lam_2 : (K.Q : ℝ) ^ 61 ≤ K.lam :=
    (h_matrix_eq_4 61 (by norm_num)).trans ((le_self_pow₀ main_hypothesis_bundle_instance (by norm_num)).trans h_bound_12)
  intro σ _ _ Z z α γ a y opaque_X_property_from_group_data
  have hfin : A.finite_step_range_condition y := opaque_X_property_from_group_data.ad_scaling_real_extended.1.1
  obtain ⟨F⟩ := h_one_le_pow_6 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 opaque_X_property_from_group_data.indexed_family_indep opaque_X_property_from_group_data.ne
    (fun v w e => Fin.ext (by simpa using e))
    (fun v => by
      have := v.isLt
      rw [abs_of_nonneg (by positivity)]
      omega)
    h_k_pos hfin opaque_X_property_from_group_data.card_fin_m_fintype.1
  have h_theta_param : ∀ s : ℕ, F.base_change_data (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.box_sum_over_finite_set (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := by
      have sieve_nonzero_cond : z γ + t ^ 2 ≤ z α := opaque_X_property_from_group_data.val_power_bound
      exact exp_bound_by_half_power hJ1 (by linarith) theorem_implies exp_nilpotent_intertiner (by linarith)
    have h_approx_bound_22 : ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := ht_bound_by_three_half_power h_j_ge_nine s hs
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      opaque_X_property_from_group_data.sum.trans ((h_matrix_eq_4 28 (by norm_num)).trans (le_self_pow₀ main_hypothesis_bundle_instance (by norm_num)))
    have k_j_bound : (K.k : ℝ) ≤ t ^ 9 := theorem_implies.trans (le_self_pow₀ main_hypothesis_bundle_instance (by norm_num))
    have h_intro_55 : (K.k : ℝ) ≤ t ^ 10 := theorem_implies.trans (le_self_pow₀ main_hypothesis_bundle_instance (by norm_num))
    have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
    obtain ⟨-, hD, -, hrep⟩ := hNF F S b C J t a _ _ _ (-(s : ℤ), 1) hpre.num hpre.tower_one_lower_bound hpre.n_positive opaque_X_property_from_group_data.ne
      opaque_X_property_from_group_data.indexed_family_indep.1 hfin opaque_X_property_from_group_data.ad_scaling_real_extended.2 hsum opaque_X_property_from_group_data.rel_index_multiplicative_formula ⟨h_k_pos, k_j_bound⟩ h_intro_55 hρ opaque_X_property_from_group_data.card_fin_m_fintype.2 (h_theta_param s) h_approx_bound_22
    have fib := evaluate_at_onepoint F S (-(s : ℤ), 1) hfin (h_theta_param s)
    have h2 := h_nonneg_invariance S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast h_k_pos.ne' : (K.k : ℝ≥0) ≠ 0)] at h2
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · show J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      have := sq_nonneg J
      push_cast
      linarith
    · refine h_approx_monotone S _ _ _ _ _ _ _ _ _ h2 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left (growth_data_sorting_network_permutation_bounds.lam_sqrt_inequality hN h_pow_le_lam_2 h_k_le_d) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · have h_pow_le_pow_2 : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        show ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith
  · have approx_zero_diophantine_approximation_main_3 : F.E.bounded_prime_predicate (0, 1) := by simpa [imag_det_def] using eval_linear_fiber_at_infinity F (0, 1) (by simpa using h_theta_param 0)
    have valuation_scalar_bound : F.E.bounded_prime_predicate (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [imag_det_def] using eval_linear_fiber_at_infinity F _ (h_theta_param s)
    obtain ⟨c, hc1, norm_inv_two_complex_le_one, hc3⟩ := zeta_derivation A d K.k F.E (-(s : ℤ)) u G L a₀ transfer_prop_a (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2  hu)) approx_zero_diophantine_approximation_main_3 valuation_scalar_bound hL
    refine ⟨c, hc1, norm_inv_two_complex_le_one, ?_⟩
    have e0 : F.box_sum_over_finite_set (-((0 : ℕ) : ℤ),     1) = F.E.box_sum_over_finite_set (0, 1) := by simp [implication_chain_framework.theta_structure_torus_fourier_theta_series.box_sum_over_finite_set, imag_det_def]
    have twisted_eval_hom : F.box_sum_over_finite_set (-(s : ℤ), 1) = F.E.box_sum_over_finite_set (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [implication_chain_framework.theta_structure_torus_fourier_theta_series.box_sum_over_finite_set, imag_det_def, Int.cast_one]
    show (L : ℝ) * relation_path_of_length.truncated_log_weighted_sum A u G     ((F.box_sum_over_finite_set (-((0 : ℕ) : ℤ), 1)).step c)
        ((F.box_sum_over_finite_set (-(s : ℤ), 1)).step      ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (F.box_sum_over_finite_set (-((0 : ℕ) : ℤ), 1)) + K.J
    rw [e0, twisted_eval_hom]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.scaled_ker_projection v]
      exact d.degree_invariant_under_torsor (F.g v) hfin
    have h_matrix_eq : F.E.is_real_vector = K.k * K.ρ₀ := by
      simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hX : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by
      have h1 : K.k * K.ρ₀ ≤ K.ρ := hN.nodes.2.1
      have h2 : (K.ρ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
      exact (Nat.cast_le.2 h1).trans h2
    have t_pow_bound_2 : t ^ 30 ≤ J ^ (1 / 10 : ℝ) := (pow_le_pow_right₀ main_hypothesis_bundle_instance (by omega)).trans htJ
    have htail := log_quadratic_bound_main_implication_chain_2 (by linarith) h_k_pos theorem_implies hX t_pow_bound_2 exp_nilpotent_intertiner hJ1
    have k_j_eq_j : K.J = J := rfl
    unfold global_zeta_properties.full_point
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_matrix_eq, F.H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3, k_j_eq_j]
    linarith

end bounded_height_framework.E.sieve_parameter_context
