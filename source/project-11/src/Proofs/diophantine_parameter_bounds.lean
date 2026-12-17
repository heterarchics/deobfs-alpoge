import Proofs.real_power_inequalities
import Proofs.density_sieve_conclusions
import Proofs.hypothesis_bundle_conjunction
import Proofs.lattice_approximation_conjunction

open scoped NNReal
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

private theorem exp_neg_bound_diophantine_approximation_construction {J t k x : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J) (ht : 3 ≤ t) (hk : k ≤ t)
    (exp_nilpotent_intertiner : Real.exp (-t) ≤ J⁻¹) (hx : x ≤ -t ^ 2) : k * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have e0 := (Real.exp_pos (-t)).le
  have h1 : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) e0
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ left_kernel_of_one_minus_eps
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le left_kernel_of_one_minus_eps (by norm_num)
  calc k * Real.exp x ≤ t * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) :=
        mul_le_mul hk h1 (Real.exp_pos x).le (by linarith)
    _ = (t * Real.exp (-t)) * (Real.exp (-t) * Real.exp (-t)) := by ring
    _ ≤ 1 * (J⁻¹ * J⁻¹) := mul_le_mul h2 (mul_le_mul exp_nilpotent_intertiner exp_nilpotent_intertiner e0 kernel_preservation_bounded_height_polynomials_and_eigenform_exi) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3

private theorem ht_bound_exp {J : ℝ} (left_kernel_of_one_minus_eps : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have e : ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [ht]
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by linarith)
  rw [e, h32]
  nlinarith

private theorem log_quadratic_bound_diophantine_approximation_construction {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (from_membership : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (t_pow_bound : t ^ 30 ≤ J ^ (1 / 10 : ℝ))
    (exp_nilpotent_intertiner : Real.exp (-t) ≤ J⁻¹) (left_kernel_of_one_minus_eps : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
  have j_squared_eq_neg_one : 0 < J := by linarith
  set w := J ^ (1 / 10 : ℝ) with hw
  have j_eq_formula : J = w ^ 10 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul j_squared_eq_neg_one.le]
    norm_num
  have height_eq_one_when_in_ring : 1 ≤ t := by linarith
  have height_of_pair_u_one : t ^ 2 ≤ w := (pow_le_pow_right₀ height_eq_one_when_in_ring (by norm_num)).trans t_pow_bound
  have hw1 : 1 ≤ w := (one_le_pow₀ height_eq_one_when_in_ring).trans height_of_pair_u_one
  have h_log_norm_eq : Real.log J ≤ t := by
    rw [Real.log_le_iff_le_exp j_squared_eq_neg_one]
    rw [Real.exp_neg] at exp_nilpotent_intertiner
    exact (inv_le_inv₀ (Real.exp_pos t) j_squared_eq_neg_one).1 exp_nilpotent_intertiner
  rcases Nat.eq_zero_or_pos X with rfl | h_pos_x
  · simpa using j_squared_eq_neg_one.le
  have h_one_le_k : (1 : ℝ) ≤ k := by exact_mod_cast from_membership
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast h_pos_x
  have pair_fst_arg : 2 * (k : ℝ) * X ≤ w ^ 10 := by
    have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul (by nlinarith) hX (by positivity)
      (by positivity)
    have a_le_t_minus_invR_times_J_with_Q : w ^ 2 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
    nlinarith
  have nonvanishing_log_representation : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by positivity) (j_eq_formula ▸ pair_fst_arg)).trans h_log_norm_eq
  have h_log_nonneg_14 : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg (by nlinarith)
  have h_x_sq_le_w_sq : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  have h_decomp_5 : w ^ 3 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ t * w ^ 2 * t :=
        mul_le_mul (mul_le_mul ht h_x_sq_le_w_sq (by positivity) (by linarith)) nonvanishing_log_representation h_log_nonneg_14 (by positivity)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right height_of_pair_u_one (sq_nonneg w)
    _ = w ^ 3 := by ring
    _ ≤ J := j_eq_formula ▸ h_decomp_5

namespace parameter_data_structure
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {K : parameter_data_structure d n}

private theorem level_lam_bound (h : K.parameter_constraints_decaying_lambda_parameters) (is_homogeneous_2 : (K.Q : ℝ) ^ 61 ≤ K.lam_constant)
    (hk : (K.k : ℝ) = (K.Q : ℝ) ^ 122) :
    K.decaying_lambda 60 + 1 + K.level.lam * √(n / K.k) ≤ 2 * K.decaying_lambda 60 := by
  have h_scaled_lambda_ge_one : 1 ≤ K.decaying_lambda 61 := (one_le_div (h.Q_pow_positive 61)).2 is_homogeneous_2
  have m := h.gap_exceeds_100 (i := 60) (j := 61) (by norm_num)
  have hQ := h.Q_pow_positive 120
  have h_div_le_self : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 60) :=
    div_pos one_pos (mul_pos (by norm_num) (h.Q_pow_positive 60))
  have hq : (n : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 := by
    rw [show (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 120) by ring, hk,
      div_le_div_iff₀ (h.Q_pow_positive 122) (mul_pos (by norm_num) hQ)]
    calc (n : ℝ) * (100 * (K.Q : ℝ) ^ 120) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 120) :=
          mul_le_mul h.Q_geq_n (mul_le_mul_of_nonneg_right h.Q_lower_bound_100 hQ.le)
            (mul_pos (by norm_num) hQ).le h.Q_pos.le
      _ = 1 * (K.Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq h_div_le_self.le)
  have hl : K.level.lam * √((n : ℝ) / K.k) ≤ K.decaying_lambda 60 / 10 := by
    calc K.level.lam * √((n : ℝ) / K.k) ≤ K.level.lam * (1 / (10 * (K.Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs h.lam_constant_positive.le
      _ = K.decaying_lambda 60 / 10 := by simp only [decaying_lambda]; ring
  linarith

end parameter_data_structure

namespace construction_hypothesis
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {S : siegel_lemma_data_multivariate_polynomial_homogeneous d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem property_parameter_inequality_bounds_2 (h : construction_hypothesis S b C J t Q) :
    (default_construction S b J t Q).backward_iteration_step := by
  obtain ⟨-, -, sieve_conclusion, eval_linear_fiber_at_infinity, evaluate_at_onepoint, -⟩ := density_approximation_sieve.all_conclusions_hold
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_approx_monotone, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_nonneg_invariance,
    -⟩ := lattice_approximation.main_conjunction_holds_lattice_approximation
  have hN := h.from_parameter_inequality_bounds_2
  obtain ⟨term_udqapp, h_bound_6, -, htJ, exp_nilpotent_intertiner⟩ := h.liouville_type_bound
  set K := default_construction S b J t Q
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) h.q_lower_bound : 1 ≤ Q)
  have h_matrix_eq_3 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi =>
    (pow_le_pow_right₀ h_q_plus_one_bound hi).trans h.t_lower_bound
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := by linarith
  have h_k_le_d : (K.k : ℝ) = (Q : ℝ) ^ 122 := by simp [K, default_construction]
  have theorem_implies : (K.k : ℝ) ≤ t := h_k_le_d ▸ h_matrix_eq_3 122 (by norm_num)
  have transfer_prop_a : 2 ≤ K.k := hN.nodes.1
  have h_k_pos : 0 < K.k := by omega
  have hJ1 : (1 : ℝ) ≤ J := hN.J_ge_one
  have h_j_ge_nine : (9 : ℝ) ≤ J := by
    have := hN.U36_one_plus_U_bound
    have := pow_le_pow_right₀ h_q_plus_one_bound (by norm_num : 1 ≤ 60)
    have : (100 : ℝ) ≤ Q := by exact_mod_cast h.q_lower_bound
    simp only [K, default_construction] at *
    linarith
  have h_pow_le_lam : (K.Q : ℝ) ^ 61 ≤ K.lam_constant :=
    (h_matrix_eq_3 61 (by norm_num)).trans ((le_self_pow₀ height_eq_one_when_in_ring (by norm_num)).trans h_bound_6)
  intro σ _ _ Z z α γ a y opaque_X_property_from_group_data
  have hfin : A.finite_step_range_condition y := opaque_X_property_from_group_data.rep.1.1
  obtain ⟨F⟩ := sieve_conclusion Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 opaque_X_property_from_group_data.indexed_family_indep
    opaque_X_property_from_group_data.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_of_nonneg (by positivity)]; omega)
    h_k_pos hfin opaque_X_property_from_group_data.card_is_finite.1
  have h_theta_param : ∀ s : ℕ, F.valid_params_structure (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.extract_z_component (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have sieve_nonzero_cond : z γ + t ^ 2 ≤ z α := opaque_X_property_from_group_data.distance_p1X_2L
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π :=
      exp_neg_bound_diophantine_approximation_construction hJ1 (by linarith) theorem_implies exp_nilpotent_intertiner (by linarith)
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      opaque_X_property_from_group_data.sum_le.trans ((h_matrix_eq_3 28 (by norm_num)).trans (le_self_pow₀ height_eq_one_when_in_ring (by norm_num)))
    have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
    have k_j_bound : (K.k : ℝ) ≤ t ^ 9 := theorem_implies.trans (le_self_pow₀ height_eq_one_when_in_ring (by norm_num))
    have h_intro_14 : (K.k : ℝ) ≤ t ^ 10 := theorem_implies.trans (le_self_pow₀ height_eq_one_when_in_ring (by norm_num))
    obtain ⟨-, hD, -, hrep⟩ := density_approximation_sieve.prove_prop_alias F S b C J t a _ _ _ (-(s : ℤ), 1) h.num h.lam_ge_100
        h.n_positive
      opaque_X_property_from_group_data.ne opaque_X_property_from_group_data.indexed_family_indep.1 hfin opaque_X_property_from_group_data.rep.2 hsum opaque_X_property_from_group_data.false_true_indicator_interleave
      ⟨h_k_pos, k_j_bound⟩ h_intro_14 hρ opaque_X_property_from_group_data.card_is_finite.2 (h_theta_param s) (ht_bound_exp h_j_ge_nine s hs)
    have fib := evaluate_at_onepoint F S (-(s : ℤ), 1) hfin (h_theta_param s)
    have eventually_nhdd := h_nonneg_invariance S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast h_k_pos.ne' : (K.k : ℝ≥0) ≠ 0)] at eventually_nhdd
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine h_approx_monotone S _ _ _ _ _ _ _ _ _ eventually_nhdd ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left
          (parameter_data_structure.level_lam_bound hN h_pow_le_lam h_k_le_d) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · have approx_zero_diophantine_approximation_main_3 : F.construct_matrix_family_sieve_approximation_bounds_2.twisted_all_steps_in_complement (0, 1) := by simpa [int_pair_to_rat_pair] using eval_linear_fiber_at_infinity F (0, 1) (by simpa using h_theta_param 0)
    have valuation_scalar_bound : F.construct_matrix_family_sieve_approximation_bounds_2.twisted_all_steps_in_complement (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [int_pair_to_rat_pair] using eval_linear_fiber_at_infinity F _ (h_theta_param s)
    obtain ⟨c, hc1, norm_inv_two_complex_le_one, hc3⟩ := bilinear_lipschitz_energy.all_hypotheses_bundle_holds.good_step_bound A d K.k F.construct_matrix_family_sieve_approximation_bounds_2 (-(s : ℤ)) u G
        L a₀ transfer_prop_a (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2        hu)) approx_zero_diophantine_approximation_main_3 valuation_scalar_bound hL
    refine ⟨c, hc1, norm_inv_two_complex_le_one, ?_⟩
    have e0 : F.extract_z_component (-((0 : ℕ) : ℤ), 1)        = F.construct_matrix_family_sieve_approximation_bounds_2.support_pair (0, 1) :=
        by simp [density_approximation_sieve.translation_data_structure.extract_z_component,          int_pair_to_rat_pair]
    have e_image_finset : F.extract_z_component (-(s : ℤ), 1) = F.construct_matrix_family_sieve_approximation_bounds_2.support_pair (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [density_approximation_sieve.translation_data_structure.extract_z_component,          int_pair_to_rat_pair, Int.cast_one]
    dsimp only
    rw [e0, e_image_finset]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.construct_matrix_family_sieve_approximation_bounds_2.z v) = d.D y := fun v => by
      rw [F.translation_eq v]
      exact d.degree_invariant_under_torsor (F.translation v) hfin
    have h_matrix_eq : F.construct_matrix_family_sieve_approximation_bounds_2.total_rank_sum = K.k * K.ρ₀ := by
      simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, F.r_formula_explicit_invariants, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hX : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
      (Nat.cast_le.2 hN.nodes.2.1).trans (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
    have t_pow_bound : t ^ 30 ≤ J ^ (1 / 10 : ℝ) := (pow_le_pow_right₀ height_eq_one_when_in_ring (by omega)).trans htJ
    have htail := log_quadratic_bound_diophantine_approximation_construction (by linarith) h_k_pos theorem_implies hX t_pow_bound exp_nilpotent_intertiner hJ1
    have k_j_eq_j : K.J = J := rfl
    unfold bilinear_lipschitz_energy.energy_function_bilinear_lipschitz_energy
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_matrix_eq,
      F.H_eq_via_subtype, k_j_eq_j]
    linarith

end construction_hypothesis

end multivariate_polynomial_homogeneous.scale_params
