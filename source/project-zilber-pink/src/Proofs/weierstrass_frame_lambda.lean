import Mathlib
import Proofs.normalized_log_height
import Proofs.weierstrass_curve_points
import Proofs.adic_height_inequality
import Proofs.isogeny_rational_function_weierstrass
import Proofs.derivation_extension_norms
import Proofs.elliptic_curve_frame
import Proofs.dimension_height_bounds
import Proofs.field_instance_existence
import Proofs.log_height_invariance
import Proofs.elliptic_curve_torsion_height

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace elliptic_torsion_conjecture.F.frame_lambda_nonzero_and_j_invariant

open elliptic_torsion_conjecture elliptic_torsion_conjecture.F Polynomial WeierstrassCurve.Affine

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

theorem frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem e2_of_zero (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem frame_e2_minus_e1_nonzero_frame_lambda_nonzero_and_j_invariant (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem frame_lambda_nonzero (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (e2_of_zero fr) (frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant fr)

theorem frame_lambda_ne_one_frame_lambda_nonzero_and_j_invariant (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  have h1 := frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant fr
  have h2 := frame_e2_minus_e1_nonzero_frame_lambda_nonzero_and_j_invariant fr
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem frame_e_is_root_of_cubic (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + (algebraMap K (AlgebraicClosure K)) W.b₂ * fr.e i ^ 2 + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ * fr.e i + (algebraMap K (AlgebraicClosure K)) W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C, aeval_X,
    map_ofNat] at this
  exact this

theorem frame_coefficients_from_roots (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) ∧
    2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) ∧
    (algebraMap K (AlgebraicClosure K)) W.b₆ = -4 * (fr.e 0 * fr.e 1 * fr.e 2) := by
  have height_zero_real := frame_e_is_root_of_cubic fr 0
  have r1 := frame_e_is_root_of_cubic fr 1
  have r2 := frame_e_is_root_of_cubic fr 2
  have eval_sum_result : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h_pow_le_pow_30 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h_quadratic_identity : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 1 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ eval_sum_result (by linear_combination r1 - height_zero_real)
  have quadratic_relation_eq : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 2 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ h_pow_le_pow_30 (by linear_combination r2 - height_zero_real)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination quadratic_relation_eq - h_quadratic_identity)
  have v2 : (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) := by linear_combination q
  have bound_g_by_beta_J : 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by
    rw [v2] at h_quadratic_identity; linear_combination h_quadratic_identity
  refine ⟨v2, bound_g_by_beta_J, ?_⟩
  rw [v2, bound_g_by_beta_J] at height_zero_real
  linear_combination height_zero_real

theorem ring_hom_eq_j [W.IsElliptic] (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.j = 256 * (fr.lam ^ 2 - fr.lam + 1) ^ 3 / (fr.lam ^ 2 * (fr.lam - 1) ^ 2) := by
  obtain ⟨v2, bound_g_by_beta_J, v6⟩ := frame_coefficients_from_roots fr
  have eval_sum_result : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h_pow_le_pow_30 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h_b4_eq : (algebraMap K (AlgebraicClosure K)) W.b₄ = 2 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by linear_combination bound_g_by_beta_J / 2
  have colon_bound : 4 * (algebraMap K (AlgebraicClosure K)) W.b₈ = (algebraMap K (AlgebraicClosure K)) W.b₂ * (algebraMap K (AlgebraicClosure K)) W.b₆ - (algebraMap K (AlgebraicClosure K)) W.b₄ ^ 2 := by
    have := congrArg (algebraMap K (AlgebraicClosure K)) W.b_relation
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using this
  have main_result_step_three : (algebraMap K (AlgebraicClosure K)) W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 - 3 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2)) := by
    simp only [WeierstrassCurve.c₄, map_sub, map_mul, map_pow, map_ofNat, v2, h_b4_eq]
    ring
  have hΔ : (algebraMap K (AlgebraicClosure K)) W.Δ = 16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2 := by
    have : 4 * (algebraMap K (AlgebraicClosure K)) W.Δ = 4 * (16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2) := by
      simp only [WeierstrassCurve.Δ, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
      rw [v2, h_b4_eq, v6] at colon_bound
      rw [v2, h_b4_eq, v6]
      linear_combination (-(-4 * (fr.e 0 + fr.e 1 + fr.e 2)) ^ 2) * colon_bound
    exact mul_left_cancel₀ (by norm_num) this
  have hj : (algebraMap K (AlgebraicClosure K)) W.j = (algebraMap K (AlgebraicClosure K)) W.c₄ ^ 3 / (algebraMap K (AlgebraicClosure K)) W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    have : W.j = W.c₄ ^ 3 / W.Δ := by
      rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
      field_simp
    rw [this, map_div₀, map_pow]
  rw [hj, main_result_step_three, hΔ]
  unfold Frame.lam
  have e_diff_ne_zero : fr.e 2 - fr.e 0 - (fr.e 1 - fr.e 0) ≠ 0 := by
    intro h; exact h21 (by linear_combination h)
  rw [div_sub_one eval_sum_result]
  field_simp
  ring

end Frames

theorem height_bound_inequality_frame_lambda_nonzero_and_j_invariant (a D k M ν choice_q_H_pi_bound choice_H_plus_one_le_2_b R height_zero_real ρ h : ℝ) (ha : 0 ≤ a) (hD : 1 ≤ D) (h_a_le_d : a * D ^ 4 ≤ k / 1024)
    (hk : 1024 ≤ k) (hM : 1 ≤ M) (hν : 0 ≤ ν) (h_k_nu_le_one : k * ν ≤ 1) (linear_le_tower : 0 ≤ choice_q_H_pi_bound) (exp_le_height_bound : choice_q_H_pi_bound ≤ choice_H_plus_one_le_2_b)
    (h_log_bound_30 : 1 ≤ choice_H_plus_one_le_2_b) (hh : 0 ≤ h) (hR : 0 ≤ R) (hr0 : height_zero_real ≤ D * R)
    (spectrum_map_composition : R ≤ choice_q_H_pi_bound + 24 * ν * (2 * (h + 1) + 20 * choice_q_H_pi_bound))
    (zmod_two_2 : ρ ≤ D * (2 * M + choice_H_plus_one_le_2_b + D * R + D ^ 3 * ((10 * (h + 1) + 50 * choice_H_plus_one_le_2_b) / k + M)))
    (hU : h ≤ a * (1 + height_zero_real + ρ)) :
    102 * (h + 1) ≤ k * M * choice_H_plus_one_le_2_b := by
  have transition_matrix_existence : 0 < k := by linarith
  set Z : ℝ := (10 * (h + 1) + 50 * choice_H_plus_one_le_2_b) / k with one_point_weighted_sum_probabilistic_independence_bounds
  have h_z_nonneg : 0 ≤ Z := by positivity
  have h_k_z_eq : k * Z = 10 * (h + 1) + 50 * choice_H_plus_one_le_2_b := by rw [one_point_weighted_sum_probabilistic_independence_bounds]; field_simp
  have D1 : D ≤ D ^ 4 := le_self_pow₀ hD (by norm_num)
  have D2 : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD (by norm_num)
  have zero_pos_def : 1 ≤ D ^ 4 := one_le_pow₀ hD
  have hE : 1 + height_zero_real + ρ ≤ D ^ 4 * (1 + 2 * R + 3 * M + choice_H_plus_one_le_2_b + Z) := by
    have t1 : D * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D1 hR
    have t2 : D ^ 2 * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D2 hR
    have sum_bounded_by_next_growth : D * (2 * M + choice_H_plus_one_le_2_b) ≤ D ^ 4 * (2 * M + choice_H_plus_one_le_2_b) := mul_le_mul_of_nonneg_right D1 (by linarith)
    have opaque_implication_3 : D * (2 * M + choice_H_plus_one_le_2_b + D * R + D ^ 3 * (Z + M)) =
        D * (2 * M + choice_H_plus_one_le_2_b) + D ^ 2 * R + D ^ 4 * (Z + M) := by ring
    rw [opaque_implication_3] at zmod_two_2
    nlinarith
  have h_min_spec : 0 ≤ 1 + 2 * R + 3 * M + choice_H_plus_one_le_2_b + Z := by linarith
  have h1 : h ≤ k / 1024 * (1 + 2 * R + 3 * M + choice_H_plus_one_le_2_b + Z) := by
    calc h ≤ a * (1 + height_zero_real + ρ) := hU
      _ ≤ a * (D ^ 4 * (1 + 2 * R + 3 * M + choice_H_plus_one_le_2_b + Z)) := mul_le_mul_of_nonneg_left hE ha
      _ = (a * D ^ 4) * (1 + 2 * R + 3 * M + choice_H_plus_one_le_2_b + Z) := by ring
      _ ≤ k / 1024 * (1 + 2 * R + 3 * M + choice_H_plus_one_le_2_b + Z) := mul_le_mul_of_nonneg_right h_a_le_d h_min_spec
  have h_k_le_d : k * R ≤ k * choice_H_plus_one_le_2_b + 24 * (2 * (h + 1) + 20 * choice_H_plus_one_le_2_b) := by
    have s1 : k * R ≤ k * (choice_q_H_pi_bound + 24 * ν * (2 * (h + 1) + 20 * choice_q_H_pi_bound)) := mul_le_mul_of_nonneg_left spectrum_map_composition transition_matrix_existence.le
    have s2 : k * (choice_q_H_pi_bound + 24 * ν * (2 * (h + 1) + 20 * choice_q_H_pi_bound)) = k * choice_q_H_pi_bound + (k * ν) * (24 * (2 * (h + 1) + 20 * choice_q_H_pi_bound)) := by ring
    have cancellation_mod_three : (k * ν) * (24 * (2 * (h + 1) + 20 * choice_q_H_pi_bound)) ≤ 1 * (24 * (2 * (h + 1) + 20 * choice_q_H_pi_bound)) :=
      mul_le_mul_of_nonneg_right h_k_nu_le_one (by positivity)
    have existence_bound_nat_param : k * choice_q_H_pi_bound ≤ k * choice_H_plus_one_le_2_b := mul_le_mul_of_nonneg_left exp_le_height_bound transition_matrix_existence.le
    linarith
  have h2 : 1024 * h ≤ k * (1 + 3 * M + 3 * choice_H_plus_one_le_2_b) + 106 * (h + 1) + 1010 * choice_H_plus_one_le_2_b := by
    have : 1024 * h ≤ k * 1 + 2 * (k * R) + k * (3 * M) + k * choice_H_plus_one_le_2_b + k * Z := by linarith
    rw [h_k_z_eq] at this
    linarith
  have hML : 1 ≤ M * choice_H_plus_one_le_2_b := by nlinarith
  have m1 : M ≤ M * choice_H_plus_one_le_2_b := le_mul_of_one_le_right (by linarith) h_log_bound_30
  have double_poly_map : choice_H_plus_one_le_2_b ≤ M * choice_H_plus_one_le_2_b := le_mul_of_one_le_left (by linarith) hM
  have h3 : k * (1 + 3 * M + 3 * choice_H_plus_one_le_2_b) ≤ k * (7 * (M * choice_H_plus_one_le_2_b)) := mul_le_mul_of_nonneg_left (by linarith) transition_matrix_existence.le
  have h4 : 1024 * (M * choice_H_plus_one_le_2_b) ≤ k * (M * choice_H_plus_one_le_2_b) := mul_le_mul_of_nonneg_right hk (by linarith)
  nlinarith

theorem core_power_bound (k : ℕ) (hk : 1024 ≤ k) : 16 * (Core.bounded_by_rho k) ^ 9 ≤ k ^ matrix_right_inverse := by
  unfold Core.bounded_by_rho matrix_right_inverse
  rw [← pow_mul]
  calc 16 * k ^ (50000 ^ 11 * 9) ≤ k * k ^ (50000 ^ 11 * 9) := Nat.mul_le_mul_right _ (by omega)
    _ = k ^ (50000 ^ 11 * 9 + 1) := by rw [pow_succ]; ring
    _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem log_linear_bound_frame_lambda_nonzero_and_j_invariant (k : ℕ) (hk : 1024 ≤ k) (hj h choice_H_plus_one_le_2_b : ℝ) (h_log_bound_30 : 1 ≤ choice_H_plus_one_le_2_b)
    (h1 : hj ≤ 6 * h + Real.log 6912) (h2 : h + 1 ≤ k * (Core.bounded_by_rho k : ℝ) * choice_H_plus_one_le_2_b) :
    hj ≤ (k : ℝ) ^ matrix_right_inverse * choice_H_plus_one_le_2_b := by
  have nonvanishing_log_representation : Real.log 6912 ≤ 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e1 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have bilinear_vanishing_main_implication : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [bilinear_vanishing_main_implication]
    calc (6912 : ℝ) ≤ 2.7 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) e1 9
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hM : (1 : ℝ) ≤ (Core.bounded_by_rho k : ℝ) := by
    have : 1 ≤ Core.bounded_by_rho k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  set M : ℝ := (Core.bounded_by_rho k : ℝ) with matrix_def_proof
  have p0 : 1 ≤ k * M * choice_H_plus_one_le_2_b := by
    have : (1 : ℝ) ≤ k * M := by nlinarith
    nlinarith
  have p1 : hj ≤ 15 * (k * M * choice_H_plus_one_le_2_b) := by linarith
  have p2 : 15 * (k * M * choice_H_plus_one_le_2_b) ≤ k * (k * M * choice_H_plus_one_le_2_b) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have two_pow_le_ack_three : (k : ℝ) * (k * M) ≤ (k : ℝ) ^ matrix_right_inverse := by
    have : k * (k * Core.bounded_by_rho k) ≤ k ^ matrix_right_inverse := by
      unfold Core.bounded_by_rho matrix_right_inverse
      calc k * (k * k ^ 50000 ^ 11) = k ^ (50000 ^ 11 + 2) := by ring
        _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [matrix_def_proof]
    exact_mod_cast this
  calc hj ≤ k * (k * M * choice_H_plus_one_le_2_b) := p1.trans p2
    _ = (k * (k * M)) * choice_H_plus_one_le_2_b := by ring
    _ ≤ (k : ℝ) ^ matrix_right_inverse * choice_H_plus_one_le_2_b := mul_le_mul_of_nonneg_right two_pow_le_ack_three (by linarith)

theorem log_six_N_lower_bound {N : ℕ} (hN : 0 < N) : 1 ≤ Real.log (6 * N) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

end elliptic_torsion_conjecture.F.frame_lambda_nonzero_and_j_invariant

namespace elliptic_torsion_conjecture.F

open elliptic_torsion_conjecture elliptic_torsion_conjecture.F elliptic_torsion_conjecture.G NumberField IsDedekindDomain

theorem cardinality_bound_or_descent_result : main_theorem_chain_4_elliptic_curve_torsion_height_bounds := by
  intro h_scaled_product_cont h_poly_coeff_nonneg A B hA hU K _ _ W _ N hS
  by_cases hN : N ≤ power_bound_property A B (Module.finrank ℚ K) ^ matrix_right_inverse
  · exact Or.inl hN
  · right
    rw [not_le] at hN
    obtain ⟨T, hT, hσ⟩ := hS
    have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hk := explicit_bound_at_least_1024 hA B hd
    have h_pos_n : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    have graded_ring_inst : torsion_valuation_setup W N T := ⟨h_pos_n, hT, hσ⟩
    obtain ⟨fr⟩ := field_instance_exists K W
    have h1 := h_poly_coeff_nonneg A B hA hU K W N T graded_ring_inst hN fr
    have hj := frame_lambda_nonzero_and_j_invariant.ring_hom_eq_j fr
    have h2 := absolute_value_ring_hom_invariant_proof K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := h_scaled_product_cont (AlgebraicClosure K) fr.lam (frame_lambda_nonzero_and_j_invariant.frame_lambda_nonzero fr) (frame_lambda_nonzero_and_j_invariant.frame_lambda_ne_one_frame_lambda_nonzero_and_j_invariant fr)
    rw [← hj, h2] at h3
    exact frame_lambda_nonzero_and_j_invariant.log_linear_bound_frame_lambda_nonzero_and_j_invariant _ hk _ _ _ (frame_lambda_nonzero_and_j_invariant.log_six_N_lower_bound h_pos_n) h3 h1

theorem main_theorem_chain_three_result : main_theorem_chain_3_elliptic_curve_torsion_height_bounds := by
  intro h_approx_7 h_intro_var_59 h_bound_68 spectrum_map_composition zmod_two_2 A B hA hU K _ _ W _ N T graded_ring_inst hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := explicit_bound_at_least_1024 hA B hd
  have h_pos_n : 0 < N := graded_ring_inst.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_pos_n
  generalize k_def : power_bound_property A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have h_log_bound_30 := frame_lambda_nonzero_and_j_invariant.log_six_N_lower_bound h_pos_n
  have hM : (1 : ℝ) ≤ (Core.bounded_by_rho k : ℝ) := by
    have : 1 ≤ Core.bounded_by_rho k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = weighted_sum_sieve_parameters_and_approximation fr.lam + 1 := rfl
  have hh := dimension_and_height_bounds.abs_log_height_nonneg fr.lam
  have hK0 : fr.frame_lambda_in_torsion_field ≠ 0 := fun h => frame_lambda_nonzero_and_j_invariant.frame_lambda_nonzero fr (congrArg Subtype.val h)
  have hK1 : fr.frame_lambda_in_torsion_field ≠ 1 := fun h => frame_lambda_nonzero_and_j_invariant.frame_lambda_ne_one_frame_lambda_nonzero_and_j_invariant fr (congrArg Subtype.val h)
  let p_adic_prime_nonzero : adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field := ⟨fr.frame_lambda_in_torsion_field, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have h_val_bound_10 : p_adic_prime_nonzero ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have height_zero_one_bound_2 : p_adic_prime_nonzero ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have h_measure_bound_5 := hU (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) p_adic_prime_nonzero h_val_bound_10 height_zero_one_bound_2
  have height_bound_with_discriminant_height_and_lattice_definitions : weighted_sum_sieve_parameters_and_approximation p_adic_prime_nonzero = weighted_sum_sieve_parameters_and_approximation fr.lam := by
    have a := absolute_value_ring_hom_invariant_proof (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) (peirce_condition W) (algebraMap (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) (peirce_condition W)) p_adic_prime_nonzero
    have b := absolute_value_ring_hom_invariant_proof (peirce_condition W) (AlgebraicClosure K) (algebraMap (peirce_condition W) (AlgebraicClosure K)) fr.frame_lambda_in_torsion_field
    have a' : weighted_sum_sieve_parameters_and_approximation fr.frame_lambda_in_torsion_field = weighted_sum_sieve_parameters_and_approximation p_adic_prime_nonzero := a
    have b' : weighted_sum_sieve_parameters_and_approximation fr.lam = weighted_sum_sieve_parameters_and_approximation fr.frame_lambda_in_torsion_field := b
    exact (b'.trans a').symm
  rw [height_bound_with_discriminant_height_and_lattice_definitions] at h_measure_bound_5
  have quadratic_form_real_part_nonnegativity : 1 ≤ Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) := Module.finrank_pos
  have finrank_le_2 : Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) ≤ Module.finrank ℚ (peirce_condition W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field).val.toLinearMap) Subtype.val_injective
  have hd' := h_approx_7 K W
  have hfr := h_intro_var_59 (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) (peirce_condition W) (algebraMap (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) (peirce_condition W)) p_adic_prime_nonzero h_val_bound_10 height_zero_one_bound_2
  have hr0 := (h_bound_68 (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) p_adic_prime_nonzero h_val_bound_10 height_zero_one_bound_2).1
  have hR := (h_bound_68 (peirce_condition W) fr.frame_lambda_in_torsion_field hK0 hK1).1
  have h_main_result_7 := spectrum_map_composition K W N T graded_ring_inst fr
  have h_applied_lemma_2 := zmod_two_2 K W N T graded_ring_inst fr k hk
  rw [hH] at h_main_result_7 h_applied_lemma_2 ⊢
  have base_change_fiber : (Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) : ℝ) * normalized_log_height_elliptic_torsion_conjecture (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) p_adic_prime_nonzero ≤
      (Module.finrank ℚ (peirce_condition W) : ℝ) * normalized_log_height_elliptic_torsion_conjecture (peirce_condition W) fr.frame_lambda_in_torsion_field := hfr
  generalize Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) = n0 at *
  generalize Module.finrank ℚ (peirce_condition W) = d' at *
  generalize Module.finrank ℚ K = d at *
  have h_nonneg_cast : (1 : ℝ) ≤ n0 := by exact_mod_cast quadratic_form_real_part_nonnegativity
  have h_n0_le_d : (n0 : ℝ) ≤ d' := by exact_mod_cast finrank_le_2
  have h_d_prime_le_six_d : (d' : ℝ) ≤ 6 * d := by exact_mod_cast hd'
  rcases h_applied_lemma_2 with h | h | h
  ·
    have : (1 : ℝ) ≤ (Core.bounded_by_rho k : ℝ) * Real.log (6 * N) := by nlinarith
    have h2 : (Core.bounded_by_rho k : ℝ) ≤ (Core.bounded_by_rho k : ℝ) * Real.log (6 * N) := le_mul_of_one_le_right (by linarith) h_log_bound_30
    nlinarith
  · exfalso
    have h1 := frame_lambda_nonzero_and_j_invariant.core_power_bound k hk
    have h2 : (16 * Core.bounded_by_rho k ^ 9 : ℕ) < N := lt_of_le_of_lt h1 hN
    have h3 : ((16 * Core.bounded_by_rho k ^ 9 : ℕ) : ℝ) < N := by exact_mod_cast h2
    push_cast at h3
    linarith
  · have h_a_le_d : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ (k : ℝ) / 1024 := by
      have c1 : (n0 : ℝ) ^ B ≤ (d' : ℝ) ^ B := pow_le_pow_left₀ (by linarith) h_n0_le_d B
      have c2 : (d' : ℝ) ^ (B + 4) ≤ (6 * (d : ℝ)) ^ (B + 4) := pow_le_pow_left₀ (by linarith) h_d_prime_le_six_d _
      have abs_le_one_cases : 1024 * A * (6 * (d : ℝ)) ^ (B + 4) ≤ k := by
        rw [← k_def]; exact Nat.le_ceil _
      have main_result_step_three : (0 : ℝ) ≤ (d' : ℝ) ^ 4 := by positivity
      have linear_bound_coefficient : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ A * (d' : ℝ) ^ (B + 4) := by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 main_result_step_three) (by linarith)
      have main_result_final : A * (d' : ℝ) ^ (B + 4) ≤ A * (6 * (d : ℝ)) ^ (B + 4) :=
        mul_le_mul_of_nonneg_left c2 (by linarith)
      linarith
    have h_k_nu_le_one : (k : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have h_k_pow_six_le : (k : ℝ) ^ 6 ≤ N := by
        have : k ^ 6 ≤ N := le_of_lt (lt_of_le_of_lt
          (Nat.pow_le_pow_right (by omega) (by unfold matrix_right_inverse; norm_num)) hN)
        exact_mod_cast this
      have transition_bound : (k : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (k : ℝ) = ((k : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) h_k_pow_six_le (by norm_num)
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
      exact (div_le_one hpos).2 transition_bound
    have linear_le_tower : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have exp_le_height_bound : Real.log (2 * N) ≤ Real.log (6 * N) := Real.log_le_log (by linarith) (by linarith)
    have h_r_lt_poly_f : normalized_log_height_elliptic_torsion_conjecture (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) p_adic_prime_nonzero ≤ (d' : ℝ) * normalized_log_height_elliptic_torsion_conjecture (peirce_condition W) fr.frame_lambda_in_torsion_field := by nlinarith
    have key := frame_lambda_nonzero_and_j_invariant.height_bound_inequality_frame_lambda_nonzero_and_j_invariant (A * (n0 : ℝ) ^ B) d' k (Core.bounded_by_rho k) ((N : ℝ) ^ (-(1 / 6 : ℝ)))
      (Real.log (2 * N)) (Real.log (6 * N)) (normalized_log_height_elliptic_torsion_conjecture (peirce_condition W) fr.frame_lambda_in_torsion_field) (normalized_log_height_elliptic_torsion_conjecture (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) p_adic_prime_nonzero)
      (normalized_log_discriminant_elliptic_torsion_conjecture (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field)) (weighted_sum_sieve_parameters_and_approximation fr.lam) (by positivity) (by linarith) h_a_le_d hk' hM (by positivity) h_k_nu_le_one linear_le_tower exp_le_height_bound
      h_log_bound_30 hh hR h_r_lt_poly_f h_main_result_7 h h_measure_bound_5
    have : 0 ≤ weighted_sum_sieve_parameters_and_approximation fr.lam + 1 := by linarith
    linarith

theorem conditional_height_inequality_result : weierstrass_torsion_bound_conjecture_elliptic_curve_torsion_height_bounds → G.height_ratio_bound_under_ring_hom_height_bounds_and_derivations_3 → G.mahler_measure_nonneg_formula → G.equivariant_function_space → uniform_scaling_bound :=
  fun hd hf hr hj _ spectrum_map_composition zmod_two_2 => cardinality_bound_or_descent_result hj (main_theorem_chain_three_result hd hf hr spectrum_map_composition zmod_two_2)

end elliptic_torsion_conjecture.F
