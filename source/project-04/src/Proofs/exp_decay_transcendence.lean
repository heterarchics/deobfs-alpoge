import Mathlib
import Proofs.weierstrass_function_bounds
import Proofs.degree_ratio_formulas
import Proofs.mv_poly_coloring_degree
import Proofs.periodic_function_bound
import Proofs.root_unity_dft_kernel

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_operator_degree_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds

theorem exp_upper_bound_large_prime (ℓ : ℕ) (hℓ : 46000 ≤ ℓ) (x : ℝ) (hx : x ≤ 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23) :
    x ≤ Real.exp (A.sq_2 ℓ) := by
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h0 : (0 : ℝ) ≤ (ℓ : ℝ) := by linarith
  have h := Real.pow_div_factorial_le_exp (A.sq_2 ℓ) (by unfold A.sq_2; positivity) 20
  have hf : ((Nat.factorial 20 : ℕ) : ℝ) = 2432902008176640000 := by
    norm_num [Nat.factorial]
  rw [hf, A.sq_2] at h
  have apply_bound_lemma : (46000 : ℝ) ^ 17 ≤ (ℓ : ℝ) ^ 17 := pow_le_pow_left₀ (by norm_num) hL 17
  have h23 : 0 ≤ (ℓ : ℝ) ^ 23 := by positivity
  have e : ((ℓ : ℝ) ^ 2) ^ 20 = (ℓ : ℝ) ^ 23 * (ℓ : ℝ) ^ 17 := by ring
  rw [e] at h
  have : 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23 ≤ (ℓ : ℝ) ^ 23 * (ℓ : ℝ) ^ 17 / 2432902008176640000 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left apply_bound_lemma h23
    nlinarith
  unfold A.sq_2
  linarith

theorem factorial_exp_decay_upper_bound (ℓ n1 : ℕ) (hℓ : 46000 ≤ ℓ) (hlo : 2 * A.sq_2 ℓ * scaled_degree_bound_weierstrass_period_bounds ℓ / A.x0_2 ℓ ≤ n1)
    (hhi : (n1 : ℝ) ≤ 3 * A.sq_2 ℓ * scaled_degree_bound_weierstrass_period_bounds ℓ / A.x0_2 ℓ) :
    5 * ((2 * scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℝ) * (24 * n1 * A.sqrt_expression_nr ℓ + 12 * (A.exp_half_product ℓ + n1 * A.sqrt_expression_nr ℓ *
      Real.exp (Real.pi * n1 * A.x0_2 ℓ)) / Real.sinh (Real.pi * n1 * A.x0_2 ℓ)) +
      4 * A.exp_half_product ℓ * A.threshold_count ℓ ^ (2 * scaled_degree_bound_weierstrass_period_bounds ℓ) ≤ Real.exp (-(14 / 10 * A.sq_2 ℓ * scaled_degree_bound_weierstrass_period_bounds ℓ)) := by
  have h_one_le_l : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [tripled_ratio_formula_degree_23 ℓ h_one_le_l] at hhi
  have hY : 0 < A.x0_2 ℓ := by unfold A.x0_2; positivity
  set q := A.sq_2 ℓ * scaled_degree_bound_weierstrass_period_bounds ℓ with hq
  have h_approx_2 : q = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := product_formula_degree_30 ℓ
  have zero_character_bounded_denominator : 0 ≤ q := by rw [h_approx_2]; positivity
  have h_two_q_bound : 2 * q ≤ n1 * A.x0_2 ℓ := by
    have := (div_le_iff₀ hY).mp hlo
    rw [hq]; linarith
  set x := Real.pi * n1 * A.x0_2 ℓ with hx
  have hx2 : 2 * Real.pi * q ≤ x := by
    rw [hx, mul_assoc]
    nlinarith [Real.pi_pos]
  have integral_valued_implies_bounded_denominator : 1 ≤ q := by
    rw [h_approx_2]
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    nlinarith
  have hx1 : 1 ≤ x := by nlinarith [Real.pi_gt_three]
  have hex : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hS : Real.exp x / 4 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hS0 : 0 < Real.sinh x := by linarith [Real.exp_pos x]
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n1 := Nat.cast_nonneg n1
  have hε : A.sqrt_expression_nr ℓ = Real.exp (-(3 * q)) := by rw [A.sqrt_expression_nr, hq]; ring_nf
  have norm_sum_eq_m : A.exp_half_product ℓ * Real.exp (-x) ≤ Real.exp (-(3 * q)) := by
    rw [A.exp_half_product, ← Real.exp_add, Real.exp_le_exp, ← hq]
    nlinarith [Real.pi_gt_three]
  have fourier_parity : 24 * n1 * A.sqrt_expression_nr ℓ + 12 * (A.exp_half_product ℓ + n1 * A.sqrt_expression_nr ℓ * Real.exp x) / Real.sinh x ≤
      (72 * n1 + 48) * Real.exp (-(3 * q)) := by
    have hinv : 1 / Real.sinh x ≤ 4 * Real.exp (-x) := by
      rw [div_le_iff₀ hS0, Real.exp_neg]
      have : Real.exp x * (Real.exp x)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos x).ne'
      nlinarith [Real.exp_pos x, inv_pos.mpr (Real.exp_pos x)]
    have hnum : 0 ≤ 12 * (A.exp_half_product ℓ + n1 * A.sqrt_expression_nr ℓ * Real.exp x) := by
      have : 0 < A.exp_half_product ℓ := Real.exp_pos _
      have : 0 < A.sqrt_expression_nr ℓ := Real.exp_pos _
      positivity
    have h1 : 12 * (A.exp_half_product ℓ + n1 * A.sqrt_expression_nr ℓ * Real.exp x) / Real.sinh x ≤
        12 * (A.exp_half_product ℓ + n1 * A.sqrt_expression_nr ℓ * Real.exp x) * (4 * Real.exp (-x)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv hnum
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have e : 12 * (A.exp_half_product ℓ + n1 * A.sqrt_expression_nr ℓ * Real.exp x) * (4 * Real.exp (-x)) =
        48 * (A.exp_half_product ℓ * Real.exp (-x)) + 48 * n1 * A.sqrt_expression_nr ℓ * (Real.exp x * Real.exp (-x)) := by ring
    rw [e, h2] at h1
    rw [hε] at h1 ⊢
    nlinarith [Real.exp_pos (-(3 * q))]
  have hMr : A.exp_half_product ℓ * A.threshold_count ℓ ^ (2 * scaled_degree_bound_weierstrass_period_bounds ℓ) = Real.exp (-(15 / 10 * q)) := by
    rw [A.exp_half_product, A.threshold_count, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hq]
    push_cast
    ring
  set X := Real.exp (-(14 / 10 * A.sq_2 ℓ * scaled_degree_bound_weierstrass_period_bounds ℓ)) with hX
  have h_log_height_nonneg_3 : 0 < X := Real.exp_pos _
  have eval_rename_sum_inr_eq_aeval_map : Real.exp (-(3 * q)) = X * Real.exp (-(16 / 10 * q)) := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hq]; ring
  have h_exp_identity : Real.exp (-(15 / 10 * q)) = X * Real.exp (-(1 / 10 * q)) := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hq]; ring
  have hT : ((scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
    simp only [scaled_degree_bound_weierstrass_period_bounds, power_fourteen]; push_cast; ring
  have s1 : Real.exp (-(1 / 10 * q)) ≤ 1 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (1 / 10 * q)
    rw [h_approx_2] at this ⊢
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    norm_num
    nlinarith
  have s2 : 10 * ((scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q)) ≤ 1 / 2 := by
    have norm_inv_two_rat_le_one := Real.quadratic_le_exp_of_nonneg zero_character_bounded_denominator
    have h_exp_mono : Real.exp q ≤ Real.exp (16 / 10 * q) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have coefficients_realizable_as_mvpolynomials : 10 * ((scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℝ) * (72 * n1 + 48) ≤ 1 / 2 * (q ^ 2 / 2) := by
      rw [hT, h_approx_2]
      have h23 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by linarith)
      have hn : 72 * (n1 : ℝ) + 48 ≤ 43200048 * (ℓ : ℝ) ^ 23 := by nlinarith
      have h_sub_ne_zero : (46000 : ℝ) ^ 9 ≤ (ℓ : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) hL 9
      have h_is_integral_15 : 0 ≤ (ℓ : ℝ) ^ 28 := by positivity
      have numeric_bound : 0 ≤ (ℓ : ℝ) ^ 51 := by positivity
      calc 10 * (2 * 10 ^ 5 * (ℓ : ℝ) ^ 28) * (72 * n1 + 48)
          ≤ 10 * (2 * 10 ^ 5 * (ℓ : ℝ) ^ 28) * (43200048 * (ℓ : ℝ) ^ 23) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 86400096 * 10 ^ 6 * (ℓ : ℝ) ^ 51 := by ring
        _ ≤ 10 ^ 10 * 46000 ^ 9 * (ℓ : ℝ) ^ 51 :=
            mul_le_mul_of_nonneg_right (by norm_num) numeric_bound
        _ = 10 ^ 10 * ((ℓ : ℝ) ^ 51 * 46000 ^ 9) := by ring
        _ ≤ 10 ^ 10 * ((ℓ : ℝ) ^ 51 * (ℓ : ℝ) ^ 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_sub_ne_zero numeric_bound) (by norm_num)
        _ = 1 / 2 * ((2 * 10 ^ 5 * (ℓ : ℝ) ^ 30) ^ 2 / 2) := by ring
    linarith
  have nilpotent_approx_bound : ((2 * scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℝ) = 2 * ((scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℝ) := by push_cast; ring
  rw [nilpotent_approx_bound, mul_assoc 4, hMr, h_exp_identity]
  have h_t_pos_2 : 0 ≤ ((scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlhs : 5 * (2 * ((scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℝ)) *
      (24 * n1 * A.sqrt_expression_nr ℓ + 12 * (A.exp_half_product ℓ + n1 * A.sqrt_expression_nr ℓ * Real.exp x) / Real.sinh x) ≤
      X * (10 * ((scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) := by
    calc 5 * (2 * ((scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℝ)) *
          (24 * n1 * A.sqrt_expression_nr ℓ + 12 * (A.exp_half_product ℓ + n1 * A.sqrt_expression_nr ℓ * Real.exp x) / Real.sinh x)
        ≤ 5 * (2 * ((scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℝ)) * ((72 * n1 + 48) * Real.exp (-(3 * q))) :=
          mul_le_mul_of_nonneg_left fourier_parity (by positivity)
      _ = X * (10 * ((scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) := by
          rw [eval_rename_sum_inr_eq_aeval_map]; ring
  have : X * (10 * ((scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) +
      4 * (X * Real.exp (-(1 / 10 * q))) ≤ X := by
    have a := mul_le_mul_of_nonneg_left s2 h_log_height_nonneg_3.le
    have b := mul_le_mul_of_nonneg_left s1 h_log_height_nonneg_3.le
    linarith
  linarith

theorem main_result_from_hypotheses_lambda_operator_degree_bounds (h1s : A.periodic_function_bound_weierstrass_function_properties) (h_deriv_ext_alg_closed : A.disk_function_bound) (h3f : A.prop_smoothness_and_periodicity) : A.grid_bound_implies_disk_bound := by
  intro l Λ ℓ K1 _ _ ι l1 r H n1 hodd hlo hhi F total_coeff_degree h_deg hg t s ht hs
  have hℓ := H.h_lower_bound_l
  have h_one_le_l : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  obtain ⟨hdt, hds, hper, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := h3f l Λ ℓ K1 ι l1 r H F total_coeff_degree h_deg
  have h_r_bound_le_qy : 1 ≤ A.x0_2 ℓ := by
    unfold A.x0_2
    exact one_le_pow₀ (by linarith)
  have h_log_ratio := hlo
  rw [doubled_ratio_formula_degree_23 ℓ h_one_le_l] at h_log_ratio
  have log_ratio_bound_snd := hhi
  rw [tripled_ratio_formula_degree_23 ℓ h_one_le_l] at log_ratio_bound_snd
  have hn1 : (1 : ℝ) ≤ n1 := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by linarith)
    nlinarith
  have x0_lower_bound : 1 / (n1 : ℝ) ≤ A.x0_2 ℓ := by
    have : 1 / (n1 : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn1
    linarith
  have h_threshold_count_nonneg : 0 < A.threshold_count ℓ := Real.exp_pos _
  have h_r_le_r_prime : A.threshold_count ℓ ≤ 1 / (n1 : ℝ) := by
    have h := exp_upper_bound_large_prime ℓ hℓ n1 log_ratio_bound_snd
    rw [A.threshold_count, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) h
  have hrr1 : A.threshold_count ℓ ≤ 1 / 2 := by
    rw [A.threshold_count]
    have hr1 : 1 ≤ A.sq_2 ℓ := by
      unfold A.sq_2
      exact one_le_pow₀ (by linarith)
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h3 : Real.exp (-A.sq_2 ℓ) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      exact h2
    linarith
  have hε0 : 0 ≤ A.sqrt_expression_nr ℓ := (Real.exp_pos _).le
  have hx0 : 0 < Real.pi * n1 * A.x0_2 ℓ := by
    have := Real.pi_pos
    positivity
  have fourier_parity : 0 ≤ 24 * n1 * A.sqrt_expression_nr ℓ + 12 * (A.exp_half_product ℓ + n1 * A.sqrt_expression_nr ℓ *
      Real.exp (Real.pi * n1 * A.x0_2 ℓ)) / Real.sinh (Real.pi * n1 * A.x0_2 ℓ) := by
    have hS := Real.sinh_pos_iff.mpr hx0
    have hM : 0 < A.exp_half_product ℓ := Real.exp_pos _
    apply add_nonneg (by positivity)
    apply div_nonneg _ hS.le
    positivity
  have mixed_sub : ∀ k : ℕ, k < 2 * scaled_degree_bound_weierstrass_period_bounds ℓ → ∀ t' : ℂ, |t'.im| ≤ 1 / (n1 : ℝ) →
      ‖A.multivariate_construction Λ ℓ F t' ((A.threshold_count ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
        ((2 * scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℂ)))‖ ≤
      24 * n1 * A.sqrt_expression_nr ℓ + 12 * (A.exp_half_product ℓ + n1 * A.sqrt_expression_nr ℓ * Real.exp (Real.pi * n1 * A.x0_2 ℓ)) /
        Real.sinh (Real.pi * n1 * A.x0_2 ℓ) := by
    intro k hk t' ht'
    have hsk := unit_circle_exp_norm_le_one ℓ (2 * scaled_degree_bound_weierstrass_period_bounds ℓ) k
    exact h1s (fun t => A.multivariate_construction Λ ℓ F t ((A.threshold_count ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) *
      Complex.I * (k : ℂ) / ((2 * scaled_degree_bound_weierstrass_period_bounds ℓ : ℕ) : ℂ)))) (A.x0_2 ℓ) (A.exp_half_product ℓ) (A.sqrt_expression_nr ℓ) n1 hodd x0_lower_bound hε0
      (hdt _ hsk) (fun t _ => hper t _) (fun t ht => homogeneous_poly_eval_bound_galois_valuation_analytic_structure t _ ht hsk)
      (fun j hj => hg j hj k hk) t' ht'
  have h_im_bound_2 : |t.im| ≤ 1 / (n1 : ℝ) := (Complex.abs_im_le_norm t).trans (ht.trans h_r_le_r_prime)
  have htY : |t.im| ≤ A.x0_2 ℓ := h_im_bound_2.trans x0_lower_bound
  have valuation_subring_integral_2 : 0 < 2 * scaled_degree_bound_weierstrass_period_bounds ℓ := by unfold scaled_degree_bound_weierstrass_period_bounds power_fourteen; positivity
  have transcendence_degree_bound_disjunction := h_deriv_ext_alg_closed (fun s => A.multivariate_construction Λ ℓ F t s) (A.exp_half_product ℓ) _ (A.threshold_count ℓ) (2 * scaled_degree_bound_weierstrass_period_bounds ℓ) valuation_subring_integral_2 h_threshold_count_nonneg hrr1 fourier_parity
    (hds t htY) (fun s hs => homogeneous_poly_eval_bound_galois_valuation_analytic_structure t s htY hs) (fun j hj => mixed_sub j hj t h_im_bound_2) s hs
  exact transcendence_degree_bound_disjunction.trans (factorial_exp_decay_upper_bound ℓ n1 hℓ hlo hhi)

theorem main_result_from_h3f (h3f : A.prop_smoothness_and_periodicity) : A.grid_bound_implies_disk_bound :=
  main_result_from_hypotheses_lambda_operator_degree_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.periodic_function_bound_second_instance elliptic_torsion_conjecture.weierstrass_period_bounds.disk_function_bound_instance_weierstrass_period_bounds h3f

end elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_operator_degree_bounds
