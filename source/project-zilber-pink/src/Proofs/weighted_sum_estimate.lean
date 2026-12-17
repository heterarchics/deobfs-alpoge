import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.gamma_log_expression
import Proofs.zeta_zero_sum_growth_bound
import Proofs.dirichlet_series_mangoldt
import Proofs.zeta_zero_weighted_sum_bounds
import Proofs.sum_step_bounds

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open Complex

private lemma explicit_constant_expression_nonneg (l A M T : ℝ) (hl : 0 ≤ l) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hT : 10 ≤ T) : 0 ≤ explicit_constant_expression_zeta_zero_counting_bounds l A M T := by
  unfold explicit_constant_expression_zeta_zero_counting_bounds
  have hL : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_le_four]
  have hq : 0 ≤ Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4 := by
    nlinarith [sq_nonneg (Real.log (2 * T) - 9 / 5)]
  have hr : 0 ≤ 1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2) := by
    have : 0 < 2 * T - 1 / 2 := by linarith
    have : 0 < 2 * T + 1 / 2 := by linarith
    positivity
  have span_of_bilinear_pair : 0 ≤ l / 2 * Real.log (2 * T) +
      A * (Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4) + 11 / 5 * M := by
    nlinarith [mul_nonneg hl hL, mul_nonneg hA hq]
  have span_of_pair : 0 ≤ l / 2 + 3 / 2 * M + 3 / 2 * A := by linarith
  have normalized_projection_continuity : 0 ≤ l / 2 + M * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) +
      A * (Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10) := by
    nlinarith [mul_nonneg hM hr, mul_nonneg hA (by linarith : 0 ≤ Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10)]
  have hp := Real.pi_pos
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) span_of_bilinear_pair) (mul_nonneg (by positivity) span_of_pair))
    (mul_nonneg (by positivity) normalized_projection_continuity)

private lemma complex_abs_of_real_sum_diff (sign_form : ℕ → ℝ) (μ y h : ℝ) :
    ‖(∑ n ∈ Finset.Iic ⌊y + h⌋₊, ((sign_form n : ℝ) : ℂ) * (((y + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Iic ⌊y⌋₊, ((sign_form n : ℝ) : ℂ) * ((y : ℂ) - n)) -
      (h : ℂ) * ((μ : ℝ) : ℂ) * ((y + h / 2 - 3 / 2 : ℝ) : ℂ)‖ =
    |(∑ n ∈ Finset.Iic ⌊y + h⌋₊, sign_form n * (y + h - n) - ∑ n ∈ Finset.Iic ⌊y⌋₊, sign_form n * (y - n)) -
      h * μ * (y + h / 2 - 3 / 2)| := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  push_cast
  ring

theorem weighted_sum_core_estimate {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.core_conditions (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.functional_equation_symmetry (fun s => ∏ j ∈ S, F j s)) (w : ι → ℂ) (ω : ℝ)
    (hw : ∀ j ∈ S, ‖w j‖ ≤ ω)
    (hpos : ∀ n : ℕ, 0 ≤ (∑ j ∈ S, w j * c j n).re ∧ (∑ j ∈ S, w j * c j n).im = 0)
    (hM : (∑ j ∈ S, w j * (m j : ℂ)).im = 0) (x : ℝ) (hx : 16 ≤ x) :
    |∑ n ∈ Finset.Iic ⌊x⌋₊, (∑ j ∈ S, w j * c j n).re - (∑ j ∈ S, w j * (m j : ℂ)).re * x| ≤
      ω * auxiliary_function_x (∑ j ∈ S, Real.log (Q j)) (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) (∑ j ∈ S, (m j : ℝ)) x := by
  rcases S.eq_empty_or_nonempty with hS | kernel_nonzero
  · subst hS
    simp [auxiliary_function_x, explicit_constant_expression_zeta_zero_counting_bounds]
  obtain ⟨ring_int_embedding, hj0⟩ := kernel_nonzero
  have hω : 0 ≤ ω := le_trans (norm_nonneg _) (hw ring_int_embedding hj0)
  have hx0 : 0 ≤ x := by linarith
  have four_le_sqrt_x : 4 ≤ √x := by
    rw [show (4 : ℝ) = √16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0
  have hh : 0 < √x := by linarith
  have h_mem_support : 2 ≤ x - √x := by
    nlinarith [mul_nonneg (sub_nonneg.2 four_le_sqrt_x) (by linarith : (0 : ℝ) ≤ √x + 1)]
  have hxh : √x ≤ x := by linarith
  obtain ⟨sign_form, tower_eq_product⟩ : ∃ sign_form : ℕ → ℝ, sign_form = fun n => (∑ j ∈ S, w j * c j n).re := ⟨_, rfl⟩
  have h_place_height : ∀ n, 0 ≤ sign_form n := fun n => by rw [tower_eq_product]; exact (hpos n).1
  have hc : ∀ n, ∑ j ∈ S, w j * c j n = ((sign_form n : ℝ) : ℂ) := fun n => by
    apply Complex.ext
    · rw [Complex.ofReal_re, tower_eq_product]
    · rw [Complex.ofReal_im]; exact (hpos n).2
  obtain ⟨μ, h_mu_def_2⟩ : ∃ μ : ℝ, μ = (∑ j ∈ S, w j * (m j : ℂ)).re := ⟨_, rfl⟩
  have w_is_integral : ∑ j ∈ S, w j * (m j : ℂ) = ((μ : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, h_mu_def_2]
    · rw [Complex.ofReal_im]; exact hM
  have mu_upper_bound : |μ| ≤ ω * ∑ j ∈ S, (m j : ℝ) := by
    rw [h_mu_def_2]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul]
    have : ‖((m j : ℕ) : ℂ)‖ = (m j : ℝ) := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (hw j hj) (Nat.cast_nonneg _)
  have hl : 0 ≤ ∑ j ∈ S, Real.log (Q j) := Finset.sum_nonneg fun j hj => by
    have := hF j hj
    unfold Core.core_conditions at this
    exact Real.log_nonneg this.2.2.2.1
  have hA : 0 ≤ ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have h_power_ineq_5 : 0 ≤ ∑ j ∈ S, (m j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have analytic_approx_3 : (1 : ℝ) ≤ 2 * (√x + 1) := by linarith
  have h_mem_filter : 2 * (x + √x) / √x ≤ 2 * (√x + 1) := by
    rw [div_le_iff₀ hh]; linarith
  have h_t : 2 * (x - √x + √x) / √x ≤ 2 * (√x + 1) := by
    rw [div_le_iff₀ hh]; linarith
  have key := sum_approximation_error_bound_zeta_zero_counting_bounds S F c m a b Q hF hsym w ω hw x (√x) (2 * (√x + 1))
    (by linarith) hh analytic_approx_3 h_mem_filter
  simp only [hc, w_is_integral] at key
  rw [complex_abs_of_real_sum_diff] at key
  have graded_eigenvector_fixed := sum_approximation_error_bound_zeta_zero_counting_bounds S F c m a b Q hF hsym w ω hw (x - √x) (√x) (2 * (√x + 1))
    h_mem_support hh analytic_approx_3 h_t
  simp only [hc, w_is_integral] at graded_eigenvector_fixed
  rw [complex_abs_of_real_sum_diff] at graded_eigenvector_fixed
  have hxx : x - √x + √x = x := by ring
  rw [hxx] at graded_eigenvector_fixed
  have bound_monotone_exponent := sum_lower_bound_by_step sign_form h_place_height x (√x) hx0 hh
  have hlo := sum_upper_bound_by_step sign_form h_place_height x (√x) hh hxh
  have hg : ∀ n, (∑ j ∈ S, w j * c j n).re = sign_form n := fun n => by rw [tower_eq_product]
  simp only [hg, ← h_mu_def_2]
  set l := ∑ j ∈ S, Real.log (Q j) with h_l_eq
  set A := ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) with ha_def_2
  set M := ∑ j ∈ S, (m j : ℝ) with matrix_def_proof
  set Z := explicit_constant_expression_zeta_zero_counting_bounds l A M (2 * (√x + 1)) with z_def_3
  set ψ := ∑ n ∈ Finset.Iic ⌊x⌋₊, sign_form n with h_cod_restrict
  have one_point_weighted_sum_probabilistic_independence_bounds : 0 ≤ Z := explicit_constant_expression_nonneg l A M _ hl hA h_power_ineq_5 (by linarith)
  have pfaffian_as_determinant_of_submatrix : √x ≤ √(x + √x) := Real.sqrt_le_sqrt (by linarith)
  have nonvanishing_log_representation : Real.log x ≤ Real.log (x + √x) := Real.log_le_log (by linarith) (by linarith)
  set positive_dot_set := √(x + √x) * Z + 4 * (l + 3 * A + 3 * M) + M * (Real.log (x + √x) + 1) +
    A * (Real.log (x + √x) + 3 / 2) with d_pow_d_pos
  have b_le_approximation : √x * Z + 4 * (l + 3 * A + 3 * M) + M * (Real.log x + 1) +
      A * (Real.log x + 3 / 2) ≤ positive_dot_set := by
    nlinarith [mul_le_mul_of_nonneg_right pfaffian_as_determinant_of_submatrix one_point_weighted_sum_probabilistic_independence_bounds, mul_le_mul_of_nonneg_left nonvanishing_log_representation h_power_ineq_5,
      mul_le_mul_of_nonneg_left nonvanishing_log_representation hA]
  have bw_one_le_m := mul_le_mul_of_nonneg_left b_le_approximation hω
  have matrix_right_inverse := abs_le.mp key
  have matrix_left_inverse := abs_le.mp graded_eigenvector_fixed
  have hU : ψ ≤ μ * (x + √x / 2 - 3 / 2) + ω * positive_dot_set := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [matrix_right_inverse.2, bound_monotone_exponent]
  have hL : μ * (x - √x + √x / 2 - 3 / 2) - ω * (√x * Z + 4 * (l + 3 * A + 3 * M) +
      M * (Real.log x + 1) + A * (Real.log x + 3 / 2)) ≤ ψ := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [matrix_left_inverse.1, hlo]
  have h_scale_nonzero : μ ≤ ω * M := (le_abs_self μ).trans mu_upper_bound
  have hm1 := mul_le_mul_of_nonneg_right h_scale_nonzero (by linarith : (0 : ℝ) ≤ √x / 2 + 3 / 2)
  have exponential_inverse_for_level_two := mul_le_mul_of_nonneg_right h_scale_nonzero (by linarith : (0 : ℝ) ≤ √x / 2 - 3 / 2)
  have h_cond_2 : 0 ≤ ω * M := mul_nonneg hω h_power_ineq_5
  have hP : positive_dot_set + M * (√x / 2 + 3 / 2) ≤ auxiliary_function_x l A M x := by
    unfold auxiliary_function_x
    rw [← z_def_3]
    linarith
  have hP' := mul_le_mul_of_nonneg_left hP hω
  rw [abs_le]
  constructor
  · linarith [hL, hm1, bw_one_le_m, hP']
  · linarith [hU, exponential_inverse_for_level_two, h_cond_2, hP']

end zeta_zero_counting_bounds
end invariant_function_structure
