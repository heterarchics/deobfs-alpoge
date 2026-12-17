import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open Complex

private lemma integral_inverse_quadratic (s r Y : ℝ) (hs : 0 < s) (hr : 0 < r) (hrs : r ^ 2 = s) :
    ∫ α in (1 : ℝ)..Y, 1 / (α ^ 2 + s) =
      (Real.arctan (Y / r) - Real.arctan (1 / r)) / r := by
  have hcont : Continuous (fun α : ℝ => 1 / (α ^ 2 + s)) := by
    refine continuous_const.div (by fun_prop) (fun α => ?_)
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun α => Real.arctan (α / r) / r)]
  · ring
  · intro x _
    have h1 := ((Real.hasDerivAt_arctan (x / r)).comp x ((hasDerivAt_id x).div_const r)).div_const r
    convert h1 using 1
    simp only [Function.comp, id]
    field_simp
    rw [hrs]
    ring
  · exact hcont.intervalIntegrable _ _

private lemma arctan_two_upper_bound : Real.arctan 2 ≤ Real.pi / 4 + 1 / 3 := by
  have h := Real.arctan_add (x := 1) (y := 1 / 3) (by norm_num)
  have h2 : ((1 : ℝ) + 1 / 3) / (1 - 1 * (1 / 3)) = 2 := by norm_num
  rw [h2, Real.arctan_one] at h
  have h3 : Real.arctan (1 / 3) ≤ 1 / 3 := Real.arctan_le_self (by norm_num)
  linarith

theorem integral_lower_bound_zeta_zero_counting_bounds (T Y γ : ℝ) (hT : 1 ≤ T) (hY : 2 * T ≤ Y) :
    min (1 / √(1 / 4 + γ ^ 2)) (T / (1 / 4 + γ ^ 2)) ≤
      2 / Real.pi * (∫ α in (1 : ℝ)..Y, 1 / (α ^ 2 + γ ^ 2)) +
        12 / (Real.pi * (9 / 4 + γ ^ 2)) + 4 / Real.pi * (Y / (Y ^ 2 + γ ^ 2)) := by
  set s : ℝ := 1 / 4 + γ ^ 2 with h_s_def
  have hs : 0 < s := by positivity
  set r : ℝ := √s with h_r_def
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hrs : r ^ 2 = s := Real.sq_sqrt hs.le
  have h_r_bound_le_qy : 1 ≤ Y := by linarith
  have log_height_nonneg_2 : 0 < Y := by linarith
  have hpi := Real.pi_pos
  have h_pi_gt_three := Real.pi_gt_three
  have pi_le_four_2 := Real.pi_lt_d2
  have hγs : γ ^ 2 ≤ s := by rw [h_s_def]; linarith
  have pow_eq_3 : (9 / 4 + γ ^ 2) = 2 + s := by rw [h_s_def]; ring
  have h_continuous_inv : Continuous (fun α : ℝ => 1 / (α ^ 2 + s)) := by
    refine continuous_const.div (by fun_prop) (fun α => ?_)
    positivity
  have cont_on_inv : ContinuousOn (fun α : ℝ => 1 / (α ^ 2 + γ ^ 2)) (Set.uIcc 1 Y) := by
    refine continuousOn_const.div (by fun_prop) (fun α hα => ?_)
    rw [Set.uIcc_of_le h_r_bound_le_qy] at hα
    have : 1 ≤ α := hα.1
    positivity
  have hJI : ∫ α in (1 : ℝ)..Y, 1 / (α ^ 2 + s) ≤ ∫ α in (1 : ℝ)..Y, 1 / (α ^ 2 + γ ^ 2) := by
    refine intervalIntegral.integral_mono_on h_r_bound_le_qy (h_continuous_inv.intervalIntegrable _ _)
      cont_on_inv.intervalIntegrable (fun α hα => ?_)
    have : 1 ≤ α := hα.1
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hI0 : 0 ≤ ∫ α in (1 : ℝ)..Y, 1 / (α ^ 2 + γ ^ 2) := by
    refine intervalIntegral.integral_nonneg h_r_bound_le_qy (fun α hα => ?_)
    have : 1 ≤ α := hα.1
    positivity
  have hK0 : 0 ≤ 12 / (Real.pi * (9 / 4 + γ ^ 2)) := by positivity
  rcases le_or_gt r Y with h_div_mul_cancel | h_div_mul_cancel
  ·
    have exists_orthogonal_nilpotent_element : min (1 / r) (T / s) ≤ 1 / r := min_le_left _ _
    have left_kernel_of_one_minus_eps := integral_inverse_quadratic s r Y hs hr hrs
    have hinv : Real.arctan (r / Y) = Real.pi / 2 - Real.arctan (Y / r) := by
      rw [← Real.arctan_inv_of_pos (by positivity), inv_div]
    have fiber_product_construction : 1 / r = 2 / Real.pi * ((∫ α in (1 : ℝ)..Y, 1 / (α ^ 2 + s)) +
        Real.arctan (1 / r) / r + Real.arctan (r / Y) / r) := by
      rw [left_kernel_of_one_minus_eps, hinv]
      field_simp
      ring
    have norm_inv_two_real_le_one : 1 / 2 ≤ r := by
      nlinarith [hrs, hγs, sq_nonneg γ]
    have hA : Real.arctan (1 / r) / r ≤ 6 / (2 + s) := by
      rcases le_or_gt (2 / 5) s with pfaffian_as_determinant_of_submatrix | pfaffian_as_determinant_of_submatrix
      · have h1 : Real.arctan (1 / r) ≤ 1 / r := Real.arctan_le_self (by positivity)
        calc Real.arctan (1 / r) / r ≤ (1 / r) / r := by gcongr
          _ = 1 / s := by rw [← hrs]; field_simp
          _ ≤ 6 / (2 + s) := by
            rw [div_le_div_iff₀ hs (by positivity)]; linarith
      · have h1 : Real.arctan (1 / r) ≤ Real.arctan 2 := by
          apply Real.arctan_mono
          rw [div_le_iff₀ hr]; linarith
        have h2 : 0 ≤ Real.arctan (1 / r) := Real.arctan_nonneg.mpr (by positivity)
        have h3 : 1 / r ≤ 2 := by rw [div_le_iff₀ hr]; linarith
        have h4 := arctan_two_upper_bound
        calc Real.arctan (1 / r) / r = Real.arctan (1 / r) * (1 / r) := by ring
          _ ≤ Real.arctan 2 * 2 := by
            apply mul_le_mul h1 h3 (by positivity)
            exact le_trans h2 h1
          _ ≤ 5 / 2 := by linarith
          _ ≤ 6 / (2 + s) := by
            rw [le_div_iff₀ (by positivity)]; linarith
    have hB : Real.arctan (r / Y) / r ≤ 2 * Y / (Y ^ 2 + γ ^ 2) := by
      have h1 : Real.arctan (r / Y) ≤ r / Y := Real.arctan_le_self (by positivity)
      have h_gamma_sq_le : γ ^ 2 ≤ Y ^ 2 := by nlinarith
      calc Real.arctan (r / Y) / r ≤ (r / Y) / r := by gcongr
        _ = 1 / Y := by field_simp
        _ ≤ 2 * Y / (Y ^ 2 + γ ^ 2) := by
          rw [div_le_div_iff₀ log_height_nonneg_2 (by positivity)]; nlinarith
    calc min (1 / r) (T / s) ≤ 1 / r := exists_orthogonal_nilpotent_element
      _ = 2 / Real.pi * ((∫ α in (1 : ℝ)..Y, 1 / (α ^ 2 + s)) +
        Real.arctan (1 / r) / r + Real.arctan (r / Y) / r) := fiber_product_construction
      _ ≤ 2 / Real.pi * ((∫ α in (1 : ℝ)..Y, 1 / (α ^ 2 + γ ^ 2)) +
        6 / (2 + s) + 2 * Y / (Y ^ 2 + γ ^ 2)) := by
          gcongr
      _ = 2 / Real.pi * (∫ α in (1 : ℝ)..Y, 1 / (α ^ 2 + γ ^ 2)) +
        12 / (Real.pi * (9 / 4 + γ ^ 2)) + 4 / Real.pi * (Y / (Y ^ 2 + γ ^ 2)) := by
          rw [pow_eq_3]
          field_simp
          ring
  ·
    have exists_orthogonal_nilpotent_element : min (1 / r) (T / s) ≤ T / s := min_le_right _ _
    have h_im_symm : Y ^ 2 < s := by rw [← hrs]; nlinarith
    have hden : 0 < Y ^ 2 + γ ^ 2 := by positivity
    have h1 : T / s ≤ Y / (Y ^ 2 + γ ^ 2) := by
      rw [div_le_div_iff₀ hs hden]
      nlinarith
    have h2 : Y / (Y ^ 2 + γ ^ 2) ≤ 4 / Real.pi * (Y / (Y ^ 2 + γ ^ 2)) := by
      have q_lam_sq_nonneg : 1 ≤ 4 / Real.pi := by rw [le_div_iff₀ hpi]; linarith
      have : 0 ≤ Y / (Y ^ 2 + γ ^ 2) := by positivity
      nlinarith
    have h3 : 0 ≤ 2 / Real.pi * ∫ α in (1 : ℝ)..Y, 1 / (α ^ 2 + γ ^ 2) := by positivity
    linarith

end zeta_zero_counting_bounds
end invariant_function_structure
