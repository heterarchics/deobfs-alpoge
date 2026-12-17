import Mathlib
import Proofs.mobius_beta_bounds
import Proofs.derivative_continuity
import Proofs.zero_count_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.H.mobius_transform_beta_bounds

open Metric

noncomputable section

def chi_extended {n : ℕ} (P : abc_analytic_foundation.analytic_data_structure n) (i k : Fin n) (q : ℂ) : ℂ :=
  P.φ k q - (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q

def good_set_def_mobius_transform_beta_bounds {n : ℕ} (P : abc_analytic_foundation.analytic_data_structure n) (i k : Fin n) (C X : ℝ) : Set ℂ :=
  {u | u ∈ abc_analytic_foundation.R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
    abc_analytic_foundation.mobius_fixed_point g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → is_nonscalar_matrix g)}

theorem quadratic_bound_inequality_mobius_transform_beta_bounds (c x1 d parameter_y_at_least_one y2 N : ℝ) (hy1 : 0 < parameter_y_at_least_one) (hy2 : 0 ≤ y2)
    (key : y2 * ((c * x1 + d) ^ 2 + (c * parameter_y_at_least_one) ^ 2) = N * parameter_y_at_least_one) : c ^ 2 * parameter_y_at_least_one * y2 ≤ N := by
  have : y2 * (c * parameter_y_at_least_one) ^ 2 ≤ y2 * ((c * x1 + d) ^ 2 + (c * parameter_y_at_least_one) ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hy2
  have h : parameter_y_at_least_one * (c ^ 2 * parameter_y_at_least_one * y2) ≤ parameter_y_at_least_one * N := by
    calc parameter_y_at_least_one * (c ^ 2 * parameter_y_at_least_one * y2) = y2 * (c * parameter_y_at_least_one) ^ 2 := by ring
      _ ≤ y2 * ((c * x1 + d) ^ 2 + (c * parameter_y_at_least_one) ^ 2) := this
      _ = parameter_y_at_least_one * N := by rw [key]; ring
  exact le_of_mul_le_mul_left h hy1

theorem good_set_matrix_properties {n : ℕ} (P : abc_analytic_foundation.analytic_data_structure n) (i k : Fin n) (u : ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℤ) (X C0 : ℝ) (spectrum_map_comp_4 : 1 ≤ P.residual_vector * C0) (implication_chain_17 : 2 * |P.B| ≤ C0)
    (hX : 1 ≤ X) (hu : u ∈ abc_analytic_foundation.R) (hIm : C0 * X < u.im)
    (hrel : abc_analytic_foundation.mobius_fixed_point g (P.β u i) (P.β u k)) (det_bound_divisibility : (g.det : ℝ) ≤ X)
    (hpos : 0 < P.e i ∨ 0 < P.e k) (hns : i = k → is_nonscalar_matrix g) :
    0 < P.e i ∧ 0 < P.e k ∧ i ≠ k ∧ g 1 1 ≠ 0 ∧ |(g 1 1 : ℝ)| ≤ X ∧
      chi_extended P i k (abc_analytic_foundation.e_anticommutation u) = (((g 0 1 : ℝ) / (g 1 1 : ℝ) : ℝ) : ℂ) := by
  obtain ⟨hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt⟩ := matrix_action_real_imag_split hrel
  obtain ⟨hx1, hy1⟩ := beta_bounds_on_region_R P hu i
  obtain ⟨hx2, hy2⟩ := beta_bounds_on_region_R P hu k
  have hy0 := P.residual_pos
  have h_im_ge_one_2 : 1 ≤ u.im := hu.2.2
  have u_pos : 0 < u.im := by linarith
  have h_nonneg_prod_im : (0 : ℝ) ≤ (P.e i : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) u_pos.le
  have h_div_nonneg : (0 : ℝ) ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) u_pos.le
  have im_beta_pos : 0 < (P.β u i).im := by linarith
  have beta_im_positive : 0 < (P.β u k).im := by linarith
  have hdet' : (g.det : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have hN : (0 : ℝ) < g.det := by exact_mod_cast hrel.1
  have key := determinant_identity_from_linear_system _ _ _ _ _ _ _ _ hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
  rw [← hdet'] at key
  have h_log_height_nonneg_4 : 0 < X := by linarith
  have hCX : X ≤ P.residual_vector * C0 * X := le_mul_of_one_le_left h_log_height_nonneg_4.le spectrum_map_comp_4
  have hc : g 1 0 = 0 := by
    by_contra hc
    have hc1 : 1 ≤ |(g 1 0 : ℝ)| := (integer_zero_or_abs_ge_one _).resolve_left (by exact_mod_cast hc)
    have norm_inv_two_complex_le_one : 1 ≤ (g 1 0 : ℝ) ^ 2 := by
      have := one_le_pow₀ (n := 2) hc1
      rwa [sq_abs] at this
    have quad_bound_2 := quadratic_bound_inequality_mobius_transform_beta_bounds _ _ _ _ _ _ im_beta_pos beta_im_positive.le key
    have h1 : (P.β u i).im * (P.β u k).im ≤ (g 1 0 : ℝ) ^ 2 * (P.β u i).im * (P.β u k).im := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) norm_inv_two_complex_le_one
    have h3 : X < (P.β u i).im * (P.β u k).im := by
      rcases hpos with he | he
      · have he1 : (1 : ℝ) ≤ P.e i := by exact_mod_cast he
        have h4 : u.im ≤ (P.β u i).im := by nlinarith
        have h5 : (P.β u i).im * P.residual_vector ≤ (P.β u i).im * (P.β u k).im :=
          mul_le_mul_of_nonneg_left (by linarith) im_beta_pos.le
        have reduction_coordinate_height_dichotomy : C0 * X * P.residual_vector < (P.β u i).im * P.residual_vector :=
          mul_lt_mul_of_pos_right (by linarith) hy0
        nlinarith
      · have he1 : (1 : ℝ) ≤ P.e k := by exact_mod_cast he
        have h4 : u.im ≤ (P.β u k).im := by nlinarith
        have h5 : P.residual_vector * (P.β u k).im ≤ (P.β u i).im * (P.β u k).im :=
          mul_le_mul_of_nonneg_right (by linarith) beta_im_positive.le
        have reduction_coordinate_height_dichotomy : P.residual_vector * (C0 * X) < P.residual_vector * (P.β u k).im :=
          mul_lt_mul_of_pos_left (by linarith) hy0
        nlinarith
    linarith
  have hcR : (g 1 0 : ℝ) = 0 := by exact_mod_cast hc
  rw [hcR] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt hdet'
  simp only [zero_mul, zero_add, mul_zero, sub_zero, add_zero] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt hdet'
  have matrix_det_norm_lower_bound : (0 : ℝ) < (g 0 0 : ℝ) * g 1 1 := by rw [← hdet']; exact hN
  have ha0 : g 0 0 ≠ 0 := by
    intro h; rw [show (g 0 0 : ℝ) = 0 by exact_mod_cast h] at matrix_det_norm_lower_bound; simp at matrix_det_norm_lower_bound
  have moller_character_formula : g 1 1 ≠ 0 := by
    intro h; rw [show (g 1 1 : ℝ) = 0 by exact_mod_cast h] at matrix_det_norm_lower_bound; simp at matrix_det_norm_lower_bound
  have imaginary_part_inequality : 1 ≤ |(g 0 0 : ℝ)| := (integer_zero_or_abs_ge_one _).resolve_left (by exact_mod_cast ha0)
  have moller_column_decomposition : 1 ≤ |(g 1 1 : ℝ)| := (integer_zero_or_abs_ge_one _).resolve_left (by exact_mod_cast moller_character_formula)
  have diag_product_bound : |(g 0 0 : ℝ)| * |(g 1 1 : ℝ)| ≤ X := by
    rw [← abs_mul, abs_of_pos matrix_det_norm_lower_bound, ← hdet']; exact det_bound_divisibility
  have coeff_abs_le_x : |(g 0 0 : ℝ)| ≤ X :=
    (le_mul_of_one_le_right (abs_nonneg _) moller_column_decomposition).trans diag_product_bound
  have h_diff_at_zero : |(g 1 1 : ℝ)| ≤ X :=
    (le_mul_of_one_le_left (abs_nonneg _) imaginary_part_inequality).trans diag_product_bound
  have hm : g 0 0 * (P.e i : ℤ) = g 1 1 * (P.e k : ℤ) := by
    by_contra hm
    have hm0 : g 0 0 * (P.e i : ℤ) - g 1 1 * (P.e k : ℤ) ≠ 0 := sub_ne_zero.2 hm
    have hm1 := (integer_zero_or_abs_ge_one (g 0 0 * (P.e i : ℤ) - g 1 1 * (P.e k : ℤ))).resolve_left
      (by exact_mod_cast hm0)
    push_cast at hm1
    rw [beta_imaginary_part_lower_bound, beta_imaginary_part_lower_bound] at hasFDeriv_im_of_hasDerivAt
    have hsi : |(P.φ i (abc_analytic_foundation.e_anticommutation u)).im| ≤ |P.B| :=
      (Complex.abs_im_le_norm _).trans (phi_bounded_by_B P u_pos i)
    have hsk : |(P.φ k (abc_analytic_foundation.e_anticommutation u)).im| ≤ |P.B| :=
      (Complex.abs_im_le_norm _).trans (phi_bounded_by_B P u_pos k)
    have h_linear_map : ((g 0 0 : ℝ) * P.e i - g 1 1 * P.e k) * u.im =
        (g 1 1 : ℝ) * (P.φ k (abc_analytic_foundation.e_anticommutation u)).im - g 0 0 * (P.φ i (abc_analytic_foundation.e_anticommutation u)).im := by
      linear_combination hasFDeriv_im_of_hasDerivAt
    have hB : |(g 1 1 : ℝ) * (P.φ k (abc_analytic_foundation.e_anticommutation u)).im - g 0 0 * (P.φ i (abc_analytic_foundation.e_anticommutation u)).im| ≤
        2 * |P.B| * X := by
      calc _ ≤ |(g 1 1 : ℝ) * (P.φ k (abc_analytic_foundation.e_anticommutation u)).im| + |(g 0 0 : ℝ) * (P.φ i (abc_analytic_foundation.e_anticommutation u)).im| :=
            abs_sub _ _
        _ = |(g 1 1 : ℝ)| * |(P.φ k (abc_analytic_foundation.e_anticommutation u)).im| + |(g 0 0 : ℝ)| * |(P.φ i (abc_analytic_foundation.e_anticommutation u)).im| := by
            rw [abs_mul, abs_mul]
        _ ≤ X * |P.B| + X * |P.B| := by
            apply add_le_add
            · exact mul_le_mul h_diff_at_zero hsk (abs_nonneg _) h_log_height_nonneg_4.le
            · exact mul_le_mul coeff_abs_le_x hsi (abs_nonneg _) h_log_height_nonneg_4.le
        _ = 2 * |P.B| * X := by ring
    have h7 : u.im ≤ |((g 0 0 : ℝ) * P.e i - g 1 1 * P.e k) * u.im| := by
      rw [abs_mul, abs_of_pos u_pos]
      exact le_mul_of_one_le_left u_pos.le hm1
    rw [h_linear_map] at h7
    have z_sub_x_ne_zero : 2 * |P.B| * X ≤ C0 * X := mul_le_mul_of_nonneg_right implication_chain_17 h_log_height_nonneg_4.le
    linarith
  have h_div_le : 0 < P.e k := by
    by_contra h
    have h0 : P.e k = 0 := by omega
    rw [h0] at hm
    simp only [Nat.cast_zero, mul_zero, mul_eq_zero, Nat.cast_eq_zero] at hm
    rcases hm with h1 | h1
    · exact ha0 h1
    · rcases hpos with h2 | h2 <;> omega
  have explicit_5x5_matrix : 0 < P.e i := by
    by_contra h
    have h0 : P.e i = 0 := by omega
    rw [h0] at hm
    simp only [Nat.cast_zero, mul_zero, zero_eq_mul, Nat.cast_eq_zero] at hm
    rcases hm with h1 | h1
    · exact moller_character_formula h1
    · omega
  have hik : i ≠ k := by
    intro hik
    subst hik
    have h_block_sign_eq : g 0 0 = g 1 1 := by
      have hpe : (P.e i : ℤ) ≠ 0 := by exact_mod_cast explicit_5x5_matrix.ne'
      exact mul_right_cancel₀ hpe hm
    have h_diag_entries_eq : (g 0 0 : ℝ) = g 1 1 := by exact_mod_cast h_block_sign_eq
    have hb : (g 0 1 : ℝ) = 0 := by rw [h_diag_entries_eq] at hasFDeriv_re_of_hasDerivAt; linarith
    have hb' : g 0 1 = 0 := by exact_mod_cast hb
    apply hns rfl
    refine ⟨g 0 0, ?_⟩
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply] <;> simp [hc, hb', h_block_sign_eq]
  refine ⟨explicit_5x5_matrix, h_div_le, hik, moller_character_formula, h_diff_at_zero, ?_⟩
  have h2 := hrel.2
  have h_witness_99 : (g 1 0 : ℂ) = 0 := by exact_mod_cast hc
  rw [h_witness_99, zero_mul, zero_add] at h2
  simp only [abc_analytic_foundation.analytic_data_structure.β] at h2
  have h_pos_expr : (g 0 0 : ℂ) * (P.e i : ℂ) = (g 1 1 : ℂ) * (P.e k : ℂ) := by exact_mod_cast hm
  have h_entry_ne_zero : (P.e i : ℂ) ≠ 0 := by exact_mod_cast explicit_5x5_matrix.ne'
  have h_bound_49 : (g 1 1 : ℂ) ≠ 0 := by exact_mod_cast moller_character_formula
  have hr : (P.e k : ℂ) / (P.e i : ℂ) * (g 1 1 : ℂ) = (g 0 0 : ℂ) := by
    rw [div_mul_eq_mul_div, div_eq_iff h_entry_ne_zero]
    linear_combination (-1 : ℂ) * h_pos_expr
  unfold chi_extended
  push_cast
  rw [eq_div_iff h_bound_49]
  linear_combination (-1 : ℂ) * h2 + u * h_pos_expr - P.φ i (abc_analytic_foundation.e_anticommutation u) * hr


theorem real_part_injectivity {u u' : ℂ} (hu : u ∈ abc_analytic_foundation.R) (hu' : u' ∈ abc_analytic_foundation.R) (h : abc_analytic_foundation.e_anticommutation u = abc_analytic_foundation.e_anticommutation u')
    (hasFDeriv_re_of_hasDerivAt : (u.re = 1 ∧ u'.re = 1) ∨ (u.re ≠ 1 ∧ u'.re ≠ 1)) : u = u' := by
  unfold abc_analytic_foundation.e_anticommutation at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h_two_pi_i_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm' : u = u' + m := by
    apply mul_left_cancel₀ h_two_pi_i_ne_zero
    rw [hm]; ring
  have continuous_dom_restrict : u.re = u'.re + m := by rw [hm']; simp
  obtain ⟨a0, a1, _⟩ := hu
  obtain ⟨index_three, box_power, _⟩ := hu'
  have hm0 : m = 0 := by
    rcases hasFDeriv_re_of_hasDerivAt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : (m : ℝ) = 0 := by linarith
      exact_mod_cast this
    · have h_coeff_eq_13 : u.re < 1 := lt_of_le_of_ne a1 h1
      have h2' : u'.re < 1 := lt_of_le_of_ne box_power h2
      have hlt : (m : ℝ) < 1 := by linarith
      have hgt : (-1 : ℝ) < m := by linarith
      have hlt' : m < 1 := by exact_mod_cast hlt
      have h_val_gt_one : -1 < m := by exact_mod_cast hgt
      omega
  rw [hm', hm0]; simp

theorem fiber_encard_bound (Z : Set ℂ) : (abc_analytic_foundation.R ∩ abc_analytic_foundation.e_anticommutation ⁻¹' Z).encard ≤ 2 * Z.encard := by
  set T := abc_analytic_foundation.R ∩ abc_analytic_foundation.e_anticommutation ⁻¹' Z
  have hsplit : T = (T ∩ {u | u.re = 1}) ∪ (T ∩ {u | u.re ≠ 1}) := by
    ext u; by_cases h : u.re = 1 <;> simp [h]
  have h1 : (T ∩ {u | u.re = 1}).encard ≤ Z.encard := by
    have hinj : Set.InjOn abc_analytic_foundation.e_anticommutation (T ∩ {u | u.re = 1}) := by
      intro u hu u' hu' h
      exact real_part_injectivity hu.1.1 hu'.1.1 h (Or.inl ⟨hu.2, hu'.2⟩)
    rw [← hinj.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1.2
  have h2 : (T ∩ {u | u.re ≠ 1}).encard ≤ Z.encard := by
    have hinj : Set.InjOn abc_analytic_foundation.e_anticommutation (T ∩ {u | u.re ≠ 1}) := by
      intro u hu u' hu' h
      exact real_part_injectivity hu.1.1 hu'.1.1 h (Or.inr ⟨hu.2, hu'.2⟩)
    rw [← hinj.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1.2
  rw [hsplit, two_mul]
  exact (Set.encard_union_le _ _).trans (add_le_add h1 h2)

theorem adjoin_eq_ratios (b d index_three d0 : ℤ) (hd : d ≠ 0) (moller_character_formula : d0 ≠ 0) (X : ℝ) (h_diff_at_zero : |(d : ℝ)| ≤ X)
    (h_d0_bound : |(d0 : ℝ)| ≤ X) (h : |(b : ℝ) / d - index_three / d0| < 1 / X ^ 2) :
    (b : ℝ) / d = index_three / d0 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have h_d0_ne_zero_2 : (d0 : ℝ) ≠ 0 := by exact_mod_cast moller_character_formula
  by_contra kernel_nonzero
  have heq : (b : ℝ) / d - index_three / d0 = ((b * d0 - index_three * d : ℤ) : ℝ) / ((d : ℝ) * d0) := by
    push_cast; field_simp
  have hm : b * d0 - index_three * d ≠ 0 := by
    intro hm
    apply kernel_nonzero
    rw [div_eq_div_iff hdR h_d0_ne_zero_2]
    have : ((b * d0 - index_three * d : ℤ) : ℝ) = 0 := by exact_mod_cast hm
    push_cast at this
    linarith
  have hm1 := (integer_zero_or_abs_ge_one (b * d0 - index_three * d)).resolve_left (by exact_mod_cast hm)
  rw [heq, abs_div, abs_mul] at h
  have hpos : 0 < |(d : ℝ)| * |(d0 : ℝ)| := mul_pos (abs_pos.2 hdR) (abs_pos.2 h_d0_ne_zero_2)
  have h_log_height_nonneg_4 : 0 ≤ X := (abs_nonneg _).trans h_diff_at_zero
  have hle : |(d : ℝ)| * |(d0 : ℝ)| ≤ X ^ 2 := by
    rw [sq]; exact mul_le_mul h_diff_at_zero h_d0_bound (abs_nonneg _) h_log_height_nonneg_4
  have h3 : 1 / X ^ 2 ≤ 1 / (|(d : ℝ)| * |(d0 : ℝ)|) := one_div_le_one_div_of_le hpos hle
  have h4 : 1 / (|(d : ℝ)| * |(d0 : ℝ)|) ≤ |((b * d0 - index_three * d : ℤ) : ℝ)| / (|(d : ℝ)| * |(d0 : ℝ)|) :=
    div_le_div_of_nonneg_right hm1 hpos.le
  linarith

theorem exp_neg_two_pi_y_small (C X t : ℝ) (hC : 1 ≤ C) (hX : 1 ≤ X) (ht : C * X < t) :
    Real.exp (-2 * Real.pi * t) < 1 / C ∧ 2 * C * X ^ 2 * Real.exp (-2 * Real.pi * t) < 1 := by
  have hE : Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) = 1 := by
    rw [← Real.exp_add, show 2 * Real.pi * t + -2 * Real.pi * t = 0 by ring, Real.exp_zero]
  have hpi := Real.pi_gt_three
  have hCX : C ≤ C * X := le_mul_of_one_le_right (by linarith) hX
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have hep := Real.exp_pos (-2 * Real.pi * t)
  have hq := Real.quadratic_le_exp_of_nonneg (x := 2 * Real.pi * t) (by positivity)
  constructor
  · have h1 : C < Real.exp (2 * Real.pi * t) := by nlinarith
    rw [lt_div_iff₀ (by linarith)]
    calc Real.exp (-2 * Real.pi * t) * C < Real.exp (-2 * Real.pi * t) * Real.exp (2 * Real.pi * t) :=
          mul_lt_mul_of_pos_left h1 hep
      _ = 1 := by rw [mul_comm, hE]
  · have h2 : (C * X) ^ 2 < t ^ 2 := by
      have : 0 ≤ C * X := by positivity
      nlinarith
    have h3 : C * X ^ 2 ≤ (C * X) ^ 2 := by
      have : C * X ^ 2 ≤ C * (C * X ^ 2) := le_mul_of_one_le_left (by positivity) hC
      nlinarith
    have pi_sq_ge_one : 1 ≤ Real.pi ^ 2 := by nlinarith
    have h4 : 2 * t ^ 2 ≤ (2 * Real.pi * t) ^ 2 / 2 := by
      have : t ^ 2 ≤ Real.pi ^ 2 * t ^ 2 := le_mul_of_one_le_left (sq_nonneg t) pi_sq_ge_one
      calc 2 * t ^ 2 ≤ 2 * (Real.pi ^ 2 * t ^ 2) := by linarith
        _ = (2 * Real.pi * t) ^ 2 / 2 := by ring
    have h1 : 2 * C * X ^ 2 < Real.exp (2 * Real.pi * t) := by nlinarith
    calc 2 * C * X ^ 2 * Real.exp (-2 * Real.pi * t)
        < Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) := mul_lt_mul_of_pos_right h1 hep
      _ = 1 := hE

theorem phi_ratio_differentiable {n : ℕ} (P : abc_analytic_foundation.analytic_data_structure n) (i k : Fin n) :
    DifferentiableOn ℂ (chi_extended P i k) (ball 0 1) :=
  (P.diff k).sub ((differentiableOn_const _).mul (P.diff i))

theorem phi_ratio_norm_bound {n : ℕ} (P : abc_analytic_foundation.analytic_data_structure n) (i k : Fin n) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ‖chi_extended P i k q‖ ≤ |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := by
  have hr0 : (0 : ℝ) ≤ (P.e k : ℝ) / (P.e i : ℝ) := by positivity
  have h1 := (P.bound k q hq).trans (le_abs_self P.B)
  have h2 := (P.bound i q hq).trans (le_abs_self P.B)
  unfold chi_extended
  calc ‖P.φ k q - (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q‖
      ≤ ‖P.φ k q‖ + ‖(((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q‖ := norm_sub_le _ _
    _ = ‖P.φ k q‖ + (P.e k : ℝ) / (P.e i : ℝ) * ‖P.φ i q‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    _ ≤ |P.B| + (P.e k : ℝ) / (P.e i : ℝ) * |P.B| := by
        apply add_le_add h1
        exact mul_le_mul_of_nonneg_left h2 hr0
    _ = |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := by ring

theorem phi_ratio_lipschitz {n : ℕ} (P : abc_analytic_foundation.analytic_data_structure n) (i k : Fin n) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ‖chi_extended P i k q - chi_extended P i k 0‖ ≤ 2 * (|P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ))) * ‖q‖ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hmaps : Set.MapsTo (chi_extended P i k) (ball 0 1)
      (closedBall (chi_extended P i k 0) (2 * (|P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ))))) := by
    intro z hz
    rw [mem_closedBall]
    calc dist (chi_extended P i k z) (chi_extended P i k 0) ≤ ‖chi_extended P i k z‖ + ‖chi_extended P i k 0‖ := dist_le_norm_add_norm _ _
      _ ≤ _ := by linarith [phi_ratio_norm_bound P i k z hz, phi_ratio_norm_bound P i k 0 h0]
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (phi_ratio_differentiable P i k) hmaps hq
  rw [dist_eq_norm, dist_zero_right, div_one] at this
  exact this

theorem exists_q_avoids_value {n : ℕ} (P : abc_analytic_foundation.analytic_data_structure n) (S₀ : Finset (Fin n)) (i k : Fin n)
    (hind : abc_analytic_foundation.Indep P S₀) (hi : i ∈ S₀) (hk : k ∈ S₀) (hik : i ≠ k) (explicit_5x5_matrix : 0 < P.e i)
    (v0 : ℂ) : ∃ q ∈ ball (0 : ℂ) 1, chi_extended P i k q ≠ v0 := by
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  let r : ℂ := (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ)
  let Q : MvPolynomial S₀ ℂ := MvPolynomial.X ⟨k, hk⟩ - MvPolynomial.C r * MvPolynomial.X ⟨i, hi⟩ -
    MvPolynomial.C v0
  have h_entry_ne_zero : (P.e i : ℂ) ≠ 0 := by exact_mod_cast explicit_5x5_matrix.ne'
  have hr : r * (P.e i : ℂ) = (P.e k : ℂ) := by
    simp only [r]; push_cast; field_simp
  have hQ : Q = 0 := by
    apply hind
    intro u hu
    have hq := hcon (abc_analytic_foundation.e_anticommutation u) (mobius_in_unit_ball hu)
    simp only [Q, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, abc_analytic_foundation.analytic_data_structure.β]
    unfold chi_extended at hq
    linear_combination hq - u * hr
  have aeval_homogeneous_scaling_independence_valuation := congrArg (MvPolynomial.eval (fun s : S₀ => if (s : Fin n) = k then v0 + 1 else 0)) hQ
  simp [Q, hik] at aeval_homogeneous_scaling_independence_valuation

end


open abc_analytic_foundation.A in
theorem exists_finite_bound {n : ℕ} (P : abc_analytic_foundation.analytic_data_structure n) (S₀ : Finset (Fin n)) (i k : Fin n)
    (hind : abc_analytic_foundation.Indep P S₀) (hi : i ∈ S₀ ∨ P.e i = 0) (hk : k ∈ S₀ ∨ P.e k = 0)
    (hpos : 0 < P.e i ∨ 0 < P.e k) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → (good_set_def_mobius_transform_beta_bounds P i k C X).Finite ∧ ((good_set_def_mobius_transform_beta_bounds P i k C X).ncard : ℝ) ≤ C := by
  have hy0 := P.residual_pos
  have hB0 := abs_nonneg P.B
  have integral_in_alg_closure : 0 < 1 / P.residual_vector := one_div_pos.2 hy0
  by_cases log_bound : 0 < P.e i ∧ 0 < P.e k ∧ i ≠ k
  swap
  · refine ⟨1 / P.residual_vector + 2 * |P.B|, fun X hX => ?_⟩
    have spectrum_map_comp_4 : 1 ≤ P.residual_vector * (1 / P.residual_vector + 2 * |P.B|) := by
      rw [mul_add, mul_one_div_cancel hy0.ne']
      have := mul_nonneg hy0.le (by positivity : (0 : ℝ) ≤ 2 * |P.B|)
      linarith
    have hempty : good_set_def_mobius_transform_beta_bounds P i k (1 / P.residual_vector + 2 * |P.B|) X = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro u ⟨hu, hIm, g, hrel, det_bound_divisibility, hns⟩
      obtain ⟨h1, h2, h3, -⟩ :=
        good_set_matrix_properties P i k u g X _ spectrum_map_comp_4 (by linarith) hX hu hIm hrel det_bound_divisibility hpos hns
      exact log_bound ⟨h1, h2, h3⟩
    rw [hempty, Set.ncard_empty]
    refine ⟨Set.finite_empty, ?_⟩
    push_cast
    positivity
  obtain ⟨explicit_5x5_matrix, h_div_le, hik⟩ := log_bound
  have hiS : i ∈ S₀ := hi.resolve_right explicit_5x5_matrix.ne'
  have h_local_property : k ∈ S₀ := hk.resolve_right h_div_le.ne'
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := ⟨_, rfl⟩
  have omega1_relation : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨μ, κ, hA⟩ := uniform_nonvanishing_bound_abc_approximation_bounds_3 2 ![fun _ => (1 : ℂ), chi_extended P i k] (ball 0 1) {0} (1 / 4)
    isOpen_ball ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩)
    (by
      intro j
      fin_cases j
      · exact differentiableOn_const _
      · exact phi_ratio_differentiable P i k)
    isCompact_singleton (by norm_num) (by norm_num)
    (by
      intro ζ hζ
      rw [Set.mem_singleton_iff.1 hζ]
      exact ball_subset_ball (by norm_num))
  have hsum : ∀ v0 q : ℂ,
      ∑ j, (![-v0, 1] : Fin 2 → ℂ) j * (![fun _ => (1 : ℂ), chi_extended P i k] : Fin 2 → ℂ → ℂ) j q =
        chi_extended P i k q - v0 := by
    intro v0 q
    simp [Fin.sum_univ_two]
    ring
  have rank_bound_inequality_2 : ∀ v0 : ℂ, rank_bound_inequality μ κ (1 / 4)
      (fun q => ∑ j, (![-v0, 1] : Fin 2 → ℂ) j *
        (![fun _ => (1 : ℂ), chi_extended P i k] : Fin 2 → ℂ → ℂ) j q) 0 := by
    intro v0
    obtain ⟨q, hq, kernel_nonzero⟩ := exists_q_avoids_value P S₀ i k hind hiS h_local_property hik explicit_5x5_matrix v0
    exact hA _ ⟨q, hq, by rw [hsum]; exact sub_ne_zero.2 kernel_nonzero⟩ 0 (Set.mem_singleton 0)
  have hκ : 1 ≤ κ := (rank_bound_inequality_2 0).1
  have hθ : 0 < root_element μ κ := by
    unfold root_element
    have : 0 < κ := by linarith
    positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = 1 / P.residual_vector + 2 * |P.B| + (2 * M + 1) + 4 / root_element μ κ + 2 * (μ : ℝ) := ⟨_, rfl⟩
  have h_pos_four_div : 0 < 4 / root_element μ κ := by positivity
  have hμ0 : (0 : ℝ) ≤ 2 * (μ : ℝ) := by positivity
  have h_one_le_c : 1 ≤ C := by rw [hC]; linarith
  have spectrum_map_comp_4 : 1 ≤ P.residual_vector * C := by
    have : P.residual_vector * C = 1 + P.residual_vector * (2 * |P.B| + (2 * M + 1) + 4 / root_element μ κ + 2 * (μ : ℝ)) := by
      rw [hC]; field_simp; ring
    rw [this]
    have := mul_nonneg hy0.le (by positivity : (0 : ℝ) ≤ 2 * |P.B| + (2 * M + 1) +
      4 / root_element μ κ + 2 * (μ : ℝ))
    linarith
  have implication_chain_17 : 2 * |P.B| ≤ C := by rw [hC]; linarith
  have valuation_bound_4 : 2 * M ≤ C := by rw [hC]; linarith
  have nonarch_absval_prop : 4 / root_element μ κ ≤ C := by rw [hC]; linarith
  have denom_clearing : 2 * (μ : ℝ) ≤ C := by rw [hC]; linarith
  refine ⟨C, fun X hX => ?_⟩
  have h_log_height_nonneg_4 : 0 < X := by linarith
  have existence_special_eigenvector : ∀ u ∈ good_set_def_mobius_transform_beta_bounds P i k C X, ∃ b d : ℤ, d ≠ 0 ∧ |(d : ℝ)| ≤ X ∧
      chi_extended P i k (abc_analytic_foundation.e_anticommutation u) = (((b : ℝ) / (d : ℝ) : ℝ) : ℂ) ∧
        ‖abc_analytic_foundation.e_anticommutation u‖ < root_element μ κ * (1 / 4) ∧
          ‖chi_extended P i k (abc_analytic_foundation.e_anticommutation u) - chi_extended P i k 0‖ < 1 / (2 * X ^ 2) := by
    rintro u ⟨hu, hIm, g, hrel, det_bound_divisibility, hns⟩
    obtain ⟨-, -, -, moller_character_formula, h_diff_at_zero, hχ⟩ := good_set_matrix_properties P i k u g X C spectrum_map_comp_4 implication_chain_17 hX hu hIm hrel det_bound_divisibility hpos hns
    obtain ⟨he1, e2_intertwining⟩ := exp_neg_two_pi_y_small C X u.im h_one_le_c hX hIm
    have hnorm : ‖abc_analytic_foundation.e_anticommutation u‖ = Real.exp (-2 * Real.pi * u.im) := abc_analytic_foundation.q_param_norm_formula u
    refine ⟨g 0 1, g 1 1, moller_character_formula, h_diff_at_zero, hχ, ?_, ?_⟩
    · rw [hnorm]
      have h5 : 1 / C ≤ root_element μ κ * (1 / 4) := by
        rw [one_div_le (by linarith) (by positivity)]
        calc 1 / (root_element μ κ * (1 / 4)) = 4 / root_element μ κ := by field_simp
          _ ≤ C := nonarch_absval_prop
      linarith
    · have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := phi_ratio_lipschitz P i k (abc_analytic_foundation.e_anticommutation u) (mobius_in_unit_ball (by linarith [hu.2.2]))
      rw [← hM, hnorm] at nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
      have hep := Real.exp_pos (-2 * Real.pi * u.im)
      have reduction_coordinate_height_dichotomy : 2 * M * Real.exp (-2 * Real.pi * u.im) * (2 * X ^ 2) < 1 := by
        have : 2 * M * Real.exp (-2 * Real.pi * u.im) * (2 * X ^ 2) ≤
            2 * C * X ^ 2 * Real.exp (-2 * Real.pi * u.im) := by
          have h7 : 0 ≤ Real.exp (-2 * Real.pi * u.im) * (X ^ 2) := by positivity
          nlinarith
        linarith
      have z_sub_x_ne_zero : 2 * M * Real.exp (-2 * Real.pi * u.im) < 1 / (2 * X ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]; exact reduction_coordinate_height_dichotomy
      linarith
  by_cases kernel_nonzero : (good_set_def_mobius_transform_beta_bounds P i k C X).Nonempty
  · obtain ⟨u0, hu0⟩ := kernel_nonzero
    obtain ⟨index_three, d0, h_eigen_prop, h_d0_bound, h_embed_exists, -, h_sigma_on_closure⟩ := existence_special_eigenvector u0 hu0
    have morphism_evaluation_at_points := main_result_14 μ κ (1 / 4) _ 0 (by norm_num) (rank_bound_inequality_2 (chi_extended P i k (abc_analytic_foundation.e_anticommutation u0)))
    have hsub : good_set_def_mobius_transform_beta_bounds P i k C X ⊆ abc_analytic_foundation.R ∩ abc_analytic_foundation.e_anticommutation ⁻¹'
        {z | z ∈ ball (0 : ℂ) (root_element μ κ * (1 / 4)) ∧
          (fun q => ∑ j, (![-(chi_extended P i k (abc_analytic_foundation.e_anticommutation u0)), 1] : Fin 2 → ℂ) j *
            (![fun _ => (1 : ℂ), chi_extended P i k] : Fin 2 → ℂ → ℂ) j q) z = 0} := by
      intro u hu
      obtain ⟨b, d, moller_character_formula, h_diff_at_zero, hχ, h_j_bound_4, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := existence_special_eigenvector u hu
      refine ⟨hu.1, mem_ball_zero_iff.2 h_j_bound_4, ?_⟩
      show ∑ j, _ = 0
      rw [hsum, sub_eq_zero]
      have h_approx_bound_6 : |(b : ℝ) / d - index_three / d0| < 1 / X ^ 2 := by
        have h_sub_ne_zero : ((((b : ℝ) / d - index_three / d0 : ℝ)) : ℂ) =
            chi_extended P i k (abc_analytic_foundation.e_anticommutation u) - chi_extended P i k (abc_analytic_foundation.e_anticommutation u0) := by
          rw [hχ, h_embed_exists]; push_cast; ring
        have eval_sum_result : ‖chi_extended P i k (abc_analytic_foundation.e_anticommutation u) - chi_extended P i k (abc_analytic_foundation.e_anticommutation u0)‖ ≤
            ‖chi_extended P i k (abc_analytic_foundation.e_anticommutation u) - chi_extended P i k 0‖ + ‖chi_extended P i k (abc_analytic_foundation.e_anticommutation u0) - chi_extended P i k 0‖ := by
          have := norm_sub_le (chi_extended P i k (abc_analytic_foundation.e_anticommutation u) - chi_extended P i k 0)
            (chi_extended P i k (abc_analytic_foundation.e_anticommutation u0) - chi_extended P i k 0)
          rwa [sub_sub_sub_cancel_right] at this
        have hd_one_one : 1 / (2 * X ^ 2) + 1 / (2 * X ^ 2) = 1 / X ^ 2 := by
          field_simp; ring
        rw [← Real.norm_eq_abs, ← Complex.norm_real, h_sub_ne_zero]
        linarith
      have finrank_eq_3 := adjoin_eq_ratios b d index_three d0 moller_character_formula h_eigen_prop X h_diff_at_zero h_d0_bound h_approx_bound_6
      rw [hχ, h_embed_exists, finrank_eq_3]
    have h_range_encard : (good_set_def_mobius_transform_beta_bounds P i k C X).encard ≤ ((2 * μ : ℕ) : ℕ∞) := by
      refine (Set.encard_le_encard hsub).trans ((fiber_encard_bound _).trans ?_)
      push_cast
      gcongr
    refine ⟨Set.finite_of_encard_le_coe h_range_encard, ?_⟩
    have hnc : (good_set_def_mobius_transform_beta_bounds P i k C X).ncard ≤ 2 * μ := by
      rw [Set.ncard_def]
      exact ENat.toNat_le_of_le_natCast h_range_encard
    have : ((good_set_def_mobius_transform_beta_bounds P i k C X).ncard : ℝ) ≤ 2 * (μ : ℝ) := by exact_mod_cast hnc
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.1 kernel_nonzero, Set.ncard_empty]
    refine ⟨Set.finite_empty, ?_⟩
    push_cast
    linarith

end abc_analytic_foundation.H.mobius_transform_beta_bounds

namespace abc_analytic_foundation.H

theorem finite_counting_with_im_bound_monomial_span_quadratic_relation_2 : finite_counting_with_im_bound_monomial_span_quadratic_relation_3 := by
  intro n P S₀ i k hind hi hk hpos
  exact abc_analytic_foundation.H.mobius_transform_beta_bounds.exists_finite_bound P S₀ i k hind hi hk hpos

end abc_analytic_foundation.H
