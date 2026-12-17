import Proofs.diophantine_height_resolution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F

namespace lattice_count_bound

theorem discriminant_log_bound_at_least_one_height_bound_monomial_system (F : Type) [Field F] [NumberField F] : 1 ≤ discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h
  unfold discr_log_bound_height_bound_monomial_system
  linarith

theorem lattice_count_polynomial_lower_bound (d q r : ℕ) (hd : 1 ≤ d) :
    3 * q * (d + q + 1) + 3 * q + r * d + 1 ≤ combined_degree_bound_root_height_bounds_3 d q r := by
  have h1 : 3 * q * (d + q + 1) + 3 * q + 1 ≤ 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have hq : q + 1 ≤ (q + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hn : d + q + 2 ≤ (d + q + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
    have : (q + 1) * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := Nat.mul_le_mul hq hn
    nlinarith
  have h2 : r * d ≤ 100 * d * (r + 1) ^ 4 := by
    have : r ≤ (r + 1) ^ 4 := le_trans (Nat.le_succ r) (Nat.le_self_pow (by norm_num) _)
    nlinarith
  unfold combined_degree_bound_root_height_bounds_3
  omega

theorem lattice_count_log_bound (d q r : ℕ) (hd : 1 ≤ d) (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) :
    B + q * Real.log (2 * (d + q + 1)) + 2 * Real.log (q + 1) + q * (L + Real.log (d + q + 1)) + r * d * L ≤
      combined_degree_bound_root_height_bounds_3 d q r * (L + B) := by
  have hn : (0 : ℝ) < d + q + 1 := by positivity
  have l1 : Real.log (2 * (d + q + 1)) ≤ 2 * (d + q + 1) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (d + q + 1)); linarith
  have q_times_H1_times_exp_le_H1_pi : Real.log (d + q + 1) ≤ d + q + 1 := by
    have := Real.log_le_sub_one_of_pos hn; linarith
  have H1_pi_plus_terms_le_exp_T : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < q + 1); linarith
  have hN : ((3 * q * (d + q + 1) + 3 * q + r * d + 1 : ℕ) : ℝ) ≤ combined_degree_bound_root_height_bounds_3 d q r := by
    exact_mod_cast lattice_count_polynomial_lower_bound d q r hd
  push_cast at hN
  have hq : (0 : ℝ) ≤ q := by positivity
  have hr : (0 : ℝ) ≤ r := by positivity
  have iterated_deriv_eq : (0 : ℝ) ≤ d := by positivity
  have e1 : q * Real.log (2 * (d + q + 1)) ≤ q * (2 * (d + q + 1)) := mul_le_mul_of_nonneg_left l1 hq
  have e2 : q * Real.log (d + q + 1) ≤ q * (d + q + 1) := mul_le_mul_of_nonneg_left q_times_H1_times_exp_le_H1_pi hq
  have eval_rename_sum_inr_eq_aeval_map : (3 * q * (d + q + 1) + 3 * q : ℝ) ≤ (3 * q * (d + q + 1) + 3 * q) * L := by
    have : (0 : ℝ) ≤ 3 * q * (d + q + 1) + 3 * q := by positivity
    nlinarith
  have hP : (0 : ℝ) ≤ 3 * q * (d + q + 1) + 3 * q + r * d := by positivity
  have bounded_rational_projection_from_linear_map : (1 : ℝ) * B ≤ combined_degree_bound_root_height_bounds_3 d q r * B := by
    apply mul_le_mul_of_nonneg_right _ hB; linarith
  have bounded_height_and_index_main_implication : (3 * q * (d + q + 1) + 3 * q + r * d : ℝ) * L ≤ combined_degree_bound_root_height_bounds_3 d q r * L := by
    apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
  nlinarith

end lattice_count_bound

open lattice_count_bound in
theorem main_hypotheses_bundle_four_established : lattice_count_bound := by
  intro h_intro_hypothesis h_height_axiom F _ _ q r G B a b R hq hr hB hR _
  have moller_column_decomposition : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast moller_column_decomposition
  have hL := discriminant_log_bound_at_least_one_height_bound_monomial_system F
  have hy := hR.nonzero_iff_nonvanishing
  obtain ⟨valuation_bound_submodule_2, h_factorial_bound_2⟩ := (h_height_axiom F (R.gen_element_of_index_schanuel_main_existence G) 0).2.2.2.2.2.1 hy
  have h_log_two_nonneg : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have h_log_inverse_eq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have log_le_log_height : 0 ≤ Real.log ((finrank ℚ F : ℝ) + q + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have hB' : 0 ≤ B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + Real.log (q + 1) := by positivity
  have complex_sign_to_zmod2 := h_intro_hypothesis F q (R.submodule_x G) _ R.num R.den hR.double_variable_polynomial_map hB' hR.coeff
  have hmax : max (log_house R.num) (log_house R.den) ≤
      diophantine_approximation_height_bounds.ht ((a : F) / b) + discr_log_bound_height_bound_monomial_system F + Real.log ((finrank ℚ F : ℝ) + q + 1) :=
    max_le hR.log_house_bound_10 (by linarith [hR.h_log_house_bound_8])
  have h_eq_q : (0 : ℝ) ≤ q := by positivity
  have filter_le_atTop_delta_kernel_encoding : log_house (R.gen_element_of_index_schanuel_main_existence G) ≤ q * diophantine_approximation_height_bounds.ht ((a : F) / b) +
      (B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + 2 * Real.log (q + 1) +
        q * (discr_log_bound_height_bound_monomial_system F + Real.log ((finrank ℚ F : ℝ) + q + 1))) := by
    have := mul_le_mul_of_nonneg_left hmax h_eq_q
    have boolean_component_weight : log_house (R.gen_element_of_index_schanuel_main_existence G) ≤ _ := complex_sign_to_zmod2
    nlinarith
  have h_sum_bound_3 := lattice_count_log_bound (finrank ℚ F) q r moller_column_decomposition (discr_log_bound_height_bound_monomial_system F) B hL hB
  have hA : place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / finrank ℚ F ≤ log_house (R.gen_element_of_index_schanuel_main_existence G) := by
    rw [div_le_iff₀ hd]; linarith
  have finrank_pos_5 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have scaled_discr_bound_2 : (r : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ r * finrank ℚ F * discr_log_bound_height_bound_monomial_system F := by
    have : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast moller_column_decomposition
    have : (0 : ℝ) ≤ r * discr_log_bound_height_bound_monomial_system F := by positivity
    nlinarith
  have hpos : 0 ≤ B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + 2 * Real.log (q + 1) +
      q * (discr_log_bound_height_bound_monomial_system F + Real.log ((finrank ℚ F : ℝ) + q + 1)) := by
    have : 0 ≤ discr_log_bound_height_bound_monomial_system F := by linarith
    positivity
  have h_discr_log_nonneg : (0 : ℝ) ≤ r * finrank ℚ F * discr_log_bound_height_bound_monomial_system F := by
    have : 0 ≤ discr_log_bound_height_bound_monomial_system F := by linarith
    positivity
  refine ⟨div_nonneg valuation_bound_submodule_2 hd.le, by linarith, ?_, ?_⟩
  · calc log_house R.beta
        ≤ (log_house (R.gen_element_of_index_schanuel_main_existence G) - place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / finrank ℚ F) / r + finrank ℚ F * discr_log_bound_height_bound_monomial_system F := hR.log_house_bound_18
      _ = (log_house (R.gen_element_of_index_schanuel_main_existence G) - place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / finrank ℚ F + r * (finrank ℚ F * discr_log_bound_height_bound_monomial_system F)) / r := by
        rw [add_div _ (r * _ : ℝ), mul_div_cancel_left₀ _ finrank_pos_5.ne']
      _ ≤ _ := (div_le_div_iff_of_pos_right finrank_pos_5).mpr (by linarith)
  · linarith [hR.h_log_house_bound_6]

end bounded_height_framework.height_bound_framework
