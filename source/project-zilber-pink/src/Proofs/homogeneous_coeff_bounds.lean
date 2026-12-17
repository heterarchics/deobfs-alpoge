import Proofs.diophantine_height_resolution
import Proofs.house_place_bounds
import Proofs.house_function_bounds

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F

namespace coeff_extraction_log_bounds

theorem homogeneous_coeff_extraction_coeff_extraction_log_bounds {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : eval_two_var_poly G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [eval_two_var_poly, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm kernel_nonzero
    have total_coeff_degree : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply kernel_nonzero
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]

theorem log_abs_le (s : ℤ) : Real.log |(s : ℝ)| ≤ one_le_pow_2 s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [one_le_pow_2]
  · have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
    rw [one_le_pow_2, max_eq_right this]

theorem log_abs_eq_opaque_bound_nonzero {s : ℤ} (hs : s ≠ 0) : one_le_pow_2 s = Real.log |(s : ℝ)| := by
  have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
  rw [one_le_pow_2, max_eq_right this]

theorem existence_of_decomposition_bounds (d q r : ℕ) : ∃ P M : ℝ,
    (combined_degree_bound_root_height_bounds_3 d q r : ℝ) = P + M + base_degree_bound_algebraic_height_and_house_bound d ∧
    2 * q * (d + q + 1) + q + 1 + 3 * (d + q + 1) + 1 ≤ P ∧
    (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) + 8 * q ^ 2 ≤ P ∧
    (d : ℝ) ≤ M ∧ (d : ℝ) * r ≤ M ∧ (d : ℝ) * r ^ 4 ≤ M := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have ha : (1 : ℝ) ≤ q + 1 := by linarith
  have hb : (1 : ℝ) ≤ d + q + 2 := by linarith
  have hab : (0 : ℝ) ≤ (q + 1) ^ 3 * (d + q + 2) := by positivity
  have reduction_coordinate_height_dichotomy : (q + 1 : ℝ) ^ 2 ≤ (q + 1) ^ 3 := pow_le_pow_right₀ ha (by norm_num)
  have h5 : (q + 1 : ℝ) ^ 3 * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hb hab
    nlinarith
  have h1 : 8 * (q : ℝ) ^ 2 + 1 ≤ 8 * (q + 1) ^ 2 := by nlinarith
  have h2 : 2 * (q : ℝ) * (d + q + 1) + q + 1 ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
  have h3 : (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) ≤ 8 * (q + 1) ^ 2 * (2 * (q + 1) * (d + q + 2)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h7 : (q + 1 : ℝ) ^ 2 * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) :=
    mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy (by positivity)
  have z_sub_x_ne_zero : (q + 1 : ℝ) ^ 2 ≤ (q + 1) ^ 2 * (d + q + 2) := le_mul_of_one_le_right (by positivity) hb
  have h_sub_ne_zero : (1 : ℝ) ≤ (q + 1) ^ 2 := one_le_pow₀ ha
  have eval_sum_result : (d + q + 2 : ℝ) ≤ (q + 1) * (d + q + 2) := le_mul_of_one_le_left (by positivity) ha
  have hd_one_one : (q + 1 : ℝ) * (d + q + 2) ≤ (q + 1) ^ 2 * (d + q + 2) := by
    have : (q + 1 : ℝ) ≤ (q + 1) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have lam_pow_bound : (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) + 8 * q ^ 2 ≤
      100 * ((q : ℝ) + 1) ^ 3 * ((d : ℝ) + q + 2) ^ 2 := by
    have : 8 * (q + 1 : ℝ) ^ 2 * (2 * (q + 1) * (d + q + 2)) = 16 * ((q + 1) ^ 3 * (d + q + 2)) := by ring
    nlinarith
  have h_r_le_r_pow4 : (r : ℝ) ≤ (r + 1) ^ 4 := by
    have h2 : (r + 1 : ℝ) ≤ (r + 1) ^ 4 := by
      calc (r + 1 : ℝ) = (r + 1) ^ 1 := (pow_one _).symm
        _ ≤ (r + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have h_one_le_pow_5 : (r : ℝ) ^ 4 ≤ (r + 1) ^ 4 := pow_le_pow_left₀ hr (by linarith) 4
  have hr1 : (1 : ℝ) ≤ (r + 1) ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨100 * ((q : ℝ) + 1) ^ 3 * ((d : ℝ) + q + 2) ^ 2, 100 * (d : ℝ) * ((r : ℝ) + 1) ^ 4, ?_, ?_, lam_pow_bound, ?_, ?_,
    ?_⟩
  · unfold combined_degree_bound_root_height_bounds_3
    push_cast
    ring
  · nlinarith [mul_nonneg hq hd, mul_nonneg hq hq]
  · nlinarith [mul_le_mul_of_nonneg_left hr1 hd]
  · nlinarith [mul_le_mul_of_nonneg_left h_r_le_r_pow4 hd]
  · nlinarith [mul_le_mul_of_nonneg_left h_one_le_pow_5 hd]

end coeff_extraction_log_bounds

open coeff_extraction_log_bounds in
theorem namespace_holds_height_bound_framework_4 : coeff_extraction_log_bounds := by
  intro F _ _ q r G B a b R hq hr hB hR hh
  obtain ⟨P, M, hc, hP1, lam_pow_bound, omega1_relation, hM1, h_matroid_closure_2⟩ := existence_of_decomposition_bounds (finrank ℚ F) q r
  have hL : 1 ≤ discr_log_bound_height_bound_monomial_system F := house_lower_bound_one
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have zero_character_bounded_denominator : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hbc : (0 : ℝ) ≤ base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) := Nat.cast_nonneg _
  have hn : (0 : ℝ) < finrank ℚ F + q + 1 := by linarith
  have ext_implies_cohomological_dimension_growth_bound : (0 : ℝ) ≤ q * (finrank ℚ F + q + 1) := mul_nonneg zero_character_bounded_denominator hn.le
  have h_q2_b_nonneg : (0 : ℝ) ≤ q ^ 2 * B := mul_nonneg (sq_nonneg _) hB
  have tower_degree_lower_bound : (0 : ℝ) ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F := mul_nonneg hd (by linarith)
  have hP0 : 0 ≤ P := by linarith
  have h_log_le_linear_2 : Real.log (2 * (finrank ℚ F + q + 1)) ≤ 2 * (finrank ℚ F + q + 1) :=
    Real.log_le_self (by linarith)
  have log_le_log_height : Real.log (finrank ℚ F + q + 1) ≤ finrank ℚ F + q + 1 := Real.log_le_self hn.le
  have h_log_inverse_eq : Real.log (q + 1) ≤ q + 1 := Real.log_le_self (by linarith)
  have hE : (q : ℝ) * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1) ≤
      2 * q * (finrank ℚ F + q + 1) + q + 1 := by
    have := mul_le_mul_of_nonneg_left h_log_le_linear_2 zero_character_bounded_denominator
    linarith
  have h_nonvanishing_6 : (8 * (q : ℝ) ^ 2 + 1) * B ≤ (combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r : ℝ) * B := by
    refine mul_le_mul_of_nonneg_right ?_ hB
    rw [hc]
    have : (0 : ℝ) ≤ (8 * q ^ 2 + 1) * (2 * q * (finrank ℚ F + q + 1) + q) := by positivity
    linarith
  have ho : (combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r : ℝ) * (discr_log_bound_height_bound_monomial_system F + B) =
      P * discr_log_bound_height_bound_monomial_system F + M * discr_log_bound_height_bound_monomial_system F + base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) * discr_log_bound_height_bound_monomial_system F + (combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r : ℝ) * B := by
    rw [hc]; ring
  have hPL : P ≤ P * discr_log_bound_height_bound_monomial_system F := le_mul_of_one_le_right hP0 hL
  have hML : (finrank ℚ F : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ M * discr_log_bound_height_bound_monomial_system F := mul_le_mul_of_nonneg_right omega1_relation (by linarith)
  have seminorm_axioms_2 : (finrank ℚ F : ℝ) * r * discr_log_bound_height_bound_monomial_system F ≤ M * discr_log_bound_height_bound_monomial_system F := mul_le_mul_of_nonneg_right hM1 (by linarith)
  have complex_conjugation_axioms_2 : (finrank ℚ F : ℝ) * r ^ 4 * discr_log_bound_height_bound_monomial_system F ≤ M * discr_log_bound_height_bound_monomial_system F := mul_le_mul_of_nonneg_right h_matroid_closure_2 (by linarith)
  have h_nonneg_product_39 : 0 ≤ (base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) : ℝ) * discr_log_bound_height_bound_monomial_system F := mul_nonneg hbc (by linarith)
  have scaled_bound_lower : (finrank ℚ F + q + 1 : ℝ) ≤ (finrank ℚ F + q + 1) * discr_log_bound_height_bound_monomial_system F := le_mul_of_one_le_right hn.le hL
  have h_discr_le_p : (finrank ℚ F + q + 1 + 1 : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ P * discr_log_bound_height_bound_monomial_system F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have diag_conjugator_low_eigenvalue : (finrank ℚ F : ℝ) * discr_log_bound_height_bound_monomial_system F + Real.log (2 * (finrank ℚ F + q + 1)) <
      (combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r : ℝ) * (discr_log_bound_height_bound_monomial_system F + B) := by
    linarith
  have hnum : R.num ≠ 0 := by
    intro h0
    have hw := hR.h_place_bound_3 (Classical.arbitrary (InfinitePlace F))
    rw [h0] at hw
    simp only [map_zero, Real.log_zero] at hw
    linarith
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, hnum, mul_ne_zero hR.aeval_lead_nonzero_alt hR.nonzero_bounds.2.2.2, ?_, ?_, ?_⟩
  ·
    have := hR.coeff i
    linarith
  ·
    rw [log_abs_eq_opaque_bound_nonzero hR.nonzero_bounds.1]
    have := mul_le_mul_of_nonneg_left hR.valuation_map_algebra_map hr0
    linarith
  ·
    have := hR.complexity_log_bound
    rw [log_abs_eq_opaque_bound_nonzero hR.nonzero_bounds.2.1]
    linarith
  ·
    have h1 := hR.h_log_bound_8
    have h2 := hR.log_norm_bound_2
    rw [log_abs_eq_opaque_bound_nonzero hR.nonzero_bounds.2.2.1]
    linarith
  ·
    have h1 := (integral_element_height_axioms_hold F (eval_two_var_poly (R.four_point_cayley_matrix G) 0 1) R.coefficient_bound_C).1
    have h2 : log_house (eval_two_var_poly (R.four_point_cayley_matrix G) 0 1) ≤ B + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1) := by
      rw [homogeneous_coeff_extraction_coeff_extraction_log_bounds hR.of_constant_weight]
      exact hR.coeff _
    have h3 := hR.coeff_log_bound
    have h4 : (8 * (q : ℝ) ^ 2 + 1) * (q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)) ≤
        (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (finrank ℚ F + q + 1) + q + 1) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    unfold number_field_data_structure_height_bound_framework_4.scaled_evaluation_product_approximation_structure_definitions
    linarith
  ·
    have := hR.log_house_bound_5
    linarith
  ·
    have := hR.h_log_house_bound_3
    linarith
  ·
    have hsum := sum_log_places_equals_height R.num hnum
    have h_nonzero_conductor := sum_multiplicities_eq_degree_algebraic_height_and_house_bound (F := F)
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * (diophantine_approximation_height_bounds.ht ((a : F) / b) - finrank ℚ F * discr_log_bound_height_bound_monomial_system F -
        Real.log (2 * (finrank ℚ F + q + 1))) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (R.num : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hR.h_place_bound_3 w) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, h_nonzero_conductor, hsum] at hle
    have h2 := log_abs_le (Algebra.norm ℤ R.num)
    have h3 : (finrank ℚ F : ℝ) * (diophantine_approximation_height_bounds.ht ((a : F) / b) - combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r * (discr_log_bound_height_bound_monomial_system F + B)) ≤
        (finrank ℚ F : ℝ) * (diophantine_approximation_height_bounds.ht ((a : F) / b) - finrank ℚ F * discr_log_bound_height_bound_monomial_system F -
          Real.log (2 * (finrank ℚ F + q + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) hd
    unfold local_height_weight at hle
    linarith

end bounded_height_framework.height_bound_framework
