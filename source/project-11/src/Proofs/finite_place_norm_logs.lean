import Proofs.strengthened_approximation

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

theorem abs_norm_of_finite_place_nonzero (v : FinitePlace F) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := by
  exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot

theorem log_product_of_norms_finite_places (T : Finset (FinitePlace F)) :
    Real.log (product_abs_norms_finite_places T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
  unfold product_abs_norms_finite_places
  exact Real.log_prod fun v _ => abs_norm_of_finite_place_nonzero v

theorem log_product_norms_nonneg (T : Finset (FinitePlace F)) : 0 ≤ Real.log (product_abs_norms_finite_places T) := by
  rw [log_product_of_norms_finite_places]
  exact Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _

theorem weighted_log_sum_bound_finite_places {N : ℕ} (T : Finset (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) :
    ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) -
        Real.log (product_abs_norms_finite_places T) ≤ finite_place_log_sum_minus_one T a := by
  rw [log_product_of_norms_finite_places, ← Finset.sum_sub_distrib]
  unfold finite_place_log_sum_minus_one
  refine Finset.sum_le_sum fun v _ => ?_
  have hl := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
  have hs : (∑ i, (a v i : ℝ)) ≤ (((∑ i, a v i) - 1 : ℕ) : ℝ) + 1 := by
    have h : ∑ i, a v i ≤ (∑ i, a v i) - 1 + 1 := by omega
    exact_mod_cast h
  rw [← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right hs hl
  linarith

theorem base_implies_transformed_property : base_implies_transformed := by
  intro good_element_condition_valuation_integrality_spectral_2 one_le_h N q d t u hN F _ _ hd B hB T h_infinite_place main_upper_bound_expression y hy c a J hc hw boolean_component_weight hvol left_kernel_of_one_minus_eps ξ hξ h_weight_bound_5
  simp only [adjusted_parameter_sum, doubled_bound_function] at left_kernel_of_one_minus_eps
  push_cast at left_kernel_of_one_minus_eps
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have hT := log_product_norms_nonneg T
  have hB1 : 0 ≤ Real.log (max_house_of_matrix_entries B) := Real.log_nonneg (le_max_left _ _)
  have h_nonneg_3 : 0 ≤ conductor_discriminant_bound_height_and_lattice_definitions T B := by unfold conductor_discriminant_bound_height_and_lattice_definitions; linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : discriminant_log_bound_height_and_lattice_definitions_3 B ≤ conductor_discriminant_bound_height_and_lattice_definitions T B := by unfold discriminant_log_bound_height_and_lattice_definitions_3 conductor_discriminant_bound_height_and_lattice_definitions; linarith
  have height_product_bound : Real.log (product_abs_norms_finite_places T) ≤ conductor_discriminant_bound_height_and_lattice_definitions T B := by unfold conductor_discriminant_bound_height_and_lattice_definitions; linarith
  have moller_column_decomposition : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) ≤ (good_element_condition_valuation_integrality_spectral_2 N q d (2 * t + 1) u : ℝ) := Nat.cast_nonneg _
  have hk : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h1 := mul_nonneg hA h_nonneg_3
  have h2 := mul_le_mul_of_nonneg_left height_product_bound (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
  have h3 := mul_le_mul_of_nonneg_left height_bound_with_discriminant_height_and_lattice_definitions hA
  have h5 := mul_le_mul_of_nonneg_left height_product_bound (Nat.cast_nonneg (α := ℝ) (eight_N_f_t_plus_one N q (2 * t + 1)))
  have reduction_coordinate_height_dichotomy := mul_nonneg (Nat.cast_nonneg (α := ℝ) (eight_N_f_t_plus_one N q (2 * t + 1))) h_nonneg_3
  have h4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1)) h_nonneg_3
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have nonneg_product : J ≤ (d : ℝ) * J := le_mul_of_one_le_left j_squared_eq_neg_one moller_column_decomposition
  have iterated_tower_bounds_2 : Real.log (product_abs_norms_finite_places T) ≤ (d : ℝ) * J / (2 * ((t : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine one_le_h N q d (2 * t + 1) u hN F hd B hB T h_infinite_place main_upper_bound_expression y hy c a J hc hw boolean_component_weight ?_ (by linarith)
      (by linarith) ξ hξ h_weight_bound_5
  · have hden : ((2 * t + 1 : ℕ) : ℝ) + 1 = 2 * ((t : ℝ) + 1) := by push_cast; ring
    rw [hden]
    have hX : (d : ℝ) * J / ((t : ℝ) + 1) = 2 * ((d : ℝ) * J / (2 * ((t : ℝ) + 1))) := by
      rw [show (2 : ℝ) * ((t : ℝ) + 1) = ((t : ℝ) + 1) * 2 by ring, ← div_div]
      ring
    rw [hX] at hvol
    have hex := weighted_log_sum_bound_finite_places T a
    linarith

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
