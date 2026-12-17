import Proofs.height_lattice_inequality
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField

theorem of_conditions_polynomial_system_degree_bounds {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ} (hS : uniform_height_bound_height_and_lattice_definitions_2 A)
    (hP : main_inequality_property_height_and_lattice_definitions C) (h_degree_le_n : nonneg_normalized_place_sum_bound) (hNe : nonvanishing_rows_property) (h_log_norm_identity : some_nonnegativity_property) :
    uniform_dual_height_bound (combined_bound_height_and_lattice_definitions A C) := by
  intro n q d t hn K _ _ hd L hgen x hx h_j_bound_2 h_det_norm_lower_bound
  obtain ⟨l_pos, hD0, _, hLr⟩ := h_log_norm_identity K n q L ∅
  have h_height_le : 1 ≤ height_bound_with_discriminant_height_and_lattice_definitions L := by simp only [height_bound_with_discriminant_height_and_lattice_definitions]; linarith
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have valuation_compat_2 : (0 : ℝ) ≤ C n q := Nat.cast_nonneg _
  have intertwining_structured_decomposition_partition_2 : ((2 * (t + 1) * C n q + 1 : ℕ) : ℝ) ≤ combined_bound_height_and_lattice_definitions A C n q d t := by
    exact_mod_cast le_max_right _ _
  have haS : ((A n q d (2 * t + 1) : ℕ) : ℝ) ≤ combined_bound_height_and_lattice_definitions A C n q d t := by
      exact_mod_cast le_max_left _ _
  push_cast at intertwining_structured_decomposition_partition_2
  have imaginary_part_inequality : (1 : ℝ) ≤ combined_bound_height_and_lattice_definitions A C n q d t := by nlinarith
  have hpos : 0 ≤ (combined_bound_height_and_lattice_definitions A C n q d t : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions L := by positivity
  have hx0 : 0 ≤ degree_weight_finsupp x := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have pred_trace := h_degree_le_n K n q L x
  by_cases hq : q ≤ n
  · have ext_implies_cohomological_dimension_growth_bound : (q : ℝ) ≤ n := by exact_mod_cast hq
    have : ((q : ℝ) - n - 1 / ((t     : ℝ) + 1)) * degree_weight_finsupp x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg  (by linarith) hx0
    linarith
  push_neg at hq
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have h_analytic_on_ball : sup_height_over_rows L ≤ (combined_bound_height_and_lattice_definitions A C n q d t : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions L := by
    have : sup_height_over_rows L ≤ height_bound_with_discriminant_height_and_lattice_definitions L := by simp only [height_bound_with_discriminant_height_and_lattice_definitions]; linarith
    nlinarith
  have l_x_prime_eq : ∀ j, L j ⬝ᵥ x ≠ 0 := fun j =>
    h_j_bound_2 (L j) (hNe K n q L hn1 hq.le hgen j) ((hLr j).trans h_analytic_on_ball)
  obtain ⟨T, h_infinite_place, main_upper_bound_expression, hfr, hineq⟩ := hP K n q L hn1 hq hgen x hx l_x_prime_eq
  have h_remaining_2 : (A n q d (2 * t + 1) : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions L ≤ (combined_bound_height_and_lattice_definitions A C n q d t : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions L :=
    mul_le_mul_of_nonneg_right haS (by linarith)
  have h_smooth_frac : ∀ y : Fin n → K, y ≠ 0 → degree_weight_finsupp y ≤ (A n q d (2 * t + 1) : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions L → y ⬝ᵥ x ≠ 0 :=
    fun y hy h => h_j_bound_2 y hy (h.trans h_remaining_2)
  have h_cell_property : (A n q d (2 * t + 1) : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions L < degree_weight_finsupp x := lt_of_le_of_lt h_remaining_2 h_det_norm_lower_bound
  have key := hS n q d (2 * t + 1) hn K hd L x hx h_smooth_frac h_cell_property T h_infinite_place main_upper_bound_expression hfr
  have hcast : (((2 * t + 1 : ℕ) : ℝ) + 1) = 2 * ((t : ℝ) + 1) := by push_cast; ring
  rw [hcast] at key
  have h_module_ext : (C n q : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions L * (2 * ((t : ℝ) + 1)) ≤ degree_weight_finsupp x := by
    have : (2 * ((t : ℝ) + 1) * C n q + 1) * height_bound_with_discriminant_height_and_lattice_definitions L ≤ (combined_bound_height_and_lattice_definitions A C n q d t : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions L :=
      mul_le_mul_of_nonneg_right intertwining_structured_decomposition_partition_2 (by linarith)
    nlinarith
  have h_height_bound_11 : (C n q : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions L ≤ (1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1))) * degree_weight_finsupp x := by
    have hdiff : 1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1)) = 1 / (2 * ((t : ℝ) + 1)) := by
      field_simp; ring
    rw [hdiff, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact h_module_ext
  nlinarith

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
