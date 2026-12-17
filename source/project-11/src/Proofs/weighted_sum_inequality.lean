import Proofs.scaling_factor_bounds
section

namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
theorem weighted_sum_inequality_polynomial_system_degree_bounds {N r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) {l s₃ log_cubed_bound : ℝ}
    (hl : 0 ≤ l) (hs : 0 ≤ s₃) (hlg : 0 ≤ log_cubed_bound) :
    l * (((∑ i, a i : ℕ) : ℝ) - 1) * log_cubed_bound - (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a i : ℕ) : ℝ) *
        log_cubed_bound) ≤
      max 0 (l * (((∑ i, scaled_component_height_and_lattice_definitions r a i : ℕ) : ℝ) - 1) - s₃) * (scaling_factor_height_and_lattice_definitions r a : ℝ) * log_cubed_bound := by
  obtain ⟨-, h_k_le_card, -, h_mul_le_mul_14⟩ := opaque_theorem N r a hr
  have finrank_pos_4 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have transition_matrix_existence : (0 : ℝ) ≤ scaling_factor_height_and_lattice_definitions r a := Nat.cast_nonneg _
  have hR : 0 ≤ max 0 (l * (((∑ i, scaled_component_height_and_lattice_definitions r a i : ℕ) : ℝ) - 1) - s₃) * (scaling_factor_height_and_lattice_definitions r a : ℝ) * log_cubed_bound :=
    mul_nonneg (mul_nonneg (le_max_left _ _) transition_matrix_existence) hlg
  rcases Nat.eq_zero_or_pos (∑ i, a i) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    have e0 : l * (0 - 1) * log_cubed_bound - (l * ((N : ℝ) + 1) / r + s₃) * (0 * log_cubed_bound) = -(l * log_cubed_bound) := by ring
    rw [e0]
    linarith [mul_nonneg hl hlg]
  · have h_scaling_le_sum : (scaling_factor_height_and_lattice_definitions r a : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast h_mul_le_mul_14 hpos
    set A : ℝ := ((∑ i, a i : ℕ) : ℝ)
    set E : ℝ := ((∑ i, scaled_component_height_and_lattice_definitions r a i : ℕ) : ℝ)
    set k : ℝ := (scaling_factor_height_and_lattice_definitions r a : ℝ)
    have h1 : (l * (E - 1) - s₃) * k * log_cubed_bound ≤ max 0 (l * (E - 1) - s₃) * k * log_cubed_bound :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) transition_matrix_existence) hlg
    have h2 : l * (A - 1 - ((N : ℝ) + 1) * A / r) * log_cubed_bound ≤ l * (k * (E - 1)) * log_cubed_bound :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_k_le_card hl) hlg
    have h3 : s₃ * k * log_cubed_bound ≤ s₃ * A * log_cubed_bound :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_scaling_le_sum hs) hlg
    have e1 : (l * (E - 1) - s₃) * k * log_cubed_bound = l * (k * (E - 1)) * log_cubed_bound - s₃ * k * log_cubed_bound := by ring
    have e2 : l * (A - 1) * log_cubed_bound - (l * ((N : ℝ) + 1) / r + s₃) * (A * log_cubed_bound) =
        l * (A - 1 - ((N : ℝ) + 1) * A / r) * log_cubed_bound - s₃ * A * log_cubed_bound := by ring
    rw [e2]
    linarith

theorem weighted_sum_inequality_instance : weighted_sum_inequality_height_and_lattice_definitions := by
  intro N d r l s₃ Δ J ι _ a log_cubed_bound hr hl hs hΔ left_kernel_of_one_minus_eps hlg h_delta_bound_7 hS
  have finrank_pos_4 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hc : 0 ≤ l * ((N : ℝ) + 1) / r + s₃ := by positivity
  have hsum := Finset.sum_le_sum fun P (_ : P ∈ Finset.univ) =>
    weighted_sum_inequality_polynomial_system_degree_bounds hr (a P) hl hs (hlg P)
  have e : ∑ P, (l * (((∑ i, a P i : ℕ) : ℝ) - 1) * log_cubed_bound P -
        (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a P i : ℕ) : ℝ) * log_cubed_bound P)) =
      l * ∑ P, (((∑ i, a P i : ℕ) : ℝ) - 1) * log_cubed_bound P -
        (l * ((N : ℝ) + 1) / r + s₃) * ∑ P, ((∑ i, a P i : ℕ) : ℝ) * log_cubed_bound P := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun P _ => by ring
  rw [e] at hsum
  have imag_lower_bound := mul_le_mul_of_nonneg_left hS hc
  have v_le_bound_expr : ((N : ℝ) + 1) * (6 * N) / r ≤ Δ / 4 := by
    rw [div_le_iff₀ finrank_pos_4]
    nlinarith
  have ldj_nonneg : 0 ≤ l * d * J := by positivity
  have h4 : ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) ≤ Δ / 4 * (l * d * J) :=
    mul_le_mul_of_nonneg_right v_le_bound_expr ldj_nonneg
  have eval_rename_sum_inr_eq_aeval_map : (l * ((N : ℝ) + 1) / r + s₃) * (6 * (d : ℝ) * N * J) =
      ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) + 6 * (d : ℝ) * N * s₃ * J := by ring
  have bounded_rational_projection_from_linear_map : Δ / 4 * (l * d * J) = l * d * Δ * J / 4 := by ring
  linarith

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
