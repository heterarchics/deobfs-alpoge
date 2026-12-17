import Proofs.dixon_abc_height_bounds

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.composite_algebraic_properties_structure

open NumberField Height Module Polynomial
open adelic_structure
open bounded_height_framework.height_bound_conjectures_2.adelic_structure

namespace dixon_bound_x_minus_y

theorem bound_x_minus_y {x y S B₀ c e μ t : ℝ} (ht : 0 < t) (height_eq_one_when_in_ring : t ≤ 1) (hc : c = 1 - t)
    (he : e = μ * t / 4) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hy : 0 ≤ y) (hS : 0 ≤ S)
    (hx : x ≤ (1 + e) * (S + y) + B₀) (hyx : y ≤ c * x) :
    x - y ≤ (1 + 7 * μ / 12) * S + 2 * |B₀| := by
  have hc0 : 0 ≤ c := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hB : B₀ ≤ |B₀| := le_abs_self B₀
  have hB0 : 0 ≤ |B₀| := abs_nonneg B₀
  have h1 : c * x ≤ c * ((1 + e) * (S + y) + B₀) := mul_le_mul_of_nonneg_left hx hc0
  have h2 : c * (1 + e) ≤ 1 - 3 * t / 4 := by
    rw [hc, he]; nlinarith [mul_pos hμ0 ht, mul_nonneg (mul_nonneg hμ0.le ht.le) ht.le]
  have h3 : c * B₀ ≤ |B₀| := by
    calc c * B₀ ≤ c * |B₀| := mul_le_mul_of_nonneg_left hB hc0
      _ ≤ 1 * |B₀| := mul_le_mul_of_nonneg_right hc1 hB0
      _ = |B₀| := one_mul _
  have h_im_bound : 0 ≤ S + y := by linarith
  have h4 : c * (1 + e) * (S + y) ≤ (1 - 3 * t / 4) * (S + y) :=
    mul_le_mul_of_nonneg_right h2 h_im_bound
  have h5 : y ≤ (1 - 3 * t / 4) * (S + y) + |B₀| := by nlinarith
  have reduction_coordinate_height_dichotomy : 3 * t / 4 * y ≤ S + |B₀| := by nlinarith [mul_nonneg ht.le hS]
  have h7 : e * y ≤ μ / 3 * (S + |B₀|) := by
    have : e * y = μ / 3 * (3 * t / 4 * y) := by rw [he]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy (by linarith)
  have z_sub_x_ne_zero : e ≤ μ / 4 := by rw [he]; nlinarith
  have h_sub_ne_zero : e * S ≤ μ / 4 * S := mul_le_mul_of_nonneg_right z_sub_x_ne_zero hS
  have eval_sum_result_2 : μ / 3 * |B₀| ≤ |B₀| := by nlinarith
  nlinarith

end dixon_bound_x_minus_y

theorem dixon_bound_x_minus_y : dixon_conclusion := by
  intro h_intro_98 hCB orbit_separation hDiv d m r h_half_dim hdm ε hε
  have h_poly_expr : 3 ≤ d := by
    by_contra h
    have h' : d - 2 = 0 := by omega
    rw [h'] at hdm
    simp at hdm
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hdm
    · exact h
  have modular_difference_expression_derivative : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast h_poly_expr
    linarith
  have h_abs_m_eq : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : (d : ℝ) < m * ((d : ℝ) - 2) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hdm
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d)] at h
    simpa using h
  set c : ℝ := (d : ℝ) / (m * ((d : ℝ) - 2)) with h_c_def
  have hc1 : c < 1 := by rw [h_c_def, div_lt_one (by positivity)]; exact hlt
  have hc0 : 0 ≤ c := by positivity
  set t : ℝ := 1 - c with h_t_def_2
  have ht : 0 < t := by linarith
  have height_eq_one_when_in_ring : t ≤ 1 := by linarith
  set μ : ℝ := min ε 1 with mu_def
  have hμ0 : 0 < μ := lt_min hε one_pos
  have hμ1 : μ ≤ 1 := min_le_right _ _
  have mu_le_eps : μ ≤ ε := min_le_left _ _
  set e : ℝ := μ * t / 4 with e_def
  have he : 0 < e := by positivity
  obtain ⟨B₀, hB₀⟩ := hDiv d r e he
  refine ⟨2 * |B₀|, ?_⟩
  intro F E _ _ _ _ _ hr f α hinj is_unit_preserved_under_ring_map
  have hD := hB₀ F E hr f α hinj is_unit_preserved_under_ring_map
  have hL := orbit_separation F E d m f α h_poly_expr h_half_dim hinj is_unit_preserved_under_ring_map
  obtain ⟨hiso, -, hk⟩ := hCB E d α h_poly_expr hinj
  have transition_matrix_existence : 0 ≤ local_contribution α := finsum_nonneg fun w => Real.log_nonneg (hiso w)
  have hQ := (h_intro_98.1 F {w | ¬good_reduction_condition_height_bound_conjectures_3 m f w} {w | ¬good_reduction_condition_height_bound_conjectures_3 m f w}).1
  have h_extra_83 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hB0 : 0 ≤ |B₀| := abs_nonneg B₀
  rcases (Nat.cast_nonneg (finrank F E) : (0 : ℝ) ≤ _).eq_or_lt with hn | hn
  · rw [← hn, div_zero]
    have : 0 ≤ (1 + ε) *
        (sum_log_abs_norm_places {w | ¬good_reduction_condition_height_bound_conjectures_3 m f w} + Real.log |(NumberField.discr F : ℝ)|) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · set n : ℝ := (finrank F E : ℝ) with n_def
    set S : ℝ := sum_log_abs_norm_places {w | ¬good_reduction_condition_height_bound_conjectures_3 m f w} + Real.log |(NumberField.discr F : ℝ)|
      with h_s_def_2
    have hS : 0 ≤ S := by linarith
    have hy : 0 ≤ local_contribution α / m / n := by positivity
    have hx : pairwise_difference_log_height α / n ≤ (1 + e) * (S + local_contribution α / m / n) + B₀ := by
      have : sum_log_abs_norm_places {w | ¬valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} + Real.log |(NumberField.discr F : ℝ)| ≤
          S + local_contribution α / m / n := by rw [h_s_def_2]; linarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 + e)
      linarith
    have hyx : local_contribution α / m / n ≤ c * (pairwise_difference_log_height α / n) := by
      have h1 : local_contribution α ≤ d * pairwise_difference_log_height α / ((d : ℝ) - 2) := by
        rw [le_div_iff₀ modular_difference_expression_derivative]; linarith
      have h2 : local_contribution α / m / n ≤ d * pairwise_difference_log_height α / ((d : ℝ) - 2) / m / n :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 h_abs_m_eq.le) hn.le
      calc local_contribution α / m / n ≤ d * pairwise_difference_log_height α / ((d : ℝ) - 2) / m / n := h2
        _ = c * (pairwise_difference_log_height α / n) := by
          rw [h_c_def]; field_simp
    have key := dixon_bound_x_minus_y.bound_x_minus_y ht height_eq_one_when_in_ring (by rw [h_t_def_2]; ring) e_def hμ0 hμ1 hy hS
      hx hyx
    have hfin : (1 + 7 * μ / 12) * S ≤ (1 + ε) * S :=
      mul_le_mul_of_nonneg_right (by linarith) hS
    rw [sub_div]
    linarith

end bounded_height_framework.height_bound_conjectures_2.composite_algebraic_properties_structure
