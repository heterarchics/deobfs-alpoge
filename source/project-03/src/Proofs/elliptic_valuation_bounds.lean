module
public import Proofs.elliptic_integral_points

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.Integral
open NumberField Height Module Polynomial bounded_height_framework.V diophantine_approximation_height_bounds valuation_height_bounds_3.heights_valuations_kahler

theorem valuation_bounds_on_elliptic_points_result : valuation_bounds_on_elliptic_points := by
  intro F _ _ w a b x y hE hx hy hd
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hD : (3 * x ^ 2 + a) / 2 ≠ 0 := div_ne_zero hd h2
  have subadditive : ∀ u v : F, w (u - v) ≤ w u + w v := fun u v => by
    simpa [sub_eq_add_neg] using w.add_le u (-v)
  refine ⟨fun μ hA hB hC => ?_, fun hna reduction_coordinate_height_dichotomy ha hb hx1 hΔ => ?_⟩
  · have hμ : 0 ≤ μ := (w.nonneg _).trans hA
    have e1 : 3 * x = (3 * x ^ 2 + a) / 2 / y * (3 * x * y / ((3 * x ^ 2 + a) / 2)) := by
      field_simp
    have e2 : 3 * y = 3 * x * (y / x) := by field_simp
    have eval_rename_sum_inr_eq_aeval_map : 3 * a = 2 * (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y)) - (3 * x) ^ 2 := by
      field_simp
      ring
    have bounded_rational_projection_from_linear_map : 27 * b = 3 * (3 * y) ^ 2 - (3 * x) ^ 3 - 3 * (3 * a) * (3 * x) := by
      linear_combination -27 * hE
    have period_matrix_col0 : w (3 * x) ≤ μ ^ 2 := by
      rw [e1, map_mul, show μ ^ 2 = μ * μ by ring]
      exact mul_le_mul hB hC (w.nonneg _) hμ
    have weight_value_nonzero_at : w (3 * y) ≤ μ ^ 3 := by
      rw [e2, map_mul, show μ ^ 3 = μ ^ 2 * μ by ring]
      exact mul_le_mul period_matrix_col0 hA (w.nonneg _) (by positivity)
    have product_over_complement_vars : w (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y)) ≤ μ ^ 4 := by
      rw [map_mul, map_mul, show μ ^ 4 = μ ^ 2 * μ * μ by ring]
      exact mul_le_mul (mul_le_mul period_matrix_col0 hA (w.nonneg _) (by positivity)) hB (w.nonneg _) (by positivity)
    have sq_bound_mu_pow4 : w ((3 * x) ^ 2) ≤ μ ^ 4 := by
      rw [map_pow, show μ ^ 4 = (μ ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) period_matrix_col0 2
    have cubic_power_bound : w ((3 * x) ^ 3) ≤ μ ^ 6 := by
      rw [map_pow, show μ ^ 6 = (μ ^ 2) ^ 3 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) period_matrix_col0 3
    have h_w_bound : w ((3 * y) ^ 2) ≤ μ ^ 6 := by
      rw [map_pow, show μ ^ 6 = (μ ^ 3) ^ 2 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) weight_value_nonzero_at 2
    have w_two_le_two : w (2 : F) ≤ 2 := by
      have := w.add_le (1 : F) 1
      rw [one_add_one_eq_two, map_one] at this
      linarith
    have h_w_bound_5 : w (3 : F) ≤ 3 := by
      have := w.add_le (2 : F) 1
      rw [show (2 : F) + 1 = 3 by norm_num, map_one] at this
      linarith
    have q_coeff_base : w (3 * a) ≤ 3 * μ ^ 4 := by
      rw [eval_rename_sum_inr_eq_aeval_map]
      refine (subadditive _ _).trans ?_
      rw [map_mul]
      nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
    have mu_pow_nonneg : 0 ≤ μ ^ 4 := by positivity
    have d_pow_ineq : 0 ≤ μ ^ 2 := by positivity
    refine ⟨⟨by push_cast; linarith, fun _ => period_matrix_col0⟩, ⟨by push_cast; exact q_coeff_base, fun hna => ?_⟩, ⟨?_, fun hna => ?_⟩⟩
    · have between_points_inequality : w (2 : F) ≤ 1 := by
        exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 2)
      rw [eval_rename_sum_inr_eq_aeval_map, sub_eq_add_neg]
      refine (hna _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
      · rwa [map_neg_eq_map]
    · have bound_on_bind_one_pow_lie_lattice_entry_bounds : w (3 * (3 * a) * (3 * x)) ≤ 3 * (3 * μ ^ 4) * μ ^ 2 := by
        rw [map_mul, map_mul]
        exact mul_le_mul (mul_le_mul h_w_bound_5 q_coeff_base (w.nonneg _) (by norm_num)) period_matrix_col0 (w.nonneg _) (by positivity)
      have t1 : w (3 * (3 * y) ^ 2) ≤ 3 * μ ^ 6 := by
        rw [map_mul]
        exact mul_le_mul h_w_bound_5 h_w_bound (w.nonneg _) (by norm_num)
      rw [bounded_rational_projection_from_linear_map]
      push_cast
      have s1 := subadditive (3 * (3 * y) ^ 2 - (3 * x) ^ 3) (3 * (3 * a) * (3 * x))
      have s2 := subadditive (3 * (3 * y) ^ 2) ((3 * x) ^ 3)
      linarith
    · have weight_vector_root_height_bounds_3_3 : w (3 : F) ≤ 1 := by
        exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 3)
      have h_w_triple_a : w (3 * a) ≤ μ ^ 4 := by
        rw [eval_rename_sum_inr_eq_aeval_map, sub_eq_add_neg]
        have between_points_inequality : w (2 : F) ≤ 1 := by
          exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 2)
        refine (hna _ _).trans (max_le ?_ ?_)
        · rw [map_mul]
          nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
        · rwa [map_neg_eq_map]
      have hneg : ∀ u v : F, w (u - v) ≤ max (w u) (w v) := fun u v => by
        rw [sub_eq_add_neg, ← map_neg_eq_map w v]
        exact hna _ _
      rw [bounded_rational_projection_from_linear_map]
      refine (hneg _ _).trans (max_le ((hneg _ _).trans (max_le ?_ cubic_power_bound)) ?_)
      · rw [map_mul]
        nlinarith [w.nonneg (3 : F), w.nonneg ((3 * y) ^ 2)]
      · rw [map_mul, map_mul, show μ ^ 6 = μ ^ 4 * μ ^ 2 by ring]
        rw [mul_assoc]
        exact (mul_le_of_le_one_left (mul_nonneg (w.nonneg _) (w.nonneg _)) weight_vector_root_height_bounds_3_3).trans
          (mul_le_mul h_w_triple_a period_matrix_col0 (w.nonneg _) (by positivity))
  · have hn : ∀ n : ℕ, w (n : F) ≤ 1 := fun n => hna.apply_natCast_le_one (by simp) (by simp)
    have bound_add_diophantine_approximation_bounds_7 : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u + v) ≤ 1 := fun u v hu boolean_component_weight =>
      (hna u v).trans (max_le hu boolean_component_weight)
    have hsub : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u - v) ≤ 1 := fun u v hu boolean_component_weight => by
      rw [sub_eq_add_neg]
      exact bound_add_diophantine_approximation_bounds_7 _ _ hu (by rwa [map_neg_eq_map])
    have hmul : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u * v) ≤ 1 := fun u v hu boolean_component_weight => by
      rw [map_mul]
      exact (mul_le_of_le_one_left (w.nonneg _) hu).trans boolean_component_weight
    have house_pow_le_pow_house : ∀ (u : F) (k : ℕ), w u ≤ 1 → w (u ^ k) ≤ 1 := fun u k hu => by
      rw [map_pow]
      exact pow_le_one₀ (w.nonneg _) hu
    have degree_triple : w (3 : F) ≤ 1 := by exact_mod_cast hn 3
    have square_cubic_bound : w (4 : F) ≤ 1 := by exact_mod_cast hn 4
    have product_bound_cubic_analytic_iteration_bounds : w (6 : F) ≤ 1 := by exact_mod_cast hn 6
    have product_bound_cubic : w (9 : F) ≤ 1 := by exact_mod_cast hn 9
    have h_w_bound_3 : w (18 : F) ≤ 1 := by exact_mod_cast hn 18
    have w_27_le_one : w (27 : F) ≤ 1 := by exact_mod_cast hn 27
    have between_points_inequality : w (2 : F) = 1 := by
      have h2' : w (2 : F) ≤ 1 := by exact_mod_cast hn 2
      have h23 : w (2 : F) * w 3 = 1 := by
        rw [← map_mul, show (2 : F) * 3 = 6 by norm_num, reduction_coordinate_height_dichotomy]
      nlinarith [w.nonneg (2 : F), w.nonneg (3 : F)]
    have unit : ∀ u : F, w u < 1 → w (u + 1) = 1 := fun u hu => by
      have := IsNonarchimedean.add_eq_right_of_lt (f_neg := fun c => map_neg_eq_map w c)
        (h_lt := (show w u < w 1 by rwa [map_one])) (hna := hna)
      rwa [map_one] at this
    have hwy : w y ≤ 1 := by
      have h : w (y ^ 2) ≤ 1 := by
        rw [hE]
        exact bound_add_diophantine_approximation_bounds_7 _ _ (bound_add_diophantine_approximation_bounds_7 _ _ (house_pow_le_pow_house _ _ hx1) (hmul _ _ ha hx1)) hb
      rw [map_pow] at h
      nlinarith [w.nonneg y]
    have hwf : w (3 * x ^ 2 + a) ≤ 1 := bound_add_diophantine_approximation_bounds_7 _ _ (hmul _ _ degree_triple (house_pow_le_pow_house _ _ hx1)) ha
    by_cases hy1 : w y = 1
    · refine Or.inl ⟨hy1, ?_⟩
      rcases hx1.lt_or_eq with hlt | heq
      · exact Or.inr (unit x hlt)
      · exact Or.inl heq
    · have hylt : w y < 1 := lt_of_le_of_ne hwy hy1
      have hf : w (3 * x ^ 2 + a) = 1 := by
        by_contra kernel_nonzero
        have hflt : w (3 * x ^ 2 + a) < 1 := lt_of_le_of_ne hwf kernel_nonzero
        have fiber_product_construction : 4 * a ^ 3 + 27 * b ^ 2 =
            (4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x) * (3 * x ^ 2 + a) - (18 * a * x - 27 * b) * y ^ 2 := by
          linear_combination (18 * a * x - 27 * b) * hE
        have surj_valuation_struct : w (4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x) ≤ 1 :=
          hsub _ _ (bound_add_diophantine_approximation_bounds_7 _ _ (hmul _ _ square_cubic_bound (house_pow_le_pow_house _ _ ha)) (hmul _ _ (hmul _ _ product_bound_cubic_analytic_iteration_bounds ha) (house_pow_le_pow_house _ _ hx1)))
            (hmul _ _ (hmul _ _ product_bound_cubic hb) hx1)
        have choice_extension : w (18 * a * x - 27 * b) ≤ 1 :=
          hsub _ _ (hmul _ _ (hmul _ _ h_w_bound_3 ha) hx1) (hmul _ _ w_27_le_one hb)
        have hy2 : w (y ^ 2) < 1 := by
          rw [map_pow]
          nlinarith [w.nonneg y]
        have hlt : w (4 * a ^ 3 + 27 * b ^ 2) < 1 := by
          rw [fiber_product_construction, sub_eq_add_neg]
          refine (hna _ _).trans_lt (max_lt ?_ ?_)
          · rw [map_mul]
            exact (mul_le_of_le_one_left (w.nonneg _) surj_valuation_struct).trans_lt hflt
          · rw [map_neg_eq_map, map_mul]
            exact (mul_le_of_le_one_left (w.nonneg _) choice_extension).trans_lt hy2
        linarith
      refine Or.inr ⟨?_, unit y hylt⟩
      rw [map_div₀, hf, between_points_inequality, div_one]

end valuation_height_bounds_3.Integral
