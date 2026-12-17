module
public import Proofs.height_discriminant_bounds_3

@[expose] public section

namespace valuation_height_bounds_4

private lemma sq_mul_small_h_le_one {h : ℝ} {k M : ℕ} (hk : k ≤ M) (hM : 0 < M)
    (hh : h < 1 / ((M : ℝ) ^ 2)) : (k : ℝ) ^ 2 * h ≤ 1 := by
  have hM' : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  rcases le_or_gt 0 h with h0 | h0
  · have h_degree_bound_19 : (k : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by gcongr
    calc (k : ℝ) ^ 2 * h ≤ (M : ℝ) ^ 2 * h := mul_le_mul_of_nonneg_right h_degree_bound_19 h0
      _ ≤ (M : ℝ) ^ 2 * (1 / (M : ℝ) ^ 2) := by     gcongr
      _ = 1 := by field_simp
  · have : (k : ℝ) ^ 2 * h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
    linarith

theorem conclusion_prop_a_holds : height_reciprocal_bound_conclusion_proposition := by
  intro h_approx_bound_7 vec_dot_prop h_factorization_7 A B hD H hH P hP
  set M : ℕ := exponential_in_H (1 + base_exponent_eight * H) + 1 with matrix_def_proof
  have hden : ((bounded_add_order H : ℕ) : ℝ) = (M : ℝ) ^ 2 := by
    simp [bounded_add_order, matrix_def_proof]
  rw [hden]
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have m_pos_x : 0 < M := Nat.succ_pos _
  let f : ℕ → elliptic_curve_points_type A B := fun k ↦ (k + 1) • P
  have hinj : Function.Injective f := by
    intro a b hab
    have := (injective_nsmul_iff_not_isOfFinAddOrder.mpr hP) hab
    omega
  let s : Finset (elliptic_curve_points_type A B) := (Finset.range M).image f
  have hcard : s.card = M := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hbound : ∀ Q ∈ s, Q.naiveHeight ≤ ((1 + base_exponent_eight * H : ℕ) : ℝ) := by
    intro Q hQ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hQ
    have h_degree_bound_19 : k + 1 ≤ M := Finset.mem_range.mp hk
    have hq := vec_dot_prop A B hD P ((k + 1 : ℕ) : ℤ)
    rw [natCast_zsmul] at hq
    have hcan : canonical_height_valuation_height_bounds_5_3 (f k) ≤ 1 := by
      change canonical_height_valuation_height_bounds_5_3 ((k + 1) • P) ≤ 1
      rw [hq]
      push_cast
      exact_mod_cast sq_mul_small_h_le_one (h := canonical_height_valuation_height_bounds_5_3 P) h_degree_bound_19 m_pos_x hlt
    have hc := h_approx_bound_7 A B hD (f k)
    have hab := (abs_le.mp hc).1
    have h_h_bound : log_height_bound_valuation_height_bounds_5_3 A B ≤ (H : ℝ) := hH
    have z_sub_x_ne_zero : (base_exponent_eight : ℝ) = 8 := by norm_num [base_exponent_eight]
    rw [z_sub_x_ne_zero] at hab
    push_cast
    rw [z_sub_x_ne_zero]
    linarith
  have := h_factorization_7 A B hD (1 + base_exponent_eight * H) s hbound
  omega

end valuation_height_bounds_4
