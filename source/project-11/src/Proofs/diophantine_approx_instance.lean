import Proofs.empty_module_14

namespace multivariate_polynomial_homogeneous.gaussian_degree_bounds.multivariable_degree_bounds

private lemma exp_le_four_pow (B : ℕ) : Real.exp B ≤ (4 : ℝ) ^ B := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) B

private lemma four_pow_le_iterated_tower (B x : ℕ) (hB : B ≤ diophantine_approximation_height_bounds.sub_fin_succ 2 x) :
    4 ^ B ≤ diophantine_approximation_height_bounds.sub_fin_succ 3 (x + 1) := by
  have hB' : B ≤ 2 ^ 2 ^ x := by simpa [diophantine_approximation_height_bounds.sub_fin_succ] using hB
  have h1 : 2 ≤ 2 ^ 2 ^ x :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ x := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have h2 : 2 ^ 2 ^ (x + 1) = 2 ^ 2 ^ x * 2 ^ 2 ^ x := by rw [pow_succ, pow_mul, sq]
  have hT : 2 * B ≤ 2 ^ 2 ^ (x + 1) := by rw [h2]; nlinarith
  simp only [diophantine_approximation_height_bounds.sub_fin_succ]
  calc 4 ^ B = 2 ^ (2 * B) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ 2 ^ 2 ^ (x + 1) := Nat.pow_le_pow_right (by norm_num) hT

theorem diophantine_approximation_property_instance : diophantine_approximation_property_diophantine_complexity_bounds_2 := by
  intro n B x hB delta_bound_hypothesis a b c ha hb hab hc
  set R : ℕ := diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (a * b * c) with hR
  set K : ℕ := diophantine_approximation_height_bounds.sub_fin_succ 3 (x + 1) with h_k_def
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have r_nonneg : 0 < R := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast r_nonneg
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have house_pow_le_pow_house : (1 : ℝ) ≤ (R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) :=
    Real.one_le_rpow hR1 (by linarith)
  have hK : (4 : ℝ) ^ B ≤ (K : ℝ) := by exact_mod_cast four_pow_le_iterated_tower B x hB
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := (one_le_pow₀ (by norm_num)).trans hK
  have hc : (c : ℝ) ≤ (R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) ∨ (c : ℝ) ≤ K := by
    rcases lt_or_ge (Real.log c) B with hlt | independent_on_Z
    · right
      have h1 : (c : ℝ) < Real.exp B := (Real.log_lt_iff_lt_exp hc0).1 hlt
      linarith [exp_le_four_pow B]
    · left
      have h := delta_bound_hypothesis a b c ha hb hab hc independent_on_Z
      push_cast at h
      have fiber_product_construction : (1 + 1 / ((n : ℝ) + 1)) * (1 - 1 / ((n : ℝ) + 2)) = 1 := by
        field_simp
        ring
      have nonvanishing_log_representation : Real.log c ≤ (1 + 1 / ((n : ℝ) + 1)) * Real.log R :=
        calc Real.log c = (1 + 1 / ((n : ℝ) + 1)) * ((1 - 1 / ((n : ℝ) + 2)) * Real.log c) := by
              rw [← mul_assoc, fiber_product_construction, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left h.le (by linarith)
      rw [← Real.log_le_log_iff hc0 (by positivity), Real.log_rpow (by positivity)]
      exact nonvanishing_log_representation
  rcases hc with hc | hc
  · calc (c : ℝ) ≤ 1 * (R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := by rw [one_mul]; exact hc
      _ ≤ _ := by gcongr
  · calc (c : ℝ) ≤ K * 1 := by rw [mul_one]; exact hc
      _ ≤ _ := by gcongr

end multivariate_polynomial_homogeneous.gaussian_degree_bounds.multivariable_degree_bounds
