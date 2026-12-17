module
public import Proofs.theta_series_modular_forms

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField Real Module Height

namespace height_security_bounds

variable {F : Type} [Field F] [NumberField F]

private def power_of_two_definition (m : ℕ) : ℕ := 2 ^ m

private theorem two_pow_sixteen_le_f_of_m (m : ℕ) (h : 200 ≤ m) : (2 : ℕ) ^ 200 ≤ power_of_two_definition m :=
  Nat.pow_le_pow_right (by norm_num) h

theorem two_pow_200_le_p {p : ℕ} (hp : security_parameter_bound ≤ p) : (2 : ℝ) ^ 200 ≤ p := by
  have h : (2 : ℕ) ^ 200 ≤ security_parameter_bound := two_pow_sixteen_le_f_of_m (2 ^ 160) (by norm_num)
  exact_mod_cast h.trans hp

theorem log_p_at_least_100 {p : ℕ} (hp : security_parameter_bound ≤ p) : 100 ≤ Real.log p := by
  have hl := Real.log_le_log (by positivity) (two_pow_200_le_p hp)
  rw [Real.log_pow] at hl
  have := Real.log_two_gt_d9
  push_cast at hl
  linarith

theorem linear_le_power_21 {L : ℝ} (hL : 100 ≤ L) : 2400 * L + 80000 ≤ L ^ 21 := by
  have h_pow_le_pow_7 : (100 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL 20
  have hm : L * 100 ^ 20 ≤ L ^ 21 := by
    calc L * 100 ^ 20 ≤ L * L ^ 20 := mul_le_mul_of_nonneg_left h_pow_le_pow_7 (by linarith)
      _ = L ^ 21 := by ring
  norm_num at hm
  linarith

theorem height_nonneg_height_reduction_main_theorem (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem logHeight_n_bound (n : ℕ) : logHeight₁ (n : F) ≤ finrank ℚ F * Real.log n := by
  have h := logHeight₁_sum_le (K := F) (Finset.range n) (fun _ => (1 : F))
  simpa [logHeight₁_one, totalWeight_eq_finrank] using h

theorem ht_div_1728_bound (x : F) : ht x ≤ ht (x / 1728) + 1728 := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by exact_mod_cast (show (1728 : ℕ) ≠ 0 by norm_num)
  have hn : logHeight₁ (1728 : F) ≤ finrank ℚ F * 1728 := by
    have h := logHeight_n_bound (F := F) 1728
    have nonvanishing_log_representation := Real.log_le_sub_one_of_pos (x := (1728 : ℝ)) (by norm_num)
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at h
    nlinarith
  have hmul : logHeight₁ x ≤ logHeight₁ (x / 1728) + logHeight₁ (1728 : F) := by
    have := logHeight₁_mul_le (x / 1728) (1728 : F)
    rwa [div_mul_cancel₀ x h_1728_ne_zero] at this
  unfold ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

theorem discriminant_log_bound_nonneg : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem log_bound_to_explicit {x K : ℝ} {m : ℕ} (hx : 1 ≤ x) (hK : 0 ≤ K)
    (h : x ≤ K * Real.log x ^ m) : x ≤ (K * (2 * m) ^ m) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, mul_one] at h ⊢
    nlinarith
  have hx0 : 0 ≤ x := by linarith
  have h_abs_m_eq : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hε : (0 : ℝ) < 1 / (2 * m) := by positivity
  have nonvanishing_log_representation : Real.log x ≤ 2 * m * x ^ (1 / (2 * m : ℝ)) := by
    have := Real.log_le_rpow_div hx0 hε
    rwa [div_div_eq_mul_div, div_one, mul_comm] at this
  have h_log_nonneg_9 : 0 ≤ Real.log x := Real.log_nonneg hx
  have house_pow_le_pow_house : Real.log x ^ m ≤ (2 * m) ^ m * √x := by
    calc Real.log x ^ m ≤ (2 * m * x ^ (1 / (2 * m : ℝ))) ^ m := pow_le_pow_left₀ h_log_nonneg_9 nonvanishing_log_representation m
      _ = (2 * m) ^ m * √x := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0, Real.sqrt_eq_rpow]
        congr 2
        field_simp
  have hs : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hxs : x = √x * √x := (Real.mul_self_sqrt hx0).symm
  have hle : √x ≤ K * (2 * m) ^ m := by
    have : √x * √x ≤ (K * (2 * m) ^ m) * √x := by
      rw [← hxs]
      calc x ≤ K * Real.log x ^ m := h
        _ ≤ K * ((2 * m) ^ m * √x) := mul_le_mul_of_nonneg_left house_pow_le_pow_house hK
        _ = (K * (2 * m) ^ m) * √x := by ring
    exact le_of_mul_le_mul_right this hs
  calc x = √x ^ 2 := by rw [sq, ← hxs]
    _ ≤ (K * (2 * m) ^ m) ^ 2 := pow_le_pow_left₀ hs.le hle 2

theorem height_bound_disjunction_implies_discriminant_height_bound (hR : height_bound_disjunction) : height_bound_with_discriminant_valuation_height_bounds_5 := by
  intro d A hA F _ _ hd W p hΔ hp hT h_derivation_kernel hN
  have h_volume_submodule : 2 * finrank ℚ F + 1 < p := by rw [hd]; exact h_derivation_kernel
  have hL := log_p_at_least_100 hT
  have h_linear_le_power := linear_le_power_21 hL
  have hD := discriminant_log_bound_nonneg (F := F)
  have hAD : 0 ≤ |A| * (1 + Real.log |(discr F : ℝ)|) := mul_nonneg (abs_nonneg A) hD
  have h0 := height_nonneg_height_reduction_main_theorem (j_invariant_variant W)
  have log_height_division_bound := ht_div_1728_bound (j_invariant_variant W)
  rcases hR F W p hΔ hp hT h_volume_submodule hN with h_j_bound_2 | delta_bound_hypothesis
  · linarith
  by_cases hx : j_invariant_variant W / 1728 = 0 ∨ j_invariant_variant W / 1728 = 1
  · have hz : ht (j_invariant_variant W / 1728) = 0 := by
      rcases hx with hx | hx <;> rw [hx] <;> simp [ht, logHeight₁_zero, logHeight₁_one]
    linarith
  rw [not_or] at hx
  have habc := hA F hd (j_invariant_variant W / 1728) hx.1 hx.2
  have leading_coeff_abs_pos : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) hD
  have h_inv_p_le : (1 : ℝ) / p ≤ 1 / 1200 :=
    one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (two_pow_200_le_p hT))
  have hc : (23 / 24 + 1 / (p : ℝ)) * ht (j_invariant_variant W) ≤ (23 / 24 + 1 / 1200) * ht (j_invariant_variant W) :=
    mul_le_mul_of_nonneg_right (by linarith) h0
  linarith

theorem height_bound_implies_prime_bound_expanded (hH : height_bound_with_discriminant_valuation_height_bounds_5) : explicit_prime_bound_expanded := by
  intro c γ d A hI hA F _ _ hd W p hΔ h_span_insert hp hN
  have hD := discriminant_log_bound_nonneg (F := F)
  have hB : 0 ≤ 50 * |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg A)) hD
  have d_le_b : 0 ≤ (d : ℝ) + 50 * |A| * (1 + Real.log |(discr F : ℝ)|) := by positivity
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hK2 : (0 : ℝ) ≤ (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 := sq_nonneg _
  have hlast : (0 : ℝ) ≤ c * (2 * (d + 50 * |A| * (1 + Real.log |(discr F : ℝ)|))) ^ γ :=
    mul_nonneg hc0 (pow_nonneg (by linarith) γ)
  have valuation_subring_integral_2 : (0 : ℝ) ≤ security_parameter_bound := Nat.cast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  by_cases hT : security_parameter_bound ≤ p
  swap
  · have : (p : ℝ) ≤ security_parameter_bound := by exact_mod_cast (not_le.mp hT).le
    linarith
  by_cases h2 : 2 * d + 1 < p
  swap
  · have : (p : ℝ) ≤ 2 * d + 1 := by exact_mod_cast not_lt.mp h2
    linarith
  have h_approx_bound_10 := hH d A hA F hd W p hΔ hp hT h2 hN
  have h_zero_locus_prop := hI F W p hΔ h_span_insert hp hN
  rw [hd] at h_zero_locus_prop
  have h0 := height_nonneg_height_reduction_main_theorem (j_invariant_variant W)
  have l_pos : 0 ≤ Real.log p ^ 21 := pow_nonneg (by linarith [log_p_at_least_100 hT]) 21
  have hmono : ((d : ℝ) + ht (j_invariant_variant W)) ^ γ ≤
      ((d : ℝ) + Real.log p ^ 21 + 50 * |A| * (1 + Real.log |(discr F : ℝ)|)) ^ γ :=
    pow_le_pow_left₀ (by linarith) (by linarith) γ
  have hp1 : (p : ℝ) ≤
      c * ((d : ℝ) + Real.log p ^ 21 + 50 * |A| * (1 + Real.log |(discr F : ℝ)|)) ^ γ :=
    h_zero_locus_prop.trans (mul_le_mul_of_nonneg_left hmono hc0)
  by_cases p_j_eq_two_false : Real.log p ^ 21 ≤ d + 50 * |A| * (1 + Real.log |(discr F : ℝ)|)
  · have hm : ((d : ℝ) + Real.log p ^ 21 + 50 * |A| * (1 + Real.log |(discr F : ℝ)|)) ^ γ ≤
        (2 * (d + 50 * |A| * (1 + Real.log |(discr F : ℝ)|))) ^ γ :=
      pow_le_pow_left₀ (by linarith) (by linarith) γ
    have := mul_le_mul_of_nonneg_left hm hc0
    linarith
  rw [not_le] at p_j_eq_two_false
  have hm : ((d : ℝ) + Real.log p ^ 21 + 50 * |A| * (1 + Real.log |(discr F : ℝ)|)) ^ γ ≤
      (2 * Real.log p ^ 21) ^ γ :=
    pow_le_pow_left₀ (by linarith) (by linarith) γ
  have hp2 : (p : ℝ) ≤ (c * 2 ^ γ) * Real.log p ^ (21 * γ) := by
    calc (p : ℝ) ≤ c * (2 * Real.log p ^ 21) ^ γ := hp1.trans (mul_le_mul_of_nonneg_left hm hc0)
      _ = (c * 2 ^ γ) * Real.log p ^ (21 * γ) := by rw [mul_pow, ← pow_mul]; ring
  have eval_cone_eq_one : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hK : (0 : ℝ) ≤ c * 2 ^ γ := mul_nonneg hc0 (pow_nonneg zero_le_two γ)
  have key := log_bound_to_explicit eval_cone_eq_one hK hp2
  have e : (2 * ((21 * γ : ℕ) : ℝ)) = 42 * γ := by push_cast; ring
  rw [e] at key
  linarith

end height_security_bounds

theorem main_result_conclusion_decomposition : height_security_bounds := fun hR =>
  ⟨height_security_bounds.height_bound_disjunction_implies_discriminant_height_bound hR, height_security_bounds.height_bound_implies_prime_bound_expanded (height_security_bounds.height_bound_disjunction_implies_discriminant_height_bound hR)⟩

end valuation_height_bounds_4
