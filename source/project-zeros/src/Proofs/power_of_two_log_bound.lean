module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace spectral_character_approximation.dense_embedding_data.approximation_log_bound

theorem power_of_two_log_bound : ∃ C : ℝ, 0 < C ∧ ∀ R Θ supported_by_K_only : ℝ, 1 ≤ R → 0 ≤ Θ → 100 ≤ supported_by_K_only →
    ∃ ν : ℕ, (3 * R * (1 + Θ)) ^ 2 ≤ 2 ^ ν ∧
      8 + ν * supported_by_K_only * (3 * R) * Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤
        C * supported_by_K_only * R * Real.log (2 * R * (1 + Θ)) ^ 2 := by
  refine ⟨200, by norm_num, ?_⟩
  intro R Θ supported_by_K_only hR hΘ hc
  have r_nonneg : (0 : ℝ) ≤ R := by linarith
  have h_poly_eval_zero_2 : 0 ≤ R * Θ := mul_nonneg r_nonneg hΘ
  set Y := 3 * R * (1 + Θ) with hY
  set X := 2 * R * (1 + Θ) with hX
  have h_pow_le_pow_three : 3 ≤ Y := by rw [hY]; nlinarith
  have hX2 : 2 ≤ X := by rw [hX]; nlinarith
  have h_dot_product_pos : 0 < Y := by linarith
  have h_pos_x : 0 < X := by linarith
  have hYX : Y ≤ 2 * X := by rw [hY, hX]; nlinarith
  have hex : ∃ n : ℕ, Y ^ 2 ≤ 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Y ^ 2) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  classical
  obtain ⟨ν, hν, h_min_exponent⟩ : ∃ ν : ℕ, Y ^ 2 ≤ 2 ^ ν ∧ ∀ m < ν, ¬ Y ^ 2 ≤ 2 ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have h_nonneg_12 : ν ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hν
    nlinarith
  have bound_monotone_exponent : (2 : ℝ) ^ ν ≤ 2 * Y ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
    have hk := h_min_exponent k (by omega)
    push_neg at hk
    rw [pow_succ]
    linarith
  refine ⟨ν, hν, ?_⟩
  have ha : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have implies_hecke_eigenvec_and_sl2_triple_3 : Real.log 2 ≤ Real.log X := (Real.log_le_log_iff (by norm_num) h_pos_x).2 hX2
  have h_last_bound_3 : 0 ≤ Real.log X := by linarith
  have h_log_y_eq : Real.log Y ≤ Real.log 2 + Real.log X := by
    rw [← Real.log_mul (by norm_num) h_pos_x.ne']
    exact (Real.log_le_log_iff h_dot_product_pos (by linarith)).2 hYX
  have card_v_bound : (ν : ℝ) * Real.log 2 ≤ 3 * Real.log 2 + 2 * Real.log X := by
    have h1 := (Real.log_le_log_iff (by positivity) (by positivity)).2 bound_monotone_exponent
    rw [Real.log_mul (by norm_num) (pow_pos h_dot_product_pos 2).ne', Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hK : Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤ 8 * Real.log X := by
    have he : (2 : ℝ) ^ (ν + 1) * (3 * R) * (1 + Θ) = 2 * 2 ^ ν * Y := by rw [hY]; ring
    rw [he, Real.log_mul (by positivity) h_dot_product_pos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    linarith
  have h_fourth_6 : (ν : ℝ) * Real.log X ≤ 7.25 * Real.log X ^ 2 := by
    have h1 : (ν : ℝ) * Real.log 2 * Real.log X ≤ (3 * Real.log 2 + 2 * Real.log X) * Real.log X :=
      mul_le_mul_of_nonneg_right card_v_bound h_last_bound_3
    have h2 : (ν : ℝ) * Real.log X * 0.6931471803 ≤ (ν : ℝ) * Real.log X * Real.log 2 :=
      mul_le_mul_of_nonneg_left ha.le (by positivity)
    have h3 : Real.log 2 * Real.log X ≤ Real.log X * Real.log X := mul_le_mul_of_nonneg_right implies_hecke_eigenvec_and_sl2_triple_3 h_last_bound_3
    nlinarith
  have hP : (100 : ℝ) ≤ supported_by_K_only * R := by nlinarith
  have linear_le_tower : (0.48 : ℝ) ≤ Real.log X ^ 2 := by nlinarith
  have hPl : (100 : ℝ) * 0.48 ≤ supported_by_K_only * R * Real.log X ^ 2 :=
    mul_le_mul hP linear_le_tower (by norm_num) (by linarith)
  have hA : (ν : ℝ) * supported_by_K_only * (3 * R) * Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤
      (ν : ℝ) * supported_by_K_only * (3 * R) * (8 * Real.log X) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  have hB : supported_by_K_only * R * ((ν : ℝ) * Real.log X) ≤ supported_by_K_only * R * (7.25 * Real.log X ^ 2) :=
    mul_le_mul_of_nonneg_left h_fourth_6 (by linarith)
  nlinarith

end spectral_character_approximation.dense_embedding_data.approximation_log_bound
