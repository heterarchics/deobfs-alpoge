import Proofs.growth_witness_sieve

noncomputable section
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments

def scale_bound_property : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : witness_data_multivariate_polynomial_homogeneous d n),
  ((nat_ceil_pow W.witness_degree W.scale : ℕ) : ℝ) ^ 2 / 3 ≤ sum_lo_sq_times W.scale W.witness_sieve_set_construction ∧
  sum_lo_sq_times W.scale W.witness_sieve_set_construction ≤ module_map_teichmuller.energy_sum (inv_sq W.scale) W.witness_sieve_set_construction ∧
  module_map_teichmuller.energy_sum (inv_sq W.scale) W.witness_sieve_set_construction ≤ (1 + 3 / W.witness_log_scale ^ 2) * sum_lo_sq_times W.scale W.witness_sieve_set_construction ∧
  module_map_teichmuller.energy_sum (inv_sq W.scale) W.witness_sieve_set_construction ≤
    2 / 5 * ((nat_ceil_pow W.witness_degree W.scale : ℕ) : ℝ) ^ 2

private theorem eta_quadratic_inequality {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1 / 400) :
    (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  nlinarith [mul_nonneg h₀ h₀, mul_nonneg (mul_nonneg h₀ h₀) h₀]

theorem main_scale_bound_theorem : scale_bound_property := by
  intro A d n W
  have ht : (20 : ℝ) ≤ W.witness_log_scale := by
    have := W.cubic_growth_dominance.growth_bound.2.1
    exact le_of_add_le_of_nonneg_right this (by positivity)
  have hb : W.witness_degree ≠ 0 := by have := W.cubic_growth_dominance.b_lower_bound; omega
  set t := W.witness_log_scale
  set L := t ^ W.witness_degree
  set η := inv_sq W.scale
  set lam := ((nat_ceil_pow W.witness_degree W.scale : ℕ) : ℝ)
  have hη : η = (t ^ 2)⁻¹ := inv_pow _ _
  have h_nonneg_11 : 0 < η := by rw [hη]; positivity
  have hη₁ : η ≤ 1 / 400 := by
    rw [hη, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have hL : 20 ≤ L := ht.trans (le_self_pow₀ (by linarith) hb)
  have hs := second_moment_approximation (θ := 1 / 2) (η := η) (L := L) (by norm_num) (by norm_num)
    h_nonneg_11 (by linarith) (by linarith)
  have hmem := finset_element_bounds (θ := 1 / 2) (η := η) (L := L) (by norm_num) (by norm_num)
    h_nonneg_11 (by linarith) (by linarith)
  have hX := module_map_teichmuller.approximation_sandwich_bounds.sum_lo_squared_sandwich (Λ := W.witness_sieve_set_construction) h_nonneg_11 (by linarith)
    fun l hl => by linarith [(hmem l hl).1]
  change |sum_lo_sq_times W.scale W.witness_sieve_set_construction - _| ≤ _ at hs
  change sum_lo_sq_times W.scale W.witness_sieve_set_construction ≤ _ ∧ _ ≤ (1 + η) ^ 2 * sum_lo_sq_times W.scale W.witness_sieve_set_construction at hX
  set K := sum_lo_sq_times W.scale W.witness_sieve_set_construction
  set X := module_map_teichmuller.energy_sum η W.witness_sieve_set_construction
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  have h_log_pow_bound : L ≤ lam := le_nat_ceil_pow
  have log_pow_ceil_lt_log : lam < L + 1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ L by linarith)
  have t_inv_sq_le : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have hK : lam ^ 2 / 3 ≤ K := by nlinarith
  have hK₀ : 0 ≤ K := (by positivity : 0 ≤ lam ^ 2 / 3).trans hK
  have hsq : (1 + η) ^ 2 ≤ 1 + 3 / t ^ 2 := by rw [div_eq_mul_inv, ← hη]; nlinarith
  refine ⟨hK, hX.1, hX.2.trans (mul_le_mul_of_nonneg_right hsq hK₀), hX.2.trans ?_⟩
  have k_le_bound : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  calc (1 + η) ^ 2 * K ≤ (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left k_le_bound (sq_nonneg _)
    _ ≤ 2 / 5 * L ^ 2 :=
        mul_le_mul_of_nonneg_right (eta_quadratic_inequality h_nonneg_11.le hη₁) (sq_nonneg _)
    _ ≤ 2 / 5 * lam ^ 2 := by gcongr

end multivariate_polynomial_homogeneous
