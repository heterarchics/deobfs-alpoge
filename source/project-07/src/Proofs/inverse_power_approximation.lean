module
public import Proofs.bivariate_poly_density

@[expose] public section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

namespace inverse_power_approximation

theorem inverse_power_approximation_2 (L a κ c : ℝ) (hL : 0 < L) (ha : 0 < a) (hκ : 0 < κ) :
    ∃ κ' c' : ℝ, 0 < κ' ∧ 0 < c' ∧ ∀ x y : ℝ, |x - a * y ^ L| ≤ κ' * y ^ L → c' < y →
      |y - a ^ (-(1 / L)) * x ^ (1 / L)| ≤ κ * x ^ (1 / L) ∧ c < x := by
  have hcont : ContinuousAt (fun t : ℝ => t ^ (-(1 / L))) a :=
    Real.continuousAt_rpow_const _ _ (Or.inl ha.ne')
  obtain ⟨δ, hδ, h_delta_prime_bound⟩ := Metric.continuousAt_iff.mp hcont κ hκ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hL).eventually_gt_atTop (2 * |c| / a))
  refine ⟨min (a / 2) (δ / 2), max N 1, by positivity, by positivity, ?_⟩
  intro x y hx hy
  have hy0 : 0 < y := (lt_of_lt_of_le zero_lt_one (le_max_right N 1)).trans hy
  have hyL : 0 < y ^ L := Real.rpow_pos_of_pos hy0 L
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = x / y ^ L := ⟨_, rfl⟩
  have hxt : x = t * y ^ L := by rw [ht, div_mul_cancel₀ _ hyL.ne']
  have hypotheses_imply_all_satisfying : |t - a| ≤ min (a / 2) (δ / 2) := by
    have e : |x - a * y ^ L| = |t - a| * y ^ L := by
      rw [hxt, ← sub_mul, abs_mul, abs_of_pos hyL]
    rw [e] at hx
    exact le_of_mul_le_mul_right hx hyL
  have h_kappa_ge_one : min (a / 2) (δ / 2) ≤ a / 2 := min_le_left _ _
  have h_softplus_cont_diff : min (a / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
  have height_eq_one_when_in_ring : a / 2 ≤ t := by
    have := (abs_le.mp hypotheses_imply_all_satisfying).1
    linarith
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have h_9 : 2 * |c| / a < y ^ L := hN y (le_trans (le_max_left _ _) hy.le)
  have hcx : c < x := by
    have h1 : a / 2 * y ^ L ≤ x := by
      rw [hxt]
      exact mul_le_mul_of_nonneg_right height_eq_one_when_in_ring hyL.le
    have h2 : |c| < a / 2 * y ^ L := by
      rw [div_lt_iff₀ ha] at h_9
      linarith
    linarith [le_abs_self c]
  refine ⟨?_, hcx⟩
  have house_pow_le_pow_house : x ^ (1 / L) = t ^ (1 / L) * y := by
    rw [hxt, Real.mul_rpow height_of_finite_family_nonneg.le hyL.le, ← Real.rpow_mul hy0.le, mul_one_div_cancel hL.ne',
      Real.rpow_one]
  have hdist : dist t a < δ := by
    rw [Real.dist_eq]
    linarith
  have hg := h_delta_prime_bound hdist
  rw [Real.dist_eq] at hg
  have htp : 0 < t ^ (1 / L) := Real.rpow_pos_of_pos height_of_finite_family_nonneg _
  have hinv : t ^ (-(1 / L)) * t ^ (1 / L) = 1 := by
    rw [Real.rpow_neg height_of_finite_family_nonneg.le, inv_mul_cancel₀ htp.ne']
  have e : y - a ^ (-(1 / L)) * x ^ (1 / L) =
      (t ^ (-(1 / L)) - a ^ (-(1 / L))) * (t ^ (1 / L) * y) := by
    rw [house_pow_le_pow_house]
    linear_combination (-y) * hinv
  rw [e, abs_mul, abs_of_pos (mul_pos htp hy0), house_pow_le_pow_house]
  exact mul_le_mul_of_nonneg_right hg.le (mul_pos htp hy0).le

end inverse_power_approximation

theorem parameter_inversion_subset_holds : parameter_inversion_subset := by
  intro lam a κ c is_homogeneous_2 ha hκ
  have hL : (0 : ℝ) < lam := by exact_mod_cast is_homogeneous_2
  obtain ⟨κ', c', hκ', hc', h⟩ := inverse_power_approximation.inverse_power_approximation_2 (lam : ℝ) a κ c hL ha hκ
  refine ⟨κ', c', hκ', hc', ?_⟩
  intro z hz
  obtain ⟨h1, h2⟩ := hz
  obtain ⟨h3, h4⟩ := h (z.1 : ℝ) (z.2 : ℝ) h1 h2
  change |((z.2 : ℚ) : ℝ) - a ^ (-(1 / (lam : ℝ))) * ((z.1 : ℚ) : ℝ) ^ (((1 / lam : ℚ)) : ℝ)| ≤
      κ * ((z.1 : ℚ) : ℝ) ^ (((1 / lam : ℚ)) : ℝ) ∧ c < ((z.1 : ℚ) : ℝ)
  rw [Rat.cast_div, Rat.cast_one]
  exact ⟨h3, h4⟩

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
