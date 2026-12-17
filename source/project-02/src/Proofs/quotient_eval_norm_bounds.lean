import Proofs.laurent_pole_approximation

noncomputable section

open Filter Polynomial Bornology

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

private theorem mvpoly_complex_growth_bound {P Q : ℂ[X]} (hQ : Q ≠ 0) (h : P.natDegree ≤ Q.natDegree) :
    ∃ M > (0 : ℝ), ∀ᶠ T in cobounded ℂ, ‖P.eval T‖ ≤ M * ‖Q.eval T‖ := by
  have total_coeff_degree : P.degree ≤ Q.degree := degree_le_natDegree.trans (by rw [degree_eq_natDegree hQ]; exact_mod_cast h)
  obtain ⟨M, hM, hb⟩ := (isBigO_cobounded_of_degree_le total_coeff_degree).exists_pos
  exact ⟨M, hM, hb.bound⟩

theorem quotient_eval_norm_upper_bound {D : ℂ[X]} {k n : ℕ} {c : ℝ} (hc : 0 < c) (h : n + k < k * D.natDegree) :
    ∃ C : ℝ, ∀ᶠ T in cobounded ℂ, ∀ z : ℂ, c * ‖z‖ ^ k ≤ ‖T‖ ^ n → ‖T * (z / D.eval T)‖ ^ k * ‖T‖ ≤ C := by
  have hD : D ≠ 0 := by rintro rfl; simp at h
  obtain ⟨M, hM, hb⟩ := mvpoly_complex_growth_bound (P := X ^ (n + k + 1)) (pow_ne_zero k hD)
    (by rw [natDegree_X_pow, natDegree_pow]; exact h)
  refine ⟨M / c, ?_⟩
  filter_upwards [hb, (eventually_eval_ne_zero_cofinite hD).filter_mono (le_cofinite ℂ)] with T hT kernel_nonzero z hz
  simp only [eval_pow, eval_X, norm_pow] at hT
  have hpos : 0 < ‖D.eval T‖ ^ k := pow_pos (norm_pos_iff.2 kernel_nonzero) k
  rw [norm_mul, norm_div, mul_pow, div_pow, le_div_iff₀ hc]
  calc ‖T‖ ^ k * (‖z‖ ^ k / ‖D.eval T‖ ^ k) * ‖T‖ * c
      = (c * ‖z‖ ^ k) * ‖T‖ ^ (k + 1) / ‖D.eval T‖ ^ k := by ring
    _ ≤ ‖T‖ ^ n * ‖T‖ ^ (k + 1) / ‖D.eval T‖ ^ k := by gcongr
    _ ≤ M := by rw [div_le_iff₀ hpos, ← pow_add, ← add_assoc]; exact hT

theorem quotient_eval_norm_lower_bound {D : ℂ[X]} {k n : ℕ} {c : ℝ} (hc : 0 < c) (hD : D ≠ 0) (hk : 0 < k)
    (h : k * D.natDegree ≤ n + k) :
    ∃ c' > (0 : ℝ), ∀ᶠ T in cobounded ℂ, ∀ z : ℂ, c * ‖T‖ ^ n ≤ ‖z‖ ^ k → c' ≤ ‖T * (z / D.eval T)‖ := by
  obtain ⟨M, hM, hb⟩ := mvpoly_complex_growth_bound (P := D ^ k) (Q := X ^ (n + k)) (pow_ne_zero _ X_ne_zero)
    (by rw [natDegree_X_pow, natDegree_pow]; exact h)
  have exists_orthogonal_nilpotent_element : 0 < min 1 (c / M) := lt_min one_pos (div_pos hc hM)
  refine ⟨min 1 (c / M), exists_orthogonal_nilpotent_element, ?_⟩
  filter_upwards [hb, (eventually_eval_ne_zero_cofinite hD).filter_mono (le_cofinite ℂ)] with T hT kernel_nonzero z hz
  simp only [eval_pow, eval_X, norm_pow] at hT
  have hpos : 0 < ‖D.eval T‖ ^ k := pow_pos (norm_pos_iff.2 kernel_nonzero) k
  refine le_of_pow_le_pow_left₀ hk.ne' (norm_nonneg _) ?_
  calc min 1 (c / M) ^ k ≤ min 1 (c / M) := pow_le_of_le_one exists_orthogonal_nilpotent_element.le (min_le_left _ _) hk.ne'
    _ ≤ c / M := min_le_right _ _
    _ ≤ ‖T * (z / D.eval T)‖ ^ k := by
      rw [norm_mul, norm_div, mul_pow, div_pow, ← mul_div_assoc, div_le_div_iff₀ hM hpos]
      calc c * ‖D.eval T‖ ^ k ≤ c * (M * ‖T‖ ^ (n + k)) := by gcongr
        _ = ‖T‖ ^ k * (c * ‖T‖ ^ n) * M := by ring
        _ ≤ ‖T‖ ^ k * ‖z‖ ^ k * M := by gcongr

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
