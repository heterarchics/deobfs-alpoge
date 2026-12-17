module
public import Proofs.radical_abc_bound

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private lemma lemma_K_positive {ε K : ℝ} (h : fibonacci_square_bound ε K) : 0 < K := by
  have h1 := h 1 le_rfl
  by_contra hK
  have : 0 ≤ (30 * (Nat.fib 1 : ℝ) * radical_diophantine_approximation_height_bounds (Nat.fib 1)) ^ (1 + ε) := by positivity
  simp only [Nat.fib_one, Nat.cast_one, one_pow] at h1 this
  nlinarith

theorem epsilon_limit_implies_conclusion_main : epsilon_bound_implies_fibonacci_result := by
  intro hB δ hδ
  obtain ⟨K, hK⟩ := hB (δ / 2) (by positivity)
  set ε := δ / 2 with hε
  have abs_norm_pos_4 := lemma_K_positive hK
  set A : ℝ := 4 * K * 30 ^ (1 + ε) with hA
  have h_num_ne_zero : 0 < A := by positivity
  have hz : 0 < 1 + ε := by positivity
  refine ⟨A ^ (-(1 + ε)⁻¹), Real.rpow_pos_of_pos h_num_ne_zero _, fun n hn => ?_⟩
  set F : ℝ := (Nat.fib n : ℝ) with hF
  set R : ℝ := (radical_diophantine_approximation_height_bounds (Nat.fib n) : ℝ)
  have h_norm_pos_6 : 0 < F := by simpa [hF] using Nat.fib_pos.2 hn
  have spectrum_map_composition_2 : 1 ≤ F := by simpa [hF] using Nat.one_le_iff_ne_zero.2 (Nat.fib_pos.2 hn).ne'
  have r_nonneg : 0 ≤ R := by positivity
  rw [← Real.rpow_le_rpow_iff (by positivity) r_nonneg hz, Real.mul_rpow (by positivity)
    (by positivity), ← Real.rpow_mul h_num_ne_zero.le, ← Real.rpow_mul h_norm_pos_6.le,
    neg_mul, inv_mul_cancel₀ hz.ne', Real.rpow_neg_one]
  have hbound : F ^ (2 : ℝ) ≤ A * F ^ (1 + ε) * R ^ (1 + ε) := by
    have := hK n hn
    rw [Real.mul_rpow (by positivity) r_nonneg, Real.mul_rpow (by norm_num) h_norm_pos_6.le] at this
    rw [Real.rpow_two, hA]
    linarith
  have exp_nilpotent_intertiner : (1 - δ) * (1 + ε) ≤ 1 - ε := by rw [hε]; nlinarith
  calc A⁻¹ * F ^ ((1 - δ) * (1 + ε)) ≤ A⁻¹ * F ^ (1 - ε) := by
        gcongr
    _ ≤ R ^ (1 + ε) := by
        rw [inv_mul_le_iff₀ h_num_ne_zero]
        have hsplit : F ^ (2 : ℝ) = F ^ (1 - ε) * F ^ (1 + ε) := by
          rw [← Real.rpow_add h_norm_pos_6]; ring_nf
        have hpos : 0 < F ^ (1 + ε) := Real.rpow_pos_of_pos h_norm_pos_6 _
        nlinarith

end valuation_height_bounds_4
