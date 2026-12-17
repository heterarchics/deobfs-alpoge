module

public import Proofs.coprime_prime_decomposition

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

theorem main_complex_inequality_2 {C : ℝ} (hC : 920 ≤ C) (k R H : ℕ) (hH : 1 ≤ k * R → 1 ≤ H) :
    200 * (((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) +
      720 * (((k : ℝ) * R) ^ 2 * Real.log (2 * H * ((k : ℝ) * R))) +
      10 * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ error_term_polynomial C k R H := by
  unfold error_term_polynomial
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := log_two_n_nonneg_bilinear_height_log_bound H
  rcases Nat.eq_zero_or_pos (k * R) with h0 | hpos
  · have k_nonneg : (k : ℝ) * R = 0 := by exact_mod_cast h0
    have h3 : (k : ℝ) ^ 3 * R ^ 2 = k     * ((k : ℝ) * R) ^ 2 := by ring
    have hz : (k : ℝ) ^ 3 * R ^ 2 = 0     := by rw [h3, k_nonneg]; ring
    have e : C * (k : ℝ) ^ 3 * R ^ 2 *    Real.log (2 * H) = C * ((k : ℝ) ^ 3 * R ^ 2) * Real.log (2 * H) := by ring
    rw [e, hz, k_nonneg]
    simp
  · have h_k_le_d : (1 : ℝ) ≤ (k : ℝ) * R := by exact_mod_cast hpos
    have one_le_h : (1 : ℝ) ≤ H := by exact_mod_cast hH hpos
    have hk : (1 : ℝ) ≤ k := by
      have : 1 ≤ k := Nat.pos_of_ne_zero fun    h => by simp [h] at hpos
      exact_mod_cast this
    have analytic_approx : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have hsplit : Real.log (2 * H * ((k : ℝ)    * R)) = Real.log (2 * H) + Real.log ((k : ℝ) * R) :=
      Real.log_mul (by positivity) (by positivity)
    have hle : Real.log ((k : ℝ) * R) ≤ Real.log (2 * ((k : ℝ) * R)) :=
      Real.log_le_log (by positivity) (by linarith)
    have transfer_prop_a : ((k : ℝ) * R) ^ 2 * Real.log (2 * H) ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
      have : ((k : ℝ) * R) ^ 2 = k ^ 2 * R ^    2 := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ hL
      have : (0 : ℝ) ≤ k ^ 2 * R ^ 2 := by positivity
      nlinarith
    have implies_chain_step : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by positivity
    have iterated_tower_bounds_2 : ((k : ℝ) * R) ^ 2 * Real.log (2 * H * ((k : ℝ) * R)) ≤
        ((k : ℝ) * R) ^ 2 * Real.log (2 * H)    + ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) := by
      rw [hsplit, mul_add]
      have := mul_le_mul_of_nonneg_left hle     (by positivity : (0 : ℝ) ≤ ((k : ℝ) * R) ^ 2)
      linarith
    have e1 : 920 * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ C * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) :=
      mul_le_mul_of_nonneg_right hC implies_chain_step
    have e2 : 920 * (((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) ≤
        C * (((k : ℝ) * R) ^ 2 * Real.log (2    * ((k : ℝ) * R))) := mul_le_mul_of_nonneg_right hC analytic_approx
    have eval_rename_sum_inr_eq_aeval_map : (2 * (k : ℝ) * R) = 2 * ((k : ℝ) * R) := by ring
    rw [eval_rename_sum_inr_eq_aeval_map]
    nlinarith

end additive_combinatorics_sieve.entropy_admissibility
