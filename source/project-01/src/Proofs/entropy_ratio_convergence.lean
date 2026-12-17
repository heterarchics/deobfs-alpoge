module

public import Proofs.weighted_valuation_comparison

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

theorem bin_entropy_upper_bound_measure_minkowski_constructions_2 {J : ℝ} (left_kernel_of_one_minus_eps : 1 < J) : Real.binEntropy (1 / J) ≤ (Real.log J + 1) / J := by
  have h₀ : 0 < 1 - 1 / J := by rw [sub_pos, div_lt_one (by linarith)]; exact left_kernel_of_one_minus_eps
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 h₀)) h₀.le
  rw [mul_sub, mul_inv_cancel₀ h₀.ne', Real.log_inv] at h₁
  have h₂ : Real.log (1 / J) = -Real.log J := by rw [one_div, Real.log_inv]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, h₂, add_div]
  linarith [show Real.log J / J = 1 / J * Real.log J by ring]

theorem rescaled_dimension_inequality {n k k₁ l e N u L g : ℝ} (hl : 0 < l) (hu : √u ≤ g) (hL : √u * √L ≤ g)
    (h : 2 * (n * k) - 3 / 2 * l * (n * k₁) ≤ √(n * k) * (2 * (e + √(5 * (n * k) - N ^ 2)) + 2 * l * √(Real.log 2)) +
      30 * l * √u * (√(n * k) + l * √L)) :
    (2 * (k / l ^ 2) - 3 / 2 * (k₁ / l)) * n ≤ √(n * (k / l ^ 2)) *
      (2 * √(Real.log 2) + 2 * (e / l + √(5 * (n * (k / l ^ 2)) - (N / l) ^ 2))) +
      30 * (g * √(n * (k / l ^ 2)) + g) := by
  have root : ∀ x, √x = √(x / l ^ 2) * l := fun x => by
    rw [Real.sqrt_div' _ (sq_nonneg l), Real.sqrt_sq hl.le, div_mul_cancel₀ _ hl.ne']
  rw [root (n * k), root (5 * (n * k) - N ^ 2), mul_div_assoc n,
    show (5 * (n * k) - N ^ 2) / l ^ 2 = 5 * (n * (k / l ^ 2)) - (N / l) ^ 2 by ring] at h
  set a := √(n * (k / l ^ 2))
  set b := √(5 * (n * (k / l ^ 2)) - (N / l) ^ 2)
  have err : √u * a + √u * √L ≤ g * a + g := add_le_add (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)) hL
  refine le_of_mul_le_mul_right ?_ (pow_pos hl 2)
  calc (2 * (k / l ^ 2) - 3 / 2 * (k₁ / l)) * n * l ^ 2 = 2 * (n * k) - 3 / 2 * l * (n * k₁) := by field_simp
    _ ≤ _ := h
    _ = (a * (2 * √(Real.log 2) + 2 * (e / l + b)) + 30 * (√u * a + √u * √L)) * l ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
include S in
theorem bin_entropy_log_bound {q : ℕ → ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ c * Real.log (R.J i)) : ∀ᶠ i in (R.U : Filter ℕ),
    √(Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i)) ≤ √(1 / R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i) ∧
    √(Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i)) * √(Real.log (q i)) ≤ √(1 / R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i) := by
  filter_upwards [hq, S.log_J_sandwiched_by_lambda, R.eventually_exceeds_constant (2 + 3 * c), R.J_power_relations, ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_gt_atTop 1] with
    i hq ⟨l₁, l₂⟩ matrix_product_identity_with_ratios ⟨e, _⟩ galois_sum_bound
  set t := R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i
  have t1 : 1 ≤ t := by linarith
  have h_ideal_le_bound : Real.log (R.J i) ≤ t := l₁.trans l₂
  have lq : Real.log (q i) ≤ c * t := hq.trans (by gcongr)
  have u : Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i) ≤ t ^ 2 / t ^ 20 :=
    calc _ ≤ (Real.log (R.J i) + 1) / R.J i + 3 * (1 / R.J i) * Real.log (q i) := by
          gcongr; exact bin_entropy_upper_bound_measure_minkowski_constructions_2 galois_sum_bound
      _ = (Real.log (R.J i) + 1 + 3 * Real.log (q i)) / t ^ 20 := by rw [← e]; ring
      _ ≤ _ := by gcongr; nlinarith
  have power_sum_product_bound : ∀ a < 20, t ^ a / t ^ 20 ≤ 1 / t := fun a ha => by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ]
    exact pow_le_pow_right₀ t1 ha
  refine ⟨Real.sqrt_le_sqrt (u.trans (power_sum_product_bound 2 (by norm_num))), ?_⟩
  rw [← Real.sqrt_mul' _ (Real.log_natCast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc _ ≤ t ^ 2 / t ^ 20 * t ^ 2 :=
        mul_le_mul u (lq.trans (by nlinarith)) (Real.log_natCast_nonneg _) (by positivity)
    _ = t ^ 4 / t ^ 20 := by ring
    _ ≤ _ := power_sum_product_bound 4 (by norm_num)

theorem _root_.entropy_decomposition_determinant.measure_minkowski_constructions.ultrafilter_growth_data.sqrt_inv_tendsto_zero_witness_weighted_valuation_2 (R : ultrafilter_growth_data) :
    Tendsto (fun i => √(1 / R.tower_monotonicity_hilbert_irreducibility_nullstellensatz i)) (R.U : Filter ℕ) (𝓝 0) := by
  simpa using ((tendsto_atTop.2 R.eventually_exceeds_constant).const_div_atTop 1).sqrt

theorem witt_congruence_pair.tendsto_evaluation_at_limit {S : mirror_pair_structure R} {w w' : S.proper_valuation_subring} (h : S.witt_congruence_pair w w') {s : ℝ}
    (hs : Tendsto (fun p => normed_smul_metric_space.hermitian_norm (w p) / S.lam p.1) R.density_zero_filter_primes (𝓝 s)) :
    Tendsto (fun p => normed_smul_metric_space.hermitian_norm (w' p) / S.lam p.1) R.density_zero_filter_primes (𝓝 s) := by
  have sub : (fun p => normed_smul_metric_space.hermitian_norm (w' p) - normed_smul_metric_space.hermitian_norm (w p)) =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      simpa [normed_smul_metric_space.hermitian_norm, dist_comm (w p)] using abs_dist_sub_le (w' p) (w p) 0)) h
  simpa [sub_div] using sub.tendsto_div_nhds_zero.add hs
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
