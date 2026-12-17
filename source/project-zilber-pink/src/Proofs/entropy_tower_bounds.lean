module
public import Proofs.discriminant_log_growth

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

theorem bin_entropy_upper_bound_measure_minkowski_constructions_3 {J : ℝ} (left_kernel_of_one_minus_eps : 1 < J) : Real.binEntropy (1 / J) ≤ (Real.log J + 1) / J := by
  have j_squared_eq_neg_one : 0 < J := one_pos.trans left_kernel_of_one_minus_eps
  have hp1 : 1 / J < 1 := (div_lt_one j_squared_eq_neg_one).2 left_kernel_of_one_minus_eps
  have hq : 0 < 1 - 1 / J := sub_pos.2 hp1
  have nonvanishing_log_representation : Real.log (1 - 1 / J)⁻¹ ≤ (1 - 1 / J)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hq)
  have h2 : (1 - 1 / J) * Real.log (1 - 1 / J)⁻¹ ≤ 1 / J := by
    calc (1 - 1 / J) * Real.log (1 - 1 / J)⁻¹ ≤ (1 - 1 / J) * ((1 - 1 / J)⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left nonvanishing_log_representation hq.le
      _ = 1 / J := by rw [mul_sub, mul_inv_cancel₀ hq.ne', mul_one]; ring
  have e : Real.binEntropy (1 / J) = Real.log J / J + (1 - 1 / J) * Real.log (1 - 1 / J)⁻¹ := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def, Real.log_inv, one_div]
    ring
  rw [e, add_div]
  linarith

theorem scaled_inequality_transfer {n k k₁ l e N u L g : ℝ} (hl : 0 < l) (hu : √u ≤ g) (hL : √u * √L ≤ g)
    (h : 2 * (n * k) - 3 / 2 * l * (n * k₁) ≤ √(n * k) * (2 * (e + √(5 * (n * k) - N ^ 2)) + 2 * l * √(Real.log 2)) +
      30 * l * √u * (√(n * k) + l * √L)) :
    (2 * (k / l ^ 2) - 3 / 2 * (k₁ / l)) * n ≤ √(n * (k / l ^ 2)) *
      (2 * √(Real.log 2) + 2 * (e / l + √(5 * (n * (k / l ^ 2)) - (N / l) ^ 2))) +
      30 * (g * √(n * (k / l ^ 2)) + g) := by
  have h_sqrt_rewrite : ∀ x : ℝ, √x = l * √(x / l ^ 2) := fun x => by
    rw [Real.sqrt_div' _ (sq_nonneg l), Real.sqrt_sq hl.le]; field_simp
  rw [h_sqrt_rewrite (n * k), h_sqrt_rewrite (5 * (n * k) - N ^ 2)] at h
  have e₁ : n * k / l ^ 2 = n * (k / l ^ 2) := by ring
  have e₂ : (5 * (n * k) - N ^ 2) / l ^ 2 = 5 * (n * (k / l ^ 2)) - (N / l) ^ 2 := by field_simp
  rw [e₁, e₂] at h
  set s := √(n * (k / l ^ 2))
  set r := √(5 * (n * (k / l ^ 2)) - (N / l) ^ 2)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have linear_le_tower : 0 < l ^ 2 := pow_pos hl 2
  have hg : √u * s + √u * √L ≤ g * s + g := add_le_add (mul_le_mul_of_nonneg_right hu s0) hL
  rw [← mul_le_mul_iff_of_pos_right linear_le_tower]
  calc (2 * (k / l ^ 2) - 3 / 2 * (k₁ / l)) * n * l ^ 2 = 2 * (n * k) - 3 / 2 * l * (n * k₁) := by
        field_simp
    _ ≤ _ := h
    _ = s * (2 * √(Real.log 2) + 2 * (e / l + r)) * l ^ 2 + 30 * l ^ 2 * (√u * s + √u * √L) := by
        field_simp; ring
    _ ≤ s * (2 * √(Real.log 2) + 2 * (e / l + r)) * l ^ 2 + 30 * l ^ 2 * (g * s + g) := by gcongr
    _ = _ := by ring

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
include S in
theorem bound_on_exponential_sum {q : ℕ → ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ c * Real.log (R.J i)) : ∀ᶠ i in (R.U : Filter ℕ),
    √(Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i)) ≤ √(1 / R.trace_norm_weight i) ∧
    √(Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i)) * √(Real.log (q i)) ≤ √(1 / R.trace_norm_weight i) := by
  set K := 21 + 60 * c
  filter_upwards [R.eventually_c_le (2 + K + 20 * c * K), R.eventually_J_power_relation, hq] with i ht left_kernel_of_one_minus_eps h_inv_ge_one
  set t := R.trace_norm_weight i
  have hK : 0 ≤ K := by positivity
  have t1 : 1 ≤ t := by nlinarith
  have t0 : 0 < t := one_pos.trans_le t1
  have hJt : R.J i = t ^ 20 := left_kernel_of_one_minus_eps.1
  have hJ1 : 1 < R.J i := by rw [hJt]; exact one_lt_pow₀ (by nlinarith) (by norm_num)
  have ha : Real.log (R.J i) = 20 * Real.log t := by rw [hJt, Real.log_pow]; norm_num
  have a0 : 0 ≤ Real.log t := Real.log_nonneg t1
  have approx_of_leq_R : Real.log t ≤ t := (Real.log_le_sub_one_of_pos t0).trans (by linarith)
  have Q_nonneg_diagonal : 0 ≤ Real.log (q i) := Real.log_natCast_nonneg _
  have equivariance_data : Real.log (q i) ≤ 20 * c * t := by
    rw [ha] at h_inv_ge_one; nlinarith [mul_le_mul_of_nonneg_left approx_of_leq_R hc]
  set X := Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i)
  have schwarz_form_and_metric_smoothness : 0 ≤ X := by
    have := Real.binEntropy_nonneg (p := 1 / R.J i) (by positivity) ((div_le_one (by linarith)).2 hJ1.le)
    positivity
  have hX : X ≤ K * t / t ^ 20 := by
    have hb := bin_entropy_upper_bound_measure_minkowski_constructions_3 hJ1
    have : X ≤ (Real.log (R.J i) + 1 + 3 * Real.log (q i)) / R.J i := by
      simp only [X]; rw [add_div _ (3 * _)]; ring_nf at hb ⊢; linarith
    refine this.trans ?_
    rw [ha, hJt]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left approx_of_leq_R hc]
  have gamma_def : K ≤ t := by nlinarith
  have h_time_lower_bound : 20 * c * K ≤ t := by nlinarith
  have h_t_le_pow_2 : t ≤ t ^ 17 := le_self_pow₀ t1 (by norm_num)
  have hX' : X ≤ 1 / t := by
    refine hX.trans ?_
    rw [div_le_div_iff₀ (by positivity) t0]
    calc K * t * t ≤ t ^ 17 * t * t := by gcongr; linarith
      _ ≤ 1 * t ^ 20 := by
        rw [one_mul]; calc t ^ 17 * t * t = t ^ 19 := by ring
          _ ≤ t ^ 20 := pow_le_pow_right₀ t1 (by norm_num)
  refine ⟨Real.sqrt_le_sqrt hX', ?_⟩
  rw [← Real.sqrt_mul schwarz_form_and_metric_smoothness]
  refine Real.sqrt_le_sqrt ?_
  calc X * Real.log (q i) ≤ K * t / t ^ 20 * (20 * c * t) := mul_le_mul hX equivariance_data Q_nonneg_diagonal (by positivity)
    _ ≤ 1 / t := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) t0]
      calc K * t * (20 * c * t) * t = (20 * c * K) * t ^ 3 := by ring
        _ ≤ t ^ 17 * t ^ 3 := by gcongr; linarith
        _ = t ^ 20 := by ring
        _ = 1 * t ^ 20 := (one_mul _).symm

theorem _root_.entropy_decomposition_determinant.measure_minkowski_constructions.ultrafilter_growth_data.sqrt_inv_tendsto_zero_witness_weighted_valuation_3 (R : ultrafilter_growth_data) :
    Tendsto (fun i => √(1 / R.trace_norm_weight i)) (R.U : Filter ℕ) (𝓝 0) := by
  have ht : Tendsto R.trace_norm_weight (R.U : Filter ℕ) atTop := tendsto_atTop.2 R.eventually_c_le
  have h := (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero.comp ht)
  simpa only [Function.comp_def, one_div, Real.sqrt_zero] using h

theorem witt_congruence_pair.tendsto_norm_smul_seq {S : mirror_pair_structure R} {w w' : S.bounded_lattice_approximation} (h : S.witt_congruence_pair w w') {s : ℝ}
    (hs : Tendsto (fun p => normed_smul_metric_space.p_adic_norm_formula (w p) / S.lam p.1) R.density_zero_filter_primes (𝓝 s)) :
    Tendsto (fun p => normed_smul_metric_space.p_adic_norm_formula (w' p) / S.lam p.1) R.density_zero_filter_primes (𝓝 s) := by
  have hd : Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.density_zero_filter_primes (𝓝 0) :=
    IsLittleO.tendsto_div_nhds_zero h
  have hdiff : Tendsto (fun p => normed_smul_metric_space.p_adic_norm_formula (w' p) / S.lam p.1 - normed_smul_metric_space.p_adic_norm_formula (w p) / S.lam p.1) R.density_zero_filter_primes (𝓝 0) := by
    refine squeeze_zero_norm (fun p => ?_) hd
    rw [Real.norm_eq_abs, ← sub_div, abs_div,
      abs_of_nonneg (a := (S.lam p.1 : ℝ)) (Nat.cast_nonneg _), dist_comm]
    exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) (Nat.cast_nonneg _)
  simpa using hs.add hdiff
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
