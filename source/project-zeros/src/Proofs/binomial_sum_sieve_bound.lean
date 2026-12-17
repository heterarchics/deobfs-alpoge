module
public import Proofs.weighted_sum_construction_3
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.sieve_measure_construction
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

theorem binomial_sum_bound_sieve_measure_construction {p : ℕ} [Fact p.Prime] {n : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ} (hf : truncation_cone_approximation.bounded_support_function p n ϖ f) {r m k : ℕ}
    (main_conjunction_third_group_holds : m + k = r) :
    cone_pairing_sum p n (truncation_cone_approximation.shifted_threshold_coefficient r m k f) (truncation_cone_approximation.shifted_threshold_coefficient r m k f) ≤ ((r : ℝ) + 1) * n * (6 * r) ^ 2 := by
  set s : Set ℝ := Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) with hs
  have hms : MeasurableSet s := measurableSet_Icc
  have hM : entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico p s ≤ ENNReal.ofReal (1 / 3) := by
    unfold entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico
    rw [withDensity_apply _ hms]
    calc ∫⁻ x in s, ENNReal.ofReal x⁻¹ ∂(volume.restrict (Set.Ico (1 : ℝ) p))
        ≤ ∫⁻ _x in s, ENNReal.ofReal (3 * (ϖ : ℝ))⁻¹ ∂(volume.restrict (Set.Ico (1 : ℝ) p)) := by
          apply setLIntegral_mono measurable_const
          intro x hx
          apply ENNReal.ofReal_le_ofReal
          rcases (NNReal.coe_nonneg ϖ).eq_or_lt with h0 | h0
          · have hx0 : x = 0 := by
              rw [hs, ← h0] at hx
              linarith [hx.1, hx.2]
            rw [hx0, ← h0]
            simp
          · exact inv_anti₀ (by positivity) hx.1
      _ = ENNReal.ofReal (3 * (ϖ : ℝ))⁻¹ * (volume.restrict (Set.Ico (1 : ℝ) p)) s := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (3 * (ϖ : ℝ))⁻¹ * volume s := by
          gcongr
          exact Measure.restrict_le_self
      _ ≤ ENNReal.ofReal (1 / 3) := by
          rw [hs, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rcases (NNReal.coe_nonneg ϖ).eq_or_lt with h0 | h0
          · rw [← h0]
            norm_num
          · have e : (3 * (ϖ : ℝ))⁻¹ * (4 * ϖ - 3 * ϖ) = 1 / 3 := by
              field_simp
              ring
            rw [e]
  have hfin : entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico p s < ⊤ := lt_of_le_of_lt hM ENNReal.ofReal_lt_top
  have finrank_eq_2 : (entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico p s).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (hM.trans (ENNReal.ofReal_le_ofReal (by norm_num)))
  have complex_sign_to_zmod2 : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ),
      ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (truncation_cone_approximation.shifted_threshold_coefficient r m k f i j) μ : ℝ≥0) : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (truncation_cone_approximation.shifted_threshold_coefficient r m k f i j) μ : ℝ≥0) ≤
        s.indicator (fun _ => (6 * (r : ℝ)) ^ 2) μ := by
    intro i j μ
    have h1 : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (truncation_cone_approximation.shifted_threshold_coefficient r m k f i j) μ ≤ truncation_cone_approximation.shifted_threshold_coefficient r m k f i j μ := Set.indicator_le_self _ _ μ
    have h0 : (0 : ℝ) ≤ (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (truncation_cone_approximation.shifted_threshold_coefficient r m k f i j) μ : ℝ≥0) := NNReal.coe_nonneg _
    by_cases hμ : μ ∈ s
    · rw [Set.indicator_of_mem hμ]
      have h2 : truncation_cone_approximation.shifted_threshold_coefficient r m k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
        simp only [truncation_cone_approximation.shifted_threshold_coefficient]
        split_ifs
        · exact Nat.cast_le.mpr (by omega)
        · exact zero_le
      have h3 : ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (truncation_cone_approximation.shifted_threshold_coefficient r m k f i j) μ : ℝ≥0) : ℝ) ≤ 6 * r := by
        have h4 := h1.trans h2
        exact_mod_cast h4
      nlinarith
    · rw [Set.indicator_of_notMem hμ]
      have h2 : truncation_cone_approximation.shifted_threshold_coefficient r m k f i j μ = 0 := by
        simp only [truncation_cone_approximation.shifted_threshold_coefficient]
        rw [if_neg]
        intro hij
        exact hμ (by
          by_contra h
          have := hf.support_outside_range μ h
          omega)
      have h5 : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (truncation_cone_approximation.shifted_threshold_coefficient r m k f i j) μ = 0 := le_antisymm (h2 ▸ h1) zero_le
      rw [h5]
      simp
  have h_inner_product_map : ∀ (i : Fin (m + 1)) (j : ℕ),
      entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (truncation_cone_approximation.shifted_threshold_coefficient r m k f i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (truncation_cone_approximation.shifted_threshold_coefficient r m k f i j)) ≤ (6 * (r : ℝ)) ^ 2 := by
    intro i j
    unfold entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller
    have hint : Integrable (s.indicator fun _ => (6 * (r : ℝ)) ^ 2) (entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico p) :=
      IntegrableOn.integrable_indicator (by
        haveI : IsFiniteMeasure ((entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico p).restrict s) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
        exact integrable_const _) hms
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) hint
      (Filter.Eventually.of_forall (complex_sign_to_zmod2 i j))).trans ?_
    rw [integral_indicator_const _ hms, smul_eq_mul]
    have hr : (0 : ℝ) ≤ (6 * (r : ℝ)) ^ 2 := by positivity
    calc (entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico p).real s * (6 * (r : ℝ)) ^ 2 ≤ 1 * (6 * (r : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right finrank_eq_2 hr
      _ = (6 * (r : ℝ)) ^ 2 := one_mul _
  have hsum : cone_pairing_sum p n (truncation_cone_approximation.shifted_threshold_coefficient r m k f) (truncation_cone_approximation.shifted_threshold_coefficient r m k f) ≤
      ∑ _i : Fin (m + 1), ∑ _j ∈ Finset.range n, (6 * (r : ℝ)) ^ 2 := by
    unfold cone_pairing_sum additive_combinatorics_sieve.Cone.cross_sum_p_adic
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h_inner_product_map i j
  refine hsum.trans ?_
  simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_m_le_n_3 : (m : ℝ) ≤ r := by exact_mod_cast (by omega : m ≤ r)
  have transition_matrix_existence : (0 : ℝ) ≤ (n : ℝ) * (6 * r) ^ 2 := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) + 1 ≤ r + 1) transition_matrix_existence]

end spectral_character_approximation.normalization_structure.sieve_measure_construction
