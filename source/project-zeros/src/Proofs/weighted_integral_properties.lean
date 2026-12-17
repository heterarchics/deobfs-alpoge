module

public import Proofs.zmod_sieve_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.weighted_integral_sum_algebra

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem midpoint_squared_distance_bound {Z : Type*} [MetricSpace Z] [normed_smul_metric_space Z] [katet_metric_space Z] {u v z : Z} {A B C η δ : ℝ}
    (hu : norm_from_origin u ^ 2 ≤ A + η) (boolean_component_weight : norm_from_origin v ^ 2 ≤ B + η) (hz : norm_from_origin z ^ 2 ≤ A + 2 * C + B + η)
    (huv : inner_product_form u v ≤ C + δ) (hzu : A + C - δ ≤ inner_product_form z u) (evaluation_degree_bound_weighted_homogeneity_evaluation_integral : C + B - δ ≤ inner_product_form z v) :
    dist (u ⊞₂ v) z ^ 2 ≤ 3 * η + 6 * δ := by
  have h1 := dist_sq_expansion_normed_cone_structure (u ⊞₂ v) z
  have h2 := norm_sq_expansion u v
  have h3 := additive_pairing z u v
  rw [inner_symm_normed_cone_structure (u ⊞₂ v) z] at h1
  rw [h1, h2]
  linarith

theorem symmetric_in_b (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : weighted_integral_sum_additive_combinatorics_sieve n a b = weighted_integral_sum_additive_combinatorics_sieve n b a := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem integrability_a_b_over_mu {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m)) (hb : ∀ m, Measurable (b m))
    (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1) (hb1 : ∀ m μ, b m μ ≤ 1) {lo : ℝ} (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (m : ℕ) : Integrable (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi 0)) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) lo).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) lo) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine hg.mono' ?_ ?_
  · exact ((((ha m).coe_nnreal_real).mul ((hb m).coe_nnreal_real)).div measurable_id).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := hμ
    have hnn : 0 ≤ (a m μ : ℝ) * b m μ / μ := div_nonneg (mul_nonneg (a m μ).2 (b m μ).2) hμ0.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases h : a m μ = 0
    · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
      exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
    · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) lo from hs m μ h)]
      have h_submodule_base_ge_one : (a m μ : ℝ) ≤ 1 := by exact_mod_cast imaginary_part_inequality m μ
      have h_eq_6 : (b m μ : ℝ) ≤ 1 := by exact_mod_cast hb1 m μ
      rw [div_eq_mul_inv]
      calc (a m μ : ℝ) * b m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
            gcongr
        _ = μ⁻¹ := by ring

theorem additive_in_third_arg (n : ℕ) (a b c : ℕ → ℝ → ℝ≥0)
    (hb : ∀ m, Integrable (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi 0)))
    (hc : ∀ m, Integrable (fun μ : ℝ => (a m μ : ℝ) * c m μ / μ) (volume.restrict (Set.Ioi 0))) :
    weighted_integral_sum_additive_combinatorics_sieve n a (b + c) = weighted_integral_sum_additive_combinatorics_sieve n a b + weighted_integral_sum_additive_combinatorics_sieve n a c := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_add (hb m) (hc m)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

end spectral_character_approximation.zmod_equidistribution_main.weighted_integral_sum_algebra
