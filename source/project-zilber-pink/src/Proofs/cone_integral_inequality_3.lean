module
public import Proofs.cone_partition_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem cone_sum_integral_inequality (hW : prime_interval_and_condition_prop) (hA : decreasing_truncated_sequence_prop n A) (hC : decreasing_truncated_sequence_prop n C)
    (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : good_partition_def p δ' f U) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (infimum_ratio_def n U A C q.1 q.2 : ℝ) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (U q.2)) (indicator_nnreal_module_map_teichmuller (U q.2)) ≤
      ∑ m ∈ Finset.range n, ∫ μ in support_interval p, ((A m μ : ℝ) - C m μ) * μ ∂inverse_measure_on_Ico p := by
  have : IsFiniteMeasure (inverse_measure_on_Ico p) := by
    constructor
    unfold inverse_measure_on_Ico
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
          setLIntegral_mono' measurableSet_Ico fun a ha => ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
      _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
      _ < ⊤ := by simp [Real.volume_Ico]
  obtain ⟨h_chi_mul_2, pairwise_disjoint_x, hUc, b_in_k0, -⟩ := hU
  have hUI : ∀ i, U i ⊆ support_interval p := fun i => hUc ▸ Set.subset_iUnion U i
  have u_pos_at_places : ∀ i, ∃ M : ℝ, ∀ μ ∈ U i, 0 < μ ∧ μ ≤ M := by
    intro i
    obtain ⟨lo, hlo, hsub⟩ := b_in_k0 i
    exact ⟨(1 + δ') * lo, fun μ hμ => ⟨lt_of_lt_of_le hlo (hsub hμ).1, (hsub hμ).2⟩⟩
  obtain ⟨h_key_result_3, ⟨integral_element_in_integral_closure_valuation_integral_closure_convergence, hBA⟩, -, -⟩ := hA
  obtain ⟨index_membership_2, ⟨theta_functoriality, hBC⟩, -, -⟩ := hC
  have hgi : ∀ m i, IntegrableOn (fun μ => ((A m μ : ℝ) - C m μ) * μ) (U i) (inverse_measure_on_Ico p) := by
    intro m i
    obtain ⟨M, hM⟩ := u_pos_at_places i
    refine (integrable_const (((integral_element_in_integral_closure_valuation_integral_closure_convergence : ℝ) + theta_functoriality) * M)).mono'
      (((h_key_result_3 m).coe_nnreal_real.sub (index_membership_2 m).coe_nnreal_real).mul measurable_id).aestronglyMeasurable
      (ae_restrict_of_forall_mem (h_chi_mul_2 i) fun μ hμ => ?_)
    obtain ⟨hμ0, h_scale_nonzero⟩ := hM μ hμ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hμ0]
    have h1 : |(A m μ : ℝ) - C m μ| ≤ (integral_element_in_integral_closure_valuation_integral_closure_convergence : ℝ) + theta_functoriality := by
      rw [abs_le]
      have a1 : (A m μ : ℝ) ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence := NNReal.coe_le_coe.2 (hBA m μ)
      have a2 : (C m μ : ℝ) ≤ theta_functoriality := NNReal.coe_le_coe.2 (hBC m μ)
      have a3 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have a_le_t_minus_invR_times_J_with_Q : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      constructor <;> linarith
    exact mul_le_mul h1 h_scale_nonzero hμ0.le (by positivity)
  have h_finite_set_3 : ∀ m ∈ Finset.range n, ∀ i, (infimum_ratio_def n U A C m i : ℝ) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (U i)) (indicator_nnreal_module_map_teichmuller (U i)) ≤
      ∫ μ in U i, ((A m μ : ℝ) - C m μ) * μ ∂inverse_measure_on_Ico p := by
    intro m hm i
    rw [Finset.mem_range] at hm
    unfold inner_product_module_map_teichmuller
    rw [← integral_const_mul, ← integral_indicator (h_chi_mul_2 i)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) ?_
      (Filter.Eventually.of_forall fun μ => ?_)
    · rw [integrable_indicator_iff (h_chi_mul_2 i)]
      exact hgi m i
    · by_cases hμ : μ ∈ U i
      · have hpos := ((u_pos_at_places i).choose_spec μ hμ).1
        rw [Set.indicator_of_mem hμ]
        simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ, Real.coe_toNNReal _ hpos.le]
        have h2 : (infimum_ratio_def n U A C m i : ℝ) * μ ≤ (A m μ : ℝ) - C m μ := by
          have h1 := NNReal.coe_le_coe.2 (lower_bound_A_minus_C (A := A) (C := C) hm hμ hpos)
          rwa [NNReal.coe_mul, Real.coe_toNNReal _ hpos.le, NNReal.coe_sub (hAC m μ (hUI i hμ)).1] at h1
        calc (infimum_ratio_def n U A C m i : ℝ) * (μ * μ) = (infimum_ratio_def n U A C m i : ℝ) * μ * μ := by ring
          _ ≤ ((A m μ : ℝ) - C m μ) * μ := mul_le_mul_of_nonneg_right h2 hpos.le
      · rw [Set.indicator_of_notMem hμ]
        simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hμ]
  calc ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (infimum_ratio_def n U A C q.1 q.2 : ℝ) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (U q.2)) (indicator_nnreal_module_map_teichmuller (U q.2))
      ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), ∫ μ in U q.2, ((A q.1 μ : ℝ) - C q.1 μ) * μ ∂inverse_measure_on_Ico p :=
        Finset.sum_le_sum fun q hq => h_finite_set_3 q.1 (Finset.mem_product.1 hq).1 q.2
    _ = ∑ m ∈ Finset.range n, ∑ i, ∫ μ in U i, ((A m μ : ℝ) - C m μ) * μ ∂inverse_measure_on_Ico p := Finset.sum_product _ _ _
    _ = ∑ m ∈ Finset.range n, ∫ μ in support_interval p, ((A m μ : ℝ) - C m μ) * μ ∂inverse_measure_on_Ico p := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← integral_iUnion_fintype h_chi_mul_2 pairwise_disjoint_x fun i => hgi m i, hUc]

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
