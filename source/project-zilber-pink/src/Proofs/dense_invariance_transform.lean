module
public import Proofs.sieve_truncated_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem dense_data_structure.dense_invariance_under_transform {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W) (hp : 3 ≤ p)
    (complex_structure_sq : entropy_decomposition_determinant.module_map_teichmuller.support_interval p = Set.Ioo 1 (p : ℝ)) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (h_continuous_2 : measurable_bdd_above_on_Ico p (predicate_monotone_in_radius_v2 p γ))
    {e : saturation_set → ZMod p} (he : proper_analytic_action_data e) : D.convolution_decomposition_under_partition (predicate_monotone_in_radius_v2 p γ) e = D.convolution_decomposition_under_partition γ e := by
  refine D.congr h_continuous_2 hγ he ?_
  have h1 : D.m {1} = 0 := by
    rw [D.dense_system_measure_is_canonical hp]
    unfold inverse_measure_on_Ico
    rw [withDensity_apply _ (measurableSet_singleton 1)]
    apply setLIntegral_measure_zero
    rw [Measure.restrict_apply (measurableSet_singleton 1)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have h2 : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := D.measure_properties_quadratic_form_energy_orthogonality_3.2.1
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null ?_ (measure_union_null h1 h2)
  intro μ hμ
  simp only [Set.mem_setOf_eq] at hμ
  by_contra hc
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_compl_iff, not_or, not_not] at hc
  apply hμ
  unfold predicate_monotone_in_radius_v2
  have hm : μ ∈ Set.Ioo 1 (p : ℝ) := ⟨lt_of_le_of_ne hc.2.1 (Ne.symm hc.1), hc.2.2⟩
  rw [complex_structure_sq, Set.indicator_of_mem hm]

end additive_combinatorics_sieve
