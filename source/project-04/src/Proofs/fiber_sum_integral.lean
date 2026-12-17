import Proofs.compact_discriminant_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.change_of_variables_fiber_integral_2
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

open punctured_disk_root_topology

variable {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r ρ : ℝ}

omit [TopologicalSpace X] in
theorem fiber_sum_integral_formula (C : structure_with_polynomial_data X 1) (g : X → ℝ≥0∞) :
    C.top_val g = ∫⁻ z : ℂ, ∑' x : C.fiber_of_p (fun _ => z), g x := by
  have h := (volume_preserving_funUnique (Fin 1) ℂ).symm _
  exact (h.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).symm.measurableEmbedding _).symm

theorem fiber_sum_complement_finite (sh : covering_basic_properties) (hC : C.valid_branch_chart) (hρ : 0 < ρ) {g : X → ℝ≥0}
    (hg : ContinuousOn g C.Ω) : ∫⁻ z in (complement_of_roots_and_ball_union C.Δ ρ)ᶜ, ∑' x : C.fiber_of_p (fun _ => z), (g x : ℝ≥0∞) < ⊤ := by
  obtain ⟨c, hc⟩ := continuous_function_bounded_on_compact sh hC (complement_set_complement_is_compact C.Δ ρ)
    (fun z hz => non_root_outside_set hρ hz) (NNReal.continuous_coe.comp_continuousOn hg)
  refine lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => (C.max_fiber_cardinality : ℝ≥0∞) * ENNReal.ofReal c)
    (complement_set_is_open C.Δ ρ).measurableSet.compl fun z hz => ?_) ?_
  · obtain ⟨t, ht, τ, -, -, hτ⟩ := local_bijection_near_nonzero_discriminant sh hC (non_root_outside_set hρ hz)
    have hb := hτ _ (mem_ball_self ht)
    rw [tsum_bijection_reindex_ennreal hb fun x => (g x : ℝ≥0∞)]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal c) fun i _ => ?_).trans (by simp)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hc z hz _ (hb.mapsTo (mem_univ i))))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)
      (complement_set_complement_is_compact C.Δ ρ).measure_lt_top

theorem fiber_sum_indicator_decomposition (h : C.chart_parametrization_condition β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (g : X → ℝ≥0∞) (z : ℂ) :
    (complement_of_roots_and_ball_union C.Δ ρ).indicator (fun z => ∑' x : C.fiber_of_p (fun _ => z), g x) z =
      ∑ i, ∑' s : ↥(punctured_disk (e i) ρ ∩ branch_map (β i) (e i) ⁻¹' {z}), g (σ i s) := by
  by_cases hz : z ∈ complement_of_roots_and_ball_union C.Δ ρ
  · have hb := bijection_on_fiber_product h hρ hρr hz
    rw [indicator_of_mem hz, ← (hb.equiv _).tsum_eq fun x => g x,
      ← tsum_fintype (L := SummationFilter.unconditional _), ← ENNReal.tsum_sigma]
    exact (Equiv.subtypeProdEquivSigmaSubtype fun i s => s ∈ punctured_disk (e i) ρ ∩ branch_map (β i) (e i) ⁻¹' {z}).tsum_eq
      fun w => g (σ w.1 w.2)
  · rw [indicator_of_notMem hz]
    refine (Finset.sum_eq_zero fun i _ => ENNReal.tsum_eq_zero.2 fun s => absurd ?_ hz).symm
    rw [← mem_singleton_iff.1 (mem_preimage.1 s.2.2)]
    exact (membership_equivalence_in_sets h hρ hρr i (punctured_disk_monotone_in_radius _ hρr s.2.1)).2 s.2.1

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.change_of_variables_fiber_integral_2
