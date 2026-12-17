import Proofs.nonvanishing_and_lintegral_shift

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.zero_set_measure_zero
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

private theorem zero_set_measure_zero_on_ball {η : ℂ → ℂ} {R : ℝ} (hη : DifferentiableOn ℂ η (ball 0 R)) {t₀ : ℂ}
    (h₀ : t₀ ∈ ball (0 : ℂ) R) (kernel_nonzero : η t₀ ≠ 0) : volume {t ∈ ball (0 : ℂ) R | η t = 0} = 0 := by
  refine measure_null_of_locally_null _ fun t ht => ⟨{t}, ?_, measure_singleton t⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_nhdsWithin_iff.1 (nonvanishing_eventually_near_nonzero hη h₀ kernel_nonzero ht.1)), self_mem_nhdsWithin] with s hs hs'
  by_contra h
  exact hs h hs'.2

theorem zero_set_measure_zero_open {n : ℕ} {O : Set (complex_vector_main_multivariable_approximation n)} {h : complex_vector_main_multivariable_approximation n → ℂ} (hO : IsOpen O)
    (hh : DifferentiableOn ℂ h O) (kernel_nonzero : ∀ ξ ∈ O, ∃ᶠ z in 𝓝 ξ, h z ≠ 0) : volume {ξ ∈ O | h ξ = 0} = 0 := by
  have morphism_evaluation_at_points : MeasurableSet {ξ ∈ O | h ξ = 0} := by
    have ho : IsOpen (O ∩ h ⁻¹' {0}ᶜ) := hh.continuousOn.isOpen_inter_preimage hO isOpen_compl_singleton
    convert hO.measurableSet.diff ho.measurableSet using 1
    ext z
    simp +contextual
  refine measure_null_of_locally_null _ fun ξ hξ => ?_
  obtain ⟨v, ρ, hρ, fatou_component⟩ := local_nonvanishing_ball_extension hO hh hξ.1 (kernel_nonzero ξ hξ.1)
  set S := {ξ ∈ O | h ξ = 0} ∩ ball ξ (ρ / 2)
  refine ⟨S, inter_mem_nhdsWithin _ (ball_mem_nhds _ (half_pos hρ)), ?_⟩
  have hS : MeasurableSet S := morphism_evaluation_at_points.inter measurableSet_ball
  set δ := min 1 (ρ / 2 / (‖v‖ + 1))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have key := lintegral_translation_invariance (measurable_one.indicator hS) v (ball 0 δ)
  have opaque_X_property_from_group_data : ∀ z, ∫⁻ t in ball (0 : ℂ) δ, S.indicator (1 : complex_vector_main_multivariable_approximation n → ℝ≥0∞) (z + t • v) = 0 := by
    intro z
    rw [← nonpos_iff_eq_zero, ← lintegral_zero (μ := volume.restrict (ball (0 : ℂ) δ))]
    refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2 ?_)
    by_cases hz : z ∈ closedBall ξ ρ
    · have hd : DifferentiableOn ℂ (fun t : ℂ => h (z + t • v)) (ball 0 2) :=
        hh.comp (by fun_prop) fun t ht => (fatou_component z hz).1 t ht
      have h0 := zero_set_measure_zero_on_ball hd (t₀ := 1) (by simp) ((fatou_component z hz).2 1 (by simp))
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with t ht h_delta_le_t
      refine (indicator_of_notMem (fun hm => ht ⟨?_, hm.1.2⟩) _).le
      exact ball_subset_ball ((min_le_left _ _).trans one_le_two) h_delta_le_t
    · refine Eventually.of_forall fun t ht => (indicator_of_notMem (fun hm => hz ?_) _).le
      have h1 : ‖t‖ * (‖v‖ + 1) ≤ ρ / 2 :=
        (le_div_iff₀ (by positivity)).1 ((mem_ball_zero_iff.1 ht).le.trans (min_le_right _ _))
      have h2 : dist z (z + t • v) ≤ ρ / 2 := by
        rw [dist_self_add_right, norm_smul]
        nlinarith [norm_nonneg t]
      have h3 := mem_ball.1 hm.2
      rw [mem_closedBall]
      linarith [dist_triangle z (z + t • v) ξ]
  simp only [opaque_X_property_from_group_data, lintegral_zero, lintegral_indicator_one hS] at key
  exact (mul_eq_zero.1 key.symm).resolve_left (measure_ball_pos _ _ hδ).ne'

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.zero_set_measure_zero
