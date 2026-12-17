import Proofs.viscosity_solution_equiv
import Proofs.mollified_kernel_props
import Proofs.harmonic_mean_value_property
import Proofs.mollified_indicator_integrable


noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework_2.main_multivariable_approximation

variable {n : ℕ}

open mollified_kernel harmonic_function_properties mollified_indicator_integrability

private theorem closed_ball_extension_in_open_set {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {y : complex_vector_main_multivariable_approximation n} {r : ℝ} (hr : 0 ≤ r)
    (hy : closedBall y r ⊆ Ω) : ∃ δ > 0, closedBall y (r + δ) ⊆ Ω := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall y r).exists_cthickening_subset_open sym_implies hy
  exact ⟨δ, hδ, by rwa [cthickening_closedBall hδ.le hr, add_comm] at hsub⟩

private theorem mollifier_double_convolution {ρ : complex_vector_main_multivariable_approximation n → ℝ} (hρ : mollifier_structure_spectral_sl2_analytic ρ) (local_smoothness : laplace_transform_lipschitz)
    {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {u : complex_vector_main_multivariable_approximation n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h_weighted_integral_zero : ∀ θ, compact_support_test_function Ω θ → ∀ j, ∫ y in Ω, u y * complex_holomorphic_derivative θ y (pigeonhole_large_coordinate j) = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {y : complex_vector_main_multivariable_approximation n} (hy : closedBall y (s + t) ⊆ Ω) :
    mollified_function_mollified_kernel ρ s (Ω.indicator u) y =
      ∫ x, (∫ z, mollified_kernel_2 ρ t y z * mollified_kernel_2 ρ s z x) • Ω.indicator u x := by
  obtain ⟨δ, hδ, h_cthickening_subset_2⟩ := closed_ball_extension_in_open_set sym_implies (by positivity) hy
  set interior_set : Set (complex_vector_main_multivariable_approximation n) := {z | ∃ ε > 0, closedBall z (s + ε) ⊆ Ω} with h_set_def_3
  have pow_pos_hm : IsOpen interior_set := by
    rw [Metric.isOpen_iff]
    rintro z ⟨ε, hε, hz⟩
    refine ⟨ε / 2, half_pos hε, fun w hw => ⟨ε / 2, half_pos hε, ?_⟩⟩
    refine (closedBall_subset_closedBall' ?_).trans hz
    rw [mem_ball] at hw
    linarith
  have hdiff : DifferentiableOn ℂ (mollified_function_mollified_kernel ρ s (Ω.indicator u)) interior_set := by
    rintro z ⟨ε, hε, hz⟩
    exact (mollified_indicator_complex_differentiable hρ sym_implies hu h_weighted_integral_zero hs
      ((closedBall_subset_closedBall (by linarith)).trans hz)).differentiableWithinAt
  have hball : closedBall y t ⊆ interior_set := by
    intro z hz
    refine ⟨δ, hδ, (closedBall_subset_closedBall' ?_).trans h_cthickening_subset_2⟩
    rw [mem_closedBall] at hz
    linarith
  have alg_hom_result := mean_value_property_harmonic local_smoothness hρ pow_pos_hm hdiff ht hball
  rw [← mollified_integral_change_of_vars ht] at alg_hom_result
  rw [← alg_hom_result]
  have hsupp : Function.support (mollified_kernel_2 ρ t y) ⊆ closedBall y t := by
    intro x hx
    by_contra hx'
    rw [mem_closedBall, not_le] at hx'
    exact hx (mollified_kernel_compact_support hρ ht hx'.le)
  have h_support_subset_7 : tsupport (mollified_kernel_2 ρ t y) ⊆ closedBall y t :=
    closure_minimal hsupp isClosed_closedBall
  refine fubini_mollified_indicator hρ sym_implies hu hs
    ((mollified_kernel_continuous hρ t).comp (continuous_const.prodMk continuous_id))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y t) hsupp) ?_
  refine (cthickening_subset_of_subset s h_support_subset_7).trans ?_
  rw [cthickening_closedBall hs.le ht.le]
  simpa [add_comm] using hy

private theorem mollifier_scale_invariance {ρ : complex_vector_main_multivariable_approximation n → ℝ} (hρ : mollifier_structure_spectral_sl2_analytic ρ) (local_smoothness : laplace_transform_lipschitz) {Ω : Set (complex_vector_main_multivariable_approximation n)}
    (sym_implies : IsOpen Ω) {u : complex_vector_main_multivariable_approximation n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h_weighted_integral_zero : ∀ θ, compact_support_test_function Ω θ → ∀ j, ∫ y in Ω, u y * complex_holomorphic_derivative θ y (pigeonhole_large_coordinate j) = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {y : complex_vector_main_multivariable_approximation n} (hy : closedBall y (s + t) ⊆ Ω) :
    mollified_function_mollified_kernel ρ s (Ω.indicator u) y = mollified_function_mollified_kernel ρ t (Ω.indicator u) y := by
  rw [mollifier_double_convolution hρ local_smoothness sym_implies hu h_weighted_integral_zero hs ht hy,
    mollifier_double_convolution hρ local_smoothness sym_implies hu h_weighted_integral_zero ht hs (by rwa [add_comm])]
  simp_rw [mollified_kernel_commutativity (ρ := ρ) s t]

private theorem mollifier_limit_identity {ρ : complex_vector_main_multivariable_approximation n → ℝ} (hρ : mollifier_structure_spectral_sl2_analytic ρ) {ψ : complex_vector_main_multivariable_approximation n → ℝ} (hψ : Continuous ψ)
    {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) (x : complex_vector_main_multivariable_approximation n) :
    Tendsto (fun s : ℝ => ∫ ζ, ρ ζ * ψ (x + s • ζ)) (𝓝[>] 0) (𝓝 (ψ x)) := by
  have h_teichmuller_mem : Continuous ρ := hρ.1.continuous
  have h_roots_4 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; exact one_ne_zero)
  have hlim : Tendsto (fun s : ℝ => ∫ ζ, ρ ζ * ψ (x + s • ζ)) (𝓝 0) (𝓝 (∫ ζ, ρ ζ * ψ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ζ => ρ ζ * M) ?_ ?_ (h_roots_4.mul_const M) ?_
    · exact Eventually.of_forall fun s => Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun s => Eventually.of_forall fun ζ => ?_
      rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
      exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
    · refine Eventually.of_forall fun ζ => ?_
      have : Continuous fun s : ℝ => ρ ζ * ψ (x + s • ζ) :=
        continuous_const.mul (hψ.comp (continuous_const.add (continuous_id.smul continuous_const)))
      simpa using this.tendsto 0
  rw [integral_mul_const, hρ.2.2.2.1, one_mul] at hlim
  exact tendsto_nhdsWithin_of_tendsto_nhds hlim

private theorem mollifier_weak_convergence {ρ : complex_vector_main_multivariable_approximation n → ℝ} (hρ : mollifier_structure_spectral_sl2_analytic ρ) {Ω : Set (complex_vector_main_multivariable_approximation n)}
    (sym_implies : IsOpen Ω) {u : complex_vector_main_multivariable_approximation n → ℂ} (hu : LocallyIntegrableOn u Ω) {ψ : complex_vector_main_multivariable_approximation n → ℝ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (h_support_subset_11 : tsupport ψ ⊆ Ω) :
    Tendsto (fun s => ∫ z, ψ z • mollified_function_mollified_kernel ρ s (Ω.indicator u) z) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x • Ω.indicator u x)) := by
  obtain ⟨δ, hδ, h_cthickening_subset_2⟩ := hψs.isCompact.exists_cthickening_subset_open sym_implies h_support_subset_11
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψs
  have h_teichmuller_mem : Continuous ρ := hρ.1.continuous
  have h_roots_4 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; exact one_ne_zero)
  set C := cthickening δ (tsupport ψ) with hC
  have h_divisibility_4 : IsCompact C := hψs.isCompact.cthickening
  set integral_lift : ℝ → complex_vector_main_multivariable_approximation n → ℝ := fun s x => ∫ ζ, ρ ζ * ψ (x + s • ζ) with h_integral_def
  have hconv : ∀ s, 0 < s → ∀ x, ∫ z, ψ z * mollified_kernel_2 ρ s z x = integral_lift s x := by
    intro s hs x
    simp_rw [mollified_kernel_symm hρ s _ x, mul_comm (ψ _), ← smul_eq_mul]
    exact mollified_integral_change_of_vars hs ψ x
  have hbound : ∀ s, 0 < s → s < δ → ∀ x, ‖integral_lift s x‖ ≤ C.indicator (fun _ => M) x := by
    intro s hs hsδ x
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      calc ‖integral_lift s x‖ ≤ ∫ ζ, ‖ρ ζ * ψ (x + s • ζ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ ζ, ρ ζ * M := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (h_roots_4.mul_const M)
            (Eventually.of_forall fun ζ => ?_)
          simp only
          rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
          exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
        _ = M := by rw [integral_mul_const, hρ.2.2.2.1, one_mul]
    · rw [indicator_of_notMem hx, norm_le_zero_iff]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ζ => ?_)
      by_cases hζ : ρ ζ = 0
      · simp [hζ]
      have h_transitive : ζ ∈ ball (0 : complex_vector_main_multivariable_approximation n) 1 := hρ.2.2.1 (subset_tsupport _ hζ)
      have hnot : x + s • ζ ∉ tsupport ψ := by
        intro hmem
        apply hx
        refine mem_cthickening_of_dist_le x (x + s • ζ) δ _ hmem ?_
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
        rw [mem_ball_zero_iff] at h_transitive
        nlinarith [norm_nonneg ζ]
      simp [image_eq_zero_of_notMem_tsupport hnot]
  have h_continuous_17 : ∀ s, Continuous (integral_lift s) := by
    intro s
    refine continuous_of_dominated (bound := fun ζ => ρ ζ * M) (fun x => ?_) (fun x => ?_)
      (h_roots_4.mul_const M) (Eventually.of_forall fun ζ => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun ζ => ?_
      rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
      exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
    · exact continuous_const.mul (hψ.comp (continuous_id.add continuous_const))
  have h_cont_diff_9 : IntegrableOn (Ω.indicator u) C :=
    (hu.integrableOn_compact_subset h_cthickening_subset_2 h_divisibility_4).indicator sym_implies.measurableSet
  have hlim : Tendsto (fun s => ∫ x, integral_lift s x • Ω.indicator u x) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x • Ω.indicator u x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (C.indicator fun x => M * ‖Ω.indicator u x‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun s => ((h_continuous_17 s).aestronglyMeasurable).smul
        ((aestronglyMeasurable_indicator_iff sym_implies.measurableSet).2 hu.aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      refine Eventually.of_forall fun x => ?_
      rw [norm_smul]
      have := hbound s hs.1 hs.2 x
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx] at this ⊢
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      · rw [indicator_of_notMem hx] at this ⊢
        have h0 : ‖integral_lift s x‖ = 0 := le_antisymm this (norm_nonneg _)
        simp [h0]
    · exact (integrable_indicator_iff h_divisibility_4.measurableSet).2 (h_cont_diff_9.norm.const_mul M)
    · exact Eventually.of_forall fun x =>
        (mollifier_limit_identity hρ hψ hM x).smul_const (Ω.indicator u x)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  rw [fubini_mollified_indicator hρ sym_implies hu hs.1 hψ hψs
    ((cthickening_mono hs.2.le _).trans h_cthickening_subset_2)]
  simp_rw [hconv s hs.1]

theorem main_prop_implication_chain_a : implication_chain_a_main_multivariable_approximation := by
  intro _ local_smoothness n Ω u sym_implies hu h_weighted_integral_zero
  obtain ⟨ρ, hρ⟩ := (local_smoothness n).1
  set T := fun s => mollified_function_mollified_kernel ρ s (Ω.indicator u) with hT
  have hr : ∀ y, ∃ r : ℝ, y ∈ Ω → 0 < r ∧ closedBall y r ⊆ Ω := by
    intro y
    by_cases hy : y ∈ Ω
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 sym_implies y hy
      exact ⟨ε / 2, fun _ => ⟨half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hb⟩⟩
    · exact ⟨1, fun h => absurd h hy⟩
  choose r hr using hr
  set h : complex_vector_main_multivariable_approximation n → ℂ := fun y => T (r y / 2) y with hh
  have key : ∀ y ∈ Ω, ∀ s, 0 < s → closedBall y (2 * s) ⊆ Ω → h y = T s y := by
    intro y hy s hs hsub
    obtain ⟨hr0, computable_bound_existence_established⟩ := hr y hy
    have hm : 0 < min (r y / 2) s := lt_min (half_pos hr0) hs
    have e1 : T (r y / 2) y = T (min (r y / 2) s) y :=
      mollifier_scale_invariance hρ local_smoothness sym_implies hu h_weighted_integral_zero (half_pos hr0) hm
        ((closedBall_subset_closedBall (by linarith [min_le_left (r y / 2) s])).trans computable_bound_existence_established)
    have e2 : T s y = T (min (r y / 2) s) y :=
      mollifier_scale_invariance hρ local_smoothness sym_implies hu h_weighted_integral_zero hs hm
        ((closedBall_subset_closedBall (by linarith [min_le_right (r y / 2) s])).trans hsub)
    simp only [hh]
    rw [e1, e2]
  have hdiff : DifferentiableOn ℂ h Ω := by
    intro residual_vector hy0
    obtain ⟨hr0, computable_bound_existence_established⟩ := hr residual_vector hy0
    have aeval_homogeneous_scaling_independence_valuation : T (r residual_vector / 4) =ᶠ[𝓝 residual_vector] h := by
      filter_upwards [ball_mem_nhds residual_vector (by positivity : 0 < r residual_vector / 4)] with y hy
      have hsub : closedBall y (2 * (r residual_vector / 4)) ⊆ Ω := by
        refine (closedBall_subset_closedBall' ?_).trans computable_bound_existence_established
        rw [mem_ball] at hy
        linarith
      exact (key y (computable_bound_existence_established (ball_subset_closedBall (ball_subset_ball (by linarith) hy)))
        _ (by positivity) hsub).symm
    exact ((mollified_indicator_complex_differentiable hρ sym_implies hu h_weighted_integral_zero (by positivity)
      ((closedBall_subset_closedBall (by linarith)).trans computable_bound_existence_established)).congr_of_eventuallyEq aeval_homogeneous_scaling_independence_valuation.symm).differentiableWithinAt
  refine ⟨h, hdiff, ?_⟩
  have hloc : LocallyIntegrableOn (fun x => u x - h x) Ω :=
    hu.sub (hdiff.continuousOn.locallyIntegrableOn sym_implies.measurableSet)
  have hz := sym_implies.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · rw [EventuallyEq, ae_restrict_iff' sym_implies.measurableSet]
    filter_upwards [hz] with x hx h_sub_eq
    exact sub_eq_zero.1 (hx h_sub_eq)
  intro ψ hψ hψs h_support_subset_11
  obtain ⟨δ, hδ, h_cthickening_subset_2⟩ := hψs.isCompact.exists_cthickening_subset_open sym_implies h_support_subset_11
  have hK : IsCompact (tsupport ψ) := hψs
  have h_period_pair_eq_2 : Integrable fun x => ψ x • u x := by
    have := (hu.integrableOn_compact_subset h_support_subset_11 hK).continuousOn_smul hψ.continuous.continuousOn hK
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
    intro x hx
    exact subset_tsupport _ (left_ne_zero_of_smul hx)
  have h_psi_inclusion : Integrable fun x => ψ x • h x := by
    have := (hdiff.continuousOn.mono h_support_subset_11).integrableOn_compact (μ := volume) hK
    have := this.continuousOn_smul hψ.continuous.continuousOn hK
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
    intro x hx
    exact subset_tsupport _ (left_ne_zero_of_smul hx)
  have h_indicator_eq : (fun x => ψ x • Ω.indicator u x) = fun x => ψ x • u x := by
    ext x
    by_cases hx : ψ x = 0
    · simp [hx]
    · rw [indicator_of_mem (h_support_subset_11 (subset_tsupport _ hx))]
  have hconst : Tendsto (fun s => ∫ z, ψ z • T s z) (𝓝[>] 0) (𝓝 (∫ z, ψ z • h z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with s hs
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport ψ
    · simp only
      rw [key z (h_support_subset_11 hz) s hs.1 ((closedBall_subset_cthickening hz _).trans
        ((cthickening_mono (by linarith [hs.2]) _).trans h_cthickening_subset_2))]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hlim := mollifier_weak_convergence hρ sym_implies hu hψ.continuous hψs h_support_subset_11
  rw [h_indicator_eq] at hlim
  have heq := tendsto_nhds_unique hlim hconst
  simp only [smul_sub]
  rw [integral_sub h_period_pair_eq_2 h_psi_inclusion, heq, sub_self]

end bounded_height_framework_2.main_multivariable_approximation
