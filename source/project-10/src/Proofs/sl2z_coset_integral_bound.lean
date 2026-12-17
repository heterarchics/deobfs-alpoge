module
public import Proofs.modular_integral_invariance
public import Proofs.sl2z_measure_zero
public import Proofs.fundamental_domain_bound
public import Proofs.lintegral_covering_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup ModularGroup
open scoped MatrixGroups ModularForm ENNReal

private lemma sl2z_action_continuous_valuation_height_bounds_5_3 (δ : SL(2, ℤ)) : Continuous fun τ : ℍ => δ • τ := by
  simp_rw [ModularGroup.sl_moeb]
  exact continuous_const_smul _

private lemma sl2z_action_measurable_image (δ : SL(2, ℤ)) :
    MeasurableSet ((fun τ : ℍ => δ • τ) '' fd) := by
  have : (fun τ : ℍ => δ • τ) '' fd = (fun τ : ℍ => δ⁻¹ • τ) ⁻¹' fd := by
    ext τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [smul_smul] using hw
    · intro hτ
      exact ⟨δ⁻¹ • τ, hτ, by simp [smul_smul]⟩
  rw [this]
  exact (sl2z_action_continuous_valuation_height_bounds_5_3 δ⁻¹).measurable isClosed_fd.measurableSet

private lemma horizon_strip_region_measurable (h Y : ℝ) : MeasurableSet (horizon_strip_region h Y) := by
  have hasFDeriv_re_of_hasDerivAt : Measurable fun τ : ℍ => τ.re := UpperHalfPlane.continuous_re.measurable
  have hasFDeriv_im_of_hasDerivAt : Measurable fun τ : ℍ => τ.im := UpperHalfPlane.continuous_im.measurable
  exact (measurableSet_le measurable_const hasFDeriv_re_of_hasDerivAt).inter
    ((measurableSet_lt hasFDeriv_re_of_hasDerivAt measurable_const).inter (measurableSet_le measurable_const hasFDeriv_im_of_hasDerivAt))

private instance sl2z_countable_valuation_height_bounds_5 : Countable SL(2, ℤ) :=
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  Subtype.countable

private lemma subset_mono (g : ℍ → ℂ) {s t : Set ℍ} (h : s ⊆ t) : squared_norm_integral g s ≤ squared_norm_integral g t :=
  lintegral_mono_set (Set.image_mono h)

private lemma countable_subadditivity (g : ℍ → ℂ) (A : ℤ → Set ℍ) :
    squared_norm_integral g (⋃ n, A n) ≤ ∑' n, squared_norm_integral g (A n) := by
  unfold squared_norm_integral
  rw [Set.image_iUnion]
  exact lintegral_iUnion_le _ _

private lemma translate_strip_subset_image (γ : SL(2, ℤ)) (Y : ℝ) (n : ℤ) :
    (fun τ : ℍ => T ^ (-n) • τ) ''
        ((fun τ : ℍ => γ • τ) '' fd ∩ {τ | Y ≤ τ.im} ∩ {τ | ⌊τ.re⌋ = n}) ⊆
      (fun τ : ℍ => (T ^ (-n) * γ) • τ) '' fd ∩ horizon_strip_region 1 Y := by
  rintro _ ⟨_, ⟨⟨⟨w, hw, rfl⟩, hY⟩, hn⟩, rfl⟩
  replace hY : Y ≤ (γ • w).im := hY
  replace hn : ⌊(γ • w).re⌋ = n := hn
  refine ⟨⟨w, hw, by simp [mul_smul]⟩, ?_, ?_, ?_⟩
  · rw [re_T_zpow_smul]
    have := Int.floor_le (γ • w).re
    rw [hn] at this
    push_cast
    linarith
  · rw [re_T_zpow_smul]
    have := Int.lt_floor_add_one (γ • w).re
    rw [hn] at this
    push_cast
    linarith
  · rw [im_T_zpow_smul]
    exact hY

theorem invariance_implies_coset_bound_result : invariance_implies_coset_bound := by
  intro bounded_lie_approx g Y s hg hT hs
  set C : s × ℤ → Set ℍ := fun p =>
    (fun τ : ℍ => (T ^ (-p.2) * (p.1 : SL(2, ℤ))) • τ) '' fd ∩ horizon_strip_region 1 Y with h_c_def_2
  have log_height_bound : ∀ γ : s, squared_norm_integral (g ∣[(2 : ℤ)] (γ : SL(2, ℤ)))
      (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ≤ ∑' n : ℤ, squared_norm_integral g (C (γ, n)) := by
    intro γ
    have hclosed : IsClosed (fd ∩ {τ : ℍ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) :=
      isClosed_fd.inter (isClosed_le continuous_const
        (UpperHalfPlane.continuous_im.comp (sl2z_action_continuous_valuation_height_bounds_5_3 _)))
    rw [bounded_lie_approx g γ _ (measurableEmbedding_coe.measurableSet_image.mpr hclosed.measurableSet)]
    have hcover : (fun τ : ℍ => (γ : SL(2, ℤ)) • τ) '' (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ⊆
        ⋃ n : ℤ, ((fun τ : ℍ => (γ : SL(2, ℤ)) • τ) '' fd ∩ {τ | Y ≤ τ.im} ∩
          {τ | ⌊τ.re⌋ = n}) := by
      rintro _ ⟨w, ⟨hw, hY⟩, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⌊((γ : SL(2, ℤ)) • w).re⌋, ⟨⟨w, hw, rfl⟩, hY⟩, rfl⟩
    refine (subset_mono g hcover).trans ((countable_subadditivity g _).trans (ENNReal.tsum_le_tsum ?_))
    intro n
    rw [← modular_integral_t_power_image_eq g hT (-n)]
    exact subset_mono g (translate_strip_subset_image _ Y n)
  set ν : Measure ℍ := volume.comap UpperHalfPlane.coe
  have hf : AEMeasurable (fun τ : ℍ => ‖g τ‖ₑ ^ 2) ν :=
    (hg.measurable.enorm.pow_const 2).aemeasurable
  have index_membership : ∀ p, MeasurableSet (C p) := fun p =>
    (sl2z_action_measurable_image _).inter (horizon_strip_region_measurable 1 Y)
  have hCS : ∀ p, C p ⊆ horizon_strip_region 1 Y := fun p => Set.inter_subset_right
  have hae : ∀ᵐ τ ∂ν, {p | τ ∈ C p}.encard ≤ (2 : ℕ) := by
    have h0 := SL2Z_orbit_of_boundary_measure_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with τ hτ
    refine (Set.encard_le_encard fun p hp => hp.1).trans ?_
    exact_mod_cast encard_at_most_two_for_fundamental_domain s hs τ hτ
  have over_field := lintegral_sum_over_covering_sets_bound hf (horizon_strip_region_measurable 1 Y) index_membership hCS 2 hae
  calc ∑' γ : s, squared_norm_integral (g ∣[(2 : ℤ)] (γ : SL(2, ℤ))) (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im})
      ≤ ∑' γ : s, ∑' n : ℤ, squared_norm_integral g (C (γ, n)) := ENNReal.tsum_le_tsum log_height_bound
    _ = ∑' p : s × ℤ, squared_norm_integral g (C p) := ENNReal.tsum_prod.symm
    _ ≤ 2 * squared_norm_integral g (horizon_strip_region 1 Y) := by
      simp only [modular_integral_definition]
      exact_mod_cast over_field

end valuation_height_bounds_4
