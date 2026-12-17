module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup Set
open scoped MatrixGroups ModularForm ENNReal

private noncomputable def complex_mul_as_real_linear_map (c : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ

private lemma complex_mul_map_det_eq_norm_sq (c : ℂ) : (complex_mul_as_real_linear_map c).det = ‖c‖ ^ 2 := by
  simp [complex_mul_as_real_linear_map, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

private lemma complex_mul_map_det_enreal_eq_norm_sq (c : ℂ) :
    ENNReal.ofReal |(complex_mul_as_real_linear_map c).det| = ‖c‖ₑ ^ 2 := by
  rw [complex_mul_map_det_eq_norm_sq, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

private lemma has_fderiv_at_complex_mul_deriv {g : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ g z) :
    HasFDerivAt g (complex_mul_as_real_linear_map (deriv g z)) z := by
  have := h.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  convert this using 1
  ext
  simp [complex_mul_as_real_linear_map]

private lemma local_injectivity_of_nonzero_derivative {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {z : ℂ} (hz : z ∈ U) (hd : deriv g z ≠ 0) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ InjOn g V := by
  have hs := ((hg.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt).hasStrictFDerivAt_equiv hd
  refine ⟨_, (hs.toOpenPartialHomeomorph g).open_source, hs.mem_toOpenPartialHomeomorph_source, ?_⟩
  simpa using (hs.toOpenPartialHomeomorph g).injOn

private lemma countable_cover_by_injective_open_sets {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) :
    ∃ W : ℕ → Set ℂ, (∀ n, IsOpen (W n)) ∧ (∀ n, InjOn g (W n)) ∧
      {z ∈ U | deriv g z ≠ 0} ⊆ ⋃ n, W n := by
  classical
  have key : ∀ z, ∃ V : Set ℂ, IsOpen V ∧ InjOn g V ∧ (z ∈ U → deriv g z ≠ 0 → z ∈ V) := by
    intro z
    by_cases h : z ∈ U ∧ deriv g z ≠ 0
    · obtain ⟨V, hV, hzV, hi⟩ := local_injectivity_of_nonzero_derivative hU hg h.1 h.2
      exact ⟨V, hV, hi, fun _ _ => hzV⟩
    · exact ⟨∅, isOpen_empty, injOn_empty _, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose V hV hi hz using key
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
  obtain ⟨f, hf⟩ := countable_iff_exists_subset_range.mp hT
  refine ⟨fun n => V (f n), fun n => hV _, fun n => hi _, ?_⟩
  rintro z ⟨h_mem_u, det_nonzero⟩
  have : z ∈ ⋃ i ∈ T, V i := hTU ▸ mem_iUnion.2 ⟨z, hz z h_mem_u det_nonzero⟩
  obtain ⟨i, h_mem_subring, hzi⟩ := mem_iUnion₂.1 this
  obtain ⟨n, rfl⟩ := hf h_mem_subring
  exact mem_iUnion.2 ⟨n, hzi⟩

theorem area_formula_fiber_cardinality_valuation_height_bounds_5_3 : area_formula_fiber_cardinality_valuation_height_bounds_5_2 := by
  intro g U s hU hg hsU hs hC
  classical
  set C := {z ∈ U | deriv g z = 0} with h_c_def_2
  obtain ⟨W, h_is_open_w, h_surj_2, w_continuous_on⟩ := countable_cover_by_injective_open_sets hU hg
  set E := disjointed (fun n => (s \ C) ∩ W n) with hE
  have index_membership : MeasurableSet C := hC.measurableSet
  have he_exists : ∀ n, MeasurableSet (E n) :=
    MeasurableSet.disjointed fun n => (hs.diff index_membership).inter (h_is_open_w n).measurableSet
  have h_intro_53 : ∀ n, E n ⊆ (s \ C) ∩ W n := disjointed_subset _
  have pairwise_disjoint_x : Pairwise (Function.onFun Disjoint E) := disjoint_disjointed _
  have union_eq_complement : ⋃ n, E n = s \ C := by
    rw [hE, iUnion_disjointed, ← inter_iUnion]
    exact inter_eq_left.2 fun z hz => w_continuous_on ⟨hsU hz.1, fun h => hz.2 ⟨hsU hz.1, h⟩⟩
  have h_eisenstein_data : ∀ n, InjOn g (E n) := fun n => (h_surj_2 n).mono fun z hz => (h_intro_53 n hz).2
  have hderiv : ∀ n, ∀ z ∈ E n, HasFDerivWithinAt g (complex_mul_as_real_linear_map (deriv g z)) (E n) z :=
    fun n z hz => (has_fderiv_at_complex_mul_deriv
      (hg.differentiableAt (hU.mem_nhds (hsU (h_intro_53 n hz).1.1)))).hasFDerivWithinAt
  have h_measurable_image : ∀ n, MeasurableSet (g '' E n) :=
    fun n => measurable_image_of_fderivWithin (he_exists n) (hderiv n) (h_eisenstein_data n)
  set N : ℂ → ℝ≥0∞ := fun w => ∑' n, (g '' E n).indicator 1 w with hN
  have mem_adjoin_inverse_eval : Measurable N := Measurable.tsum fun n => measurable_one.indicator (h_measurable_image n)
  have h_ideal_membership_2 : volume (g '' (s ∩ C)) = 0 :=
    ((hC.mono inter_subset_right).image g).measure_zero _
  have h_factorization_4 : ∀ w, w ∉ g '' (s ∩ C) → ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞) = N w := by
    intro w hw
    have hA : s ∩ g ⁻¹' {w} = ⋃ n, E n ∩ g ⁻¹' {w} := by
      rw [← iUnion_inter, union_eq_complement]
      ext z
      simp only [mem_inter_iff, mem_sdiff, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨hzs, hzw⟩
        exact ⟨⟨hzs, fun hzC => hw ⟨z, ⟨hzs, hzC⟩, hzw⟩⟩, hzw⟩
      · rintro ⟨⟨hzs, _⟩, hzw⟩
        exact ⟨hzs, hzw⟩
    have hsub : ∀ n, (E n ∩ g ⁻¹' {w}).Subsingleton := fun n x hx y hy =>
      h_eisenstein_data n hx.1 hy.1 (by rw [show g x = w from hx.2, show g y = w from hy.2])
    have hmeas : ∀ n, MeasurableSet (E n ∩ g ⁻¹' {w}) := fun n => (hsub n).finite.measurableSet
    rw [hA, ← Measure.count_apply (MeasurableSet.iUnion hmeas),
      measure_iUnion (fun i j hij => (pairwise_disjoint_x hij).mono inter_subset_left inter_subset_left) hmeas]
    refine tsum_congr fun n => ?_
    rw [Measure.count_apply (hmeas n)]
    by_cases hwn : w ∈ g '' E n
    · obtain ⟨z, hz, rfl⟩ := hwn
      rw [indicator_of_mem (mem_image_of_mem g hz), (hsub n).eq_singleton_of_mem ⟨hz, rfl⟩,
        encard_singleton]
      simp
    · rw [indicator_of_notMem hwn]
      have : E n ∩ g ⁻¹' {w} = ∅ := eq_empty_iff_forall_notMem.2 fun z hz => hwn ⟨z, hz.1, hz.2⟩
      simp [this]
  have hae : (fun w => ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞)) =ᵐ[volume] N := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h_ideal_membership_2] with w hw using h_factorization_4 w hw
  refine ⟨mem_adjoin_inverse_eval.aemeasurable.congr hae.symm, ?_⟩
  rw [lintegral_congr_ae hae, lintegral_tsum fun n => (measurable_one.indicator (h_measurable_image n)).aemeasurable]
  simp_rw [lintegral_indicator_one (h_measurable_image _)]
  have hs' : ∫⁻ z in s, ‖deriv g z‖ₑ ^ 2 = ∫⁻ z in s \ C, ‖deriv g z‖ₑ ^ 2 :=
    setLIntegral_congr (sdiff_ae_eq_self.2 ((hC.mono inter_subset_right).measure_zero _)).symm
  rw [hs', ← union_eq_complement, lintegral_iUnion he_exists pairwise_disjoint_x]
  refine tsum_congr fun n => ?_
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (he_exists n) (hderiv n) (h_eisenstein_data n)]
  simp_rw [complex_mul_map_det_enreal_eq_norm_sq]

end valuation_height_bounds_4
