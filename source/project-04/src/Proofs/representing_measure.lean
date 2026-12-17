import Proofs.discriminant_local_sections

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.topology_and_measure_on_omega
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}

theorem measurable_countable_sum (sh : covering_basic_properties) (hU : U.valid_branch_chart) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {g : X → ℝ≥0∞} (hg : Measurable (U.Ω.domRestrict g)) : Measurable fun ξ => ∑' x : U.fiber_of_p ξ, g x := by
  obtain ⟨c, r, h_basis_ext⟩ := open_set_is_countable_union_of_balls (mv_polynomial_nonzero_set_open U.Δ)
  set T : complex_vector_main_multivariable_approximation n → ℝ≥0∞ := fun ξ => ∑' x : U.fiber_of_p ξ, g x with hT
  have hball : ∀ k, Measurable fun ξ : ball (c k) (r k) => T ξ := fun k => by
    obtain ⟨σ, hσ, hbij⟩ := (sh n X U hU).2.2.1 (ball (c k) (r k)) isOpen_ball (convex_ball _ _)
      fun ξ hξ => (h_basis_ext.subset (mem_iUnion_of_mem k hξ) :)
    have e : (fun ξ : ball (c k) (r k) => T ξ) =
        fun ξ : ball (c k) (r k) => ∑ i, U.Ω.domRestrict g ⟨σ i ξ, ((hσ i).2.2 ξ ξ.2).1⟩ :=
      funext fun ξ => tsum_bijection_reindex_ennreal (hbij ξ ξ.2) g
    rw [e]
    exact Finset.measurable_sum _ fun i _ =>
      hg.comp ((continuousOn_iff_continuous_domRestrict.1 (hσ i).2.1).subtype_mk _).measurable
  have house_zero_eq_zero_house_function_and_theta_polynomials : Measurable fun ξ : ↥{ξ : complex_vector_main_multivariable_approximation n | MvPolynomial.eval ξ U.Δ ≠ 0}ᶜ => T ξ := by
    have e : (fun ξ : ↥{ξ : complex_vector_main_multivariable_approximation n | MvPolynomial.eval ξ U.Δ ≠ 0}ᶜ => T ξ) = fun _ => 0 := funext fun ξ => by
      have : IsEmpty (U.fiber_of_p ξ) := isEmpty_coe_sort.2 (fiber_empty_when_discriminant_vanishes hU (not_not.1 ξ.2))
      exact tsum_empty
    rw [e]
    exact measurable_const
  intro u hu
  have span_power : ∀ {s : Set (complex_vector_main_multivariable_approximation n)}, MeasurableSet s → Measurable (fun ξ : s => T ξ) → MeasurableSet (s ∩ T ⁻¹' u) :=
    fun hs h => by
      rw [← Subtype.image_preimage_coe]
      exact hs.subtype_image (h hu)
  rw [← univ_inter (T ⁻¹' u), ← union_compl_self {ξ : complex_vector_main_multivariable_approximation n | MvPolynomial.eval ξ U.Δ ≠ 0},
    union_inter_distrib_right]
  refine .union ?_ (span_power (mv_polynomial_nonzero_set_open U.Δ).measurableSet.compl house_zero_eq_zero_house_function_and_theta_polynomials)
  rw [← h_basis_ext, iUnion_inter]
  exact .iUnion fun k => span_power measurableSet_ball (hball k)

theorem integral_inequality_bound (sh : covering_basic_properties) (hU : U.valid_branch_chart) (u : complex_vector_main_multivariable_approximation n → ℝ≥0∞) :
    U.top_val (fun x => u (U.p x)) ≤ U.max_fiber_cardinality * ∫⁻ ξ, u ξ := by
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_mono fun ξ => ?_
  by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
  · have : IsEmpty (U.fiber_of_p ξ) := isEmpty_coe_sort.2 (fiber_empty_when_discriminant_vanishes hU hξ)
    simp
  · obtain ⟨r, hr, σ, -, hσ, hbij⟩ := local_bijection_near_nonzero_discriminant sh hU hξ
    have h_in_base_range := mem_ball_self (x := ξ) hr
    simp [tsum_bijection_reindex_ennreal (hbij ξ h_in_base_range) fun x => u (U.p x), fun i => ((hσ i).2.2 ξ h_in_base_range).2]

omit [TopologicalSpace X] in
private theorem domain_restrict_indicator_image (A : Set U.Ω) :
    U.Ω.domRestrict ((Subtype.val '' A).indicator (1 : X → ℝ≥0∞)) = A.indicator 1 :=
  funext fun _ => indicator_image Subtype.val_injective

omit [TopologicalSpace X] in
private theorem measure_from_indicator_integral [MeasurableSpace U.Ω] {μ : Measure U.Ω}
    (hμ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.top_val g = ∫⁻ x, g x.1 ∂μ) {A : Set U.Ω}
    (hA : MeasurableSet A) : μ A = U.top_val ((Subtype.val '' A).indicator 1) := by
  rw [hμ _ (domain_restrict_indicator_image A ▸ measurable_one.indicator hA), ← lintegral_indicator_one hA,
    ← domain_restrict_indicator_image A]
  rfl

theorem existence_of_representing_measure (sh : covering_basic_properties) (hU : U.valid_branch_chart) [MeasurableSpace U.Ω] [BorelSpace U.Ω] :
    ∃ μ : Measure U.Ω, ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.top_val g = ∫⁻ x, g x.1 ∂μ := by
  let κ : complex_vector_main_multivariable_approximation n → Measure U.Ω := fun ξ => Measure.sum fun x : U.fiber_of_p ξ => Measure.dirac ⟨x.1, x.2.1⟩
  have hκ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → ∀ ξ, ∫⁻ x, g x.1 ∂κ ξ = ∑' x : U.fiber_of_p ξ, g x :=
    fun g hg ξ => by
      rw [lintegral_sum_measure]
      exact tsum_congr fun x => lintegral_dirac' _ hg
  have hm : Measurable κ := Measure.measurable_of_measurable_coe _ fun A hA => by
    have hA' : Measurable (U.Ω.domRestrict ((Subtype.val '' A).indicator (1 : X → ℝ≥0∞))) :=
      domain_restrict_indicator_image A ▸ measurable_one.indicator hA
    convert measurable_countable_sum sh hU hA' using 2 with ξ
    rw [← hκ _ hA', ← lintegral_indicator_one hA, ← domain_restrict_indicator_image A]
    rfl
  refine ⟨Measure.bind volume κ, fun g hg => ?_⟩
  exact (lintegral_congr fun ξ => (hκ g hg ξ).symm).trans
    (Measure.lintegral_bind hm.aemeasurable hg.aemeasurable).symm

theorem representing_measure_locally_finite (sh : covering_basic_properties) (hU : U.valid_branch_chart) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {μ : Measure U.Ω} (hμ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.top_val g = ∫⁻ x, g x.1 ∂μ) :
    IsLocallyFiniteMeasure μ := by
  have hp : Continuous (U.Ω.domRestrict U.p) := continuousOn_iff_continuous_domRestrict.1 (sh n X U hU).1
  refine ⟨fun x => ⟨U.Ω.domRestrict U.p ⁻¹' ball (U.p x) 1,
    (isOpen_ball.preimage hp).mem_nhds (mem_ball_self one_pos), ?_⟩⟩
  have hu : Measurable ((ball (U.p x) 1).indicator (1 : complex_vector_main_multivariable_approximation n → ℝ≥0∞)) := measurable_one.indicator measurableSet_ball
  have key := integral_inequality_bound sh hU ((ball (U.p x) 1).indicator 1)
  rw [hμ (fun y => (ball (U.p x) 1).indicator 1 (U.p y)) (hu.comp hp.measurable),
    lintegral_indicator_one measurableSet_ball] at key
  rw [← lintegral_indicator_one (hp.measurable measurableSet_ball)]
  exact lt_of_le_of_lt key (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top)

theorem integral_formula_implies_open_positive_measure (sh : covering_basic_properties) (hU : U.valid_branch_chart) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {μ : Measure U.Ω} (hμ : ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) → U.top_val g = ∫⁻ x, g x.1 ∂μ) :
    μ.IsOpenPosMeasure := by
  refine ⟨fun W hW ⟨x, hx⟩ => ?_⟩
  obtain ⟨r, hr, σ, hσ, h_val_ge_one⟩ := local_section_through_point sh hU x.2
  have hnhds : σ ⁻¹' (Subtype.val '' W) ∈ 𝓝 (U.p x) := by
    rw [← mem_map, section_maps_nhdp_to_nhdp sh hU hσ (mem_ball_self hr), h_val_ge_one, ← map_nhds_subtype_val]
    exact image_mem_map (hW.mem_nhds hx)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hnhds (ball_mem_nhds _ hr))
  rw [measure_from_indicator_integral hμ hW.measurableSet]
  refine ((measure_ball_pos volume (U.p x) hε).trans_le ?_).ne'
  rw [← lintegral_indicator_one measurableSet_ball]
  refine lintegral_mono fun ξ => indicator_apply_le' (fun hξ => ?_) fun _ => zero_le
  refine le_trans ?_ (ENNReal.le_tsum (⟨σ ξ, hσ.2.2 ξ (hsub hξ).2⟩ : U.fiber_of_p ξ))
  exact (indicator_of_mem (show σ ξ ∈ Subtype.val '' W from (hsub hξ).1) (1 : X → ℝ≥0∞)).ge

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.topology_and_measure_on_omega
