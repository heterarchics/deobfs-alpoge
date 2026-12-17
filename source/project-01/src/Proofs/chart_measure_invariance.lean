import Mathlib

noncomputable section

open Filter Topology MeasureTheory Set

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.ultraproduct_germs_and_hyperfilter

variable {M E : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]

def nonunit_iff_has_zero (c : OpenPartialHomeomorph M E) (ρ : E → ℝ) : Measure M :=
  ((m.restrict c.target).withDensity fun y => ENNReal.ofReal (ρ y)).map c.symm

variable {c c' : OpenPartialHomeomorph M E} {ρ ρ' : E → ℝ} {A : Set M}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem image_measurable_set (h : A ⊆ c.source) (hA : MeasurableSet A) : MeasurableSet (c '' A) := by
  rw [c.image_eq_target_inter_inv_preimage h, ← Subtype.image_preimage_coe]
  exact (MeasurableEmbedding.subtype_coe c.open_target.measurableSet).measurableSet_image'
    (c.continuousOn_symm.domRestrict.measurable hA)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [m.IsAddHaarMeasure] in
theorem ae_measurable_symm_map (c : OpenPartialHomeomorph M E) (f : E → ENNReal) : AEMeasurable c.symm ((m.restrict c.target).withDensity f) :=
  (c.continuousOn_symm.aemeasurable c.open_target.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)

omit [MeasurableSpace M] [BorelSpace M] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [m.IsAddHaarMeasure] in
theorem project_x (h : A ⊆ c.source) : (m.restrict c.target).restrict (c.symm ⁻¹' A) = m.restrict (c '' A) := by
  rw [Measure.restrict_restrict' c.open_target.measurableSet, c.image_eq_target_inter_inv_preimage h, inter_comm]

theorem primrec_fst_of_tuple (h : A ⊆ c.source) (hA : MeasurableSet A) : nonunit_iff_has_zero m c ρ A = ∫⁻ y in c '' A, ENNReal.ofReal (ρ y) ∂m := by
  rw [nonunit_iff_has_zero, Measure.map_apply_of_aemeasurable (ae_measurable_symm_map m c _) hA, withDensity_apply', project_x m h]

theorem non_degeneracy_transfer_matrix_transcendence (h : A ⊆ c.source) (h' : A ⊆ c'.source) (hA : MeasurableSet A) (t : ∀ x ∈ A, DifferentiableAt ℝ (c' ∘ c.symm) (c x) ∧
    ρ (c x) = |(fderiv ℝ (c' ∘ c.symm) (c x)).det| * ρ' (c' x)) : nonunit_iff_has_zero m c ρ A = nonunit_iff_has_zero m c' ρ' A := by
  have e : ∀ x ∈ A, (c' ∘ c.symm) (c x) = c' x := fun x p => congrArg c' (c.left_inv (h p))
  have i : c' '' A = (c' ∘ c.symm) '' (c '' A) := by
    rw [image_image]
    exact (image_congr e).symm
  rw [primrec_fst_of_tuple m h hA, primrec_fst_of_tuple m h' hA, i, lintegral_image_eq_lintegral_abs_det_fderiv_mul m (image_measurable_set h hA)
    (forall_mem_image.2 fun x p => (t x p).1.hasFDerivAt.hasFDerivWithinAt)]
  · refine setLIntegral_congr_fun (image_measurable_set h hA) (forall_mem_image.2 fun x p => ?_)
    simp only [e x p, (t x p).2, ENNReal.ofReal_mul (abs_nonneg _)]
  · rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ k
    rw [e x p, e y q] at k
    rw [c'.injOn (h' p) (h' q) k]

theorem int (h : A ⊆ c.source) (hA : MeasurableSet A) (k : ContinuousOn ρ c.target) (p : ∀ y ∈ c.target, 0 < ρ y) {F : M → ℂ}
    (hF : Continuous F) : ∫ x in A, F x ∂nonunit_iff_has_zero m c ρ = ∫ y in c '' A, ρ y * F (c.symm y) ∂m := by
  have s : c '' A ⊆ c.target := c.mapsTo.mono_left h |>.image_subset
  rw [nonunit_iff_has_zero, setIntegral_map hA hF.aestronglyMeasurable (ae_measurable_symm_map m c _), restrict_withDensity', project_x m h,
    integral_withDensity_eq_integral_toReal_smul₀ ((k.mono s).aemeasurable (image_measurable_set h hA)).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (image_measurable_set h hA) fun y q => ?_
  simp only [ENNReal.toReal_ofReal (p y (s q)).le, Complex.real_smul]

theorem atom_2 [CompactSpace M] (S : OpenPartialHomeomorph M E → Prop) (ρ : OpenPartialHomeomorph M E → E → ℝ)
    (pos : ∀ c, S c → ∀ y ∈ c.target, 0 < ρ c y) (val_compatibility : ∀ x, ∃ c, S c ∧ x ∈ c.source ∧ ContinuousAt (ρ c) (c x))
    (t : ∀ c c', S c → S c' → ∀ x ∈ c.source ∩ c'.source, ContDiffAt ℝ 1 (c' ∘ c.symm) (c x) ∧
      ρ c (c x) = |(fderiv ℝ (c' ∘ c.symm) (c x)).det| * ρ c' (c' x)) :
    ∃ μ : Measure M, IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧ ∀ c, S c → ∀ F : M → ℂ, Continuous F → ∀ A ⊆ c.source,
      MeasurableSet A → ∫ x in A, F x ∂μ = ∫ y in c '' A, ρ c y * F (c.symm y) ∂m := by
  have bound_card_product_function_space : ∀ c, S c → ContinuousOn (ρ c) c.target := fun c s y p => by
    obtain ⟨c', s', q, k⟩ := val_compatibility (c.symm y)
    have d := (t c c' s s' _ ⟨c.map_target p, q⟩).1
    rw [c.right_inv p] at d
    refine (((ContinuousLinearMap.continuous_det.continuousAt.comp (d.continuousAt_fderiv one_ne_zero)).abs.mul
      (ContinuousAt.comp (f := c' ∘ c.symm) k d.continuousAt)).congr ?_).continuousWithinAt
    filter_upwards [c.open_target.mem_nhds p, c.continuousAt_symm p (c'.open_source.mem_nhds q)] with z a b
    have := (t c c' s s' _ ⟨c.map_target a, b⟩).2
    rw [c.right_inv a] at this
    exact this.symm
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure M, ∀ c, S c → ∀ A ⊆ c.source, MeasurableSet A → μ A = nonunit_iff_has_zero m c (ρ c) A := by
    cases isEmpty_or_nonempty M
    · exact ⟨0, fun c _ A _ _ => by rw [A.eq_empty_of_isEmpty, measure_empty, measure_empty]⟩
    choose C s q _ using val_compatibility
    obtain ⟨f, hf⟩ := isCompact_univ.isLindelof.indexed_countable_subcover (fun x => (C x).source) (fun x => (C x).open_source)
      fun x _ => mem_iUnion.2 ⟨x, q x⟩
    have b := MeasurableSet.disjointed fun n => (C (f n)).open_source.measurableSet
    refine ⟨Measure.sum fun n => (nonunit_iff_has_zero m (C (f n)) (ρ (C (f n)))).restrict (disjointed (fun n => (C (f n)).source) n), fun c u A h hA => ?_⟩
    have e : A = ⋃ n, A ∩ disjointed (fun n => (C (f n)).source) n := by
      rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.2 ((subset_univ A).trans hf)]
    rw [Measure.sum_apply _ hA]
    refine Eq.trans ?_ (congrArg _ e.symm)
    rw [measure_iUnion (pairwise_disjoint_mono (disjoint_disjointed _) fun n => inter_subset_right) fun n => hA.inter (b n)]
    refine tsum_congr fun n => ?_
    have w : A ∩ disjointed (fun n => (C (f n)).source) n ⊆ (C (f n)).source := inter_subset_right.trans (disjointed_subset _ n)
    rw [Measure.restrict_apply hA]
    exact non_degeneracy_transfer_matrix_transcendence m w (inter_subset_left.trans h) (hA.inter (b n)) fun x p =>
      (t _ c (s _) u x ⟨w p, h p.1⟩).imp_left fun d => d.differentiableAt one_ne_zero
  have : IsLocallyFiniteMeasure μ := by
    refine ⟨fun x => ?_⟩
    obtain ⟨c, s, q, -⟩ := val_compatibility x
    obtain ⟨K, k, a, b⟩ := exists_compact_subset c.open_target (c.map_source q)
    have o := c.isOpen_inter_preimage (isOpen_interior (s := K))
    refine ⟨_, o.mem_nhds ⟨q, a⟩, ?_⟩
    rw [hμ c s _ inter_subset_left o.measurableSet, primrec_fst_of_tuple m inter_subset_left o.measurableSet]
    exact (lintegral_mono_set (image_subset_iff.2 (inter_subset_right.trans (preimage_mono interior_subset)))).trans_lt
      (((bound_card_product_function_space c s).mono b).integrableOn_compact k).setLIntegral_lt_top
  refine ⟨μ, inferInstance, ⟨fun U o ⟨x, p⟩ z => ?_⟩, fun c s F hF A h hA => ?_⟩
  · obtain ⟨c, s, q, -⟩ := val_compatibility x
    have o' := c.open_source.inter o
    have i := c.isOpen_image_source_inter o
    have u : c '' (c.source ∩ U) ⊆ c.target := (c.mapsTo.mono_left inter_subset_left).image_subset
    have z' : μ (c.source ∩ U) = 0 := measure_mono_null inter_subset_right z
    rw [hμ c s _ inter_subset_left o'.measurableSet, primrec_fst_of_tuple m inter_subset_left o'.measurableSet,
      lintegral_eq_zero_iff' (((bound_card_product_function_space c s).mono u).aemeasurable i.measurableSet).ennreal_ofReal] at z'
    have := ae_restrict_neBot.2 (i.measure_ne_zero m ⟨_, x, ⟨q, p⟩, rfl⟩)
    obtain ⟨y, a, b⟩ := (z'.and (ae_restrict_mem i.measurableSet)).exists
    exact (ENNReal.ofReal_pos.2 (pos c s y (u b))).ne' a
  · rw [← int m h hA (bound_card_product_function_space c s) (pos c s) hF]
    congr 1
    ext B b
    rw [Measure.restrict_apply b, Measure.restrict_apply b, hμ c s _ (inter_subset_right.trans h) (b.inter hA)]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem det_mul_continuous_linear_map (X Y : E →L[ℝ] E) : (X ∘L Y).det = X.det * Y.det := LinearMap.det_comp X.toLinearMap Y.toLinearMap

theorem continuous_at_det_re_of_matrix {X : Type} [TopologicalSpace X] {n : ℕ} {γ : X → Matrix (Fin n) (Fin n) ℂ} {y : X}
    (h : ∀ j k, ContinuousAt (fun z => γ z j k) y) : ContinuousAt (fun z => (γ z).det.re) y :=
  (Complex.continuous_re.comp continuous_id.matrix_det).continuousAt.comp
    (f := γ) (continuousAt_pi.2 fun j => continuousAt_pi.2 (h j))

theorem volume_is_add_haar_measure (n : ℕ) : (volume : Measure (Fin n → ℂ)).IsAddHaarMeasure := inferInstance

end ideal_saturation_main_theorems.spectral_sl2_analytic.ultraproduct_germs_and_hyperfilter
