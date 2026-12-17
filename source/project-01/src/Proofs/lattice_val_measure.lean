module

public import Proofs.lattice_step_measures

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

theorem val_monotone_modular_lattice_metric_2 {a b : L} (h : a ≤ b) : val a ≤ val b := valued_lattice.strict.monotone h
theorem padic_val_nonneg_from_norm_bound (a : L) : 0 ≤ val a := valued_complete_lattice.val_bot (L := L) ▸ val_monotone_modular_lattice_metric_2 bot_le
theorem val_le_top (a : L) : val a ≤ top_val L := val_monotone_modular_lattice_metric_2 le_top

instance (x y : step_function_structure_entropy_decomposition_determinant L) : IsFiniteMeasure (joint_step_measure x y) := (exists_measure_from_step x y).choose_spec.1
instance (x : step_function_structure_entropy_decomposition_determinant L) : IsFiniteMeasure x.ad_equiv_t_scalar_action := by unfold ad_equiv_t_scalar_action; infer_instance
theorem pair_measure_quadrant_formula (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) : (joint_step_measure x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (exists_measure_from_step x y).choose_spec.2 a b

theorem val_step_neg_tendsto_top (y : step_function_structure_entropy_decomposition_determinant L) : Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (top_val L)) := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  obtain ⟨b, hb, lim⟩ := valued_lattice.up _ mono ⟨top_val L, by rintro _ ⟨n, rfl⟩; exact val_le_top _⟩
  have top : b = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact (y.anti (by linarith)).trans (hb n)
  rwa [top] at lim

theorem val_meet_step_neg_tendsto_val (S : L) (y : step_function_structure_entropy_decomposition_determinant L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have low : Tendsto (fun n : ℕ => val S + val (y.step (-n)) - top_val L) atTop (𝓝 (val S)) := by
    simpa using ((val_step_neg_tendsto_top y).const_add (val S)).sub_const (top_val L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) fun n => val_monotone_modular_lattice_metric_2 inf_le_left
  have := valued_lattice.val_add_lattice S (y.step (-n))
  have := val_le_top (S ⊔ y.step (-n))
  dsimp only
  linarith

theorem measure_eq_of_quadrant_eq {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have gen : MeasurableSpace.generateFrom (range (Ici : ℝ → Set ℝ)) = Real.measurableSpace :=
    ((borel_eq_generateFrom_Ici ℝ).symm.trans BorelSpace.measurable_eq.symm)
  have cover : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  have span : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) := ⟨fun n => Ici (-n), fun n => ⟨_, rfl⟩, cover⟩
  refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) (range Ici) (range Ici))
    (fun n => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) (generateFrom_eq_prod gen gen span span).symm
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun n => mem_image2_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
    (fun n => measure_ne_top _ _) ?_
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max (-p.1) (-p.2))
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩ <;> simp only [mem_Ici] <;>
      linarith [le_max_left (-p.1) (-p.2), le_max_right (-p.1) (-p.2)]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact (measureReal_eq_measureReal_iff).1 (h a b)

theorem pair_measure_unique (x y : step_function_structure_entropy_decomposition_determinant L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : joint_step_measure x y = μ :=
  measure_eq_of_quadrant_eq fun a b => by rw [pair_measure_quadrant_formula, h]

theorem pair_measure_swap (x y : step_function_structure_entropy_decomposition_determinant L) : joint_step_measure y x = (joint_step_measure x y).map Prod.swap :=
  pair_measure_unique _ _ fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici), preimage_swap_prod,
      pair_measure_quadrant_formula, inf_comm]

private theorem measure_tendsto_union_monotone {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {s : ℕ → Set α} (hs : Monotone s) : Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs)

private theorem ici_neg_union_univ : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩

private theorem ici_neg_monotone : Monotone fun n : ℕ => Ici (-n : ℝ) :=
  fun _ _ h => Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem pair_measure_half_line (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : (joint_step_measure x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have lim := measure_tendsto_union_monotone (joint_step_measure x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ h => prod_mono le_rfl (ici_neg_monotone h)
  rw [← prod_iUnion, ici_neg_union_univ] at lim
  simp only [pair_measure_quadrant_formula] at lim
  exact tendsto_nhds_unique lim (val_meet_step_neg_tendsto_val _ y)

theorem coupling_real_univ_prod_icI_eq_val_step (x y : step_function_structure_entropy_decomposition_determinant L) (b : ℝ) : (joint_step_measure x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [pair_measure_swap y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod measurableSet_Ici),
    preimage_swap_prod, pair_measure_half_line]

private theorem coupling_fst_map_real_icI_eq_val_step (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : ((joint_step_measure x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, pair_measure_half_line]

theorem real_icI_eq_val_step (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : x.ad_equiv_t_scalar_action.real (Ici a) = val (x.step a) := coupling_fst_map_real_icI_eq_val_step x x a

theorem real_univ_eq_total (x : step_function_structure_entropy_decomposition_determinant L) : x.ad_equiv_t_scalar_action.real univ = top_val L := by
  have lim := measure_tendsto_union_monotone x.ad_equiv_t_scalar_action ici_neg_monotone
  rw [ici_neg_union_univ] at lim
  simp only [real_icI_eq_val_step] at lim
  exact tendsto_nhds_unique lim (val_step_neg_tendsto_top x)

theorem unique_by_step (x : step_function_structure_entropy_decomposition_determinant L) {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ a, μ.real (Ici a) = val (x.step a)) :
    x.ad_equiv_t_scalar_action = μ :=
  Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 (by rw [real_icI_eq_val_step, h])

theorem coupling_fst_map_eq (x y : step_function_structure_entropy_decomposition_determinant L) : (joint_step_measure x y).map Prod.fst = x.ad_equiv_t_scalar_action := (unique_by_step x (coupling_fst_map_real_icI_eq_val_step x y)).symm

theorem coupling_snd_map_eq (x y : step_function_structure_entropy_decomposition_determinant L) : (joint_step_measure x y).map Prod.snd = y.ad_equiv_t_scalar_action := by
  rw [pair_measure_swap y x, Measure.map_map measurable_snd measurable_swap]
  exact coupling_fst_map_eq y x

theorem coupling_real_univ_eq_total (x y : step_function_structure_entropy_decomposition_determinant L) : (joint_step_measure x y).real univ = top_val L := by
  rw [← real_univ_eq_total x, ← coupling_fst_map_eq x y, map_measureReal_apply measurable_fst MeasurableSet.univ, preimage_univ]

theorem real_iio_eq_total_minus_step (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : x.ad_equiv_t_scalar_action.real (Iio a) = top_val L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, real_univ_eq_total, real_icI_eq_val_step]

private theorem lintegral_measure_set_pow_bound {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt ?_ hg.lintegral_lt_top
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem memLp_of_lintegral_sq_finite {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg _)]
  simpa using h

theorem identity_memLp2 (x : step_function_structure_entropy_decomposition_determinant L) : MemLp (fun a : ℝ => a) 2 x.ad_equiv_t_scalar_action := by
  have m₁ : Measurable fun a : ℝ => max a 0 := by fun_prop
  have m₂ : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
  have pos : MemLp (fun a : ℝ => max a 0) 2 x.ad_equiv_t_scalar_action := by
    refine memLp_of_lintegral_sq_finite m₁ ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      m₁.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_measure_set_pow_bound x.h_integrable_on fun t ht => ?_)
    rw [← real_icI_eq_val_step]
    congr 2
    ext a
    simp [ht.not_ge]
  have neg : MemLp (fun a : ℝ => max (-a) 0) 2 x.ad_equiv_t_scalar_action := by
    refine memLp_of_lintegral_sq_finite m₂ ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) m₂.aemeasurable two_pos]
    have int : IntegrableOn (fun t => -t * (top_val L - val (x.step (-t)))) (Ioi 0) := by
      have h := x.h_integrable_2
      rw [← neg_zero] at h
      exact h.comp_neg_Ioi
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_measure_set_pow_bound int.neg fun t ht => ?_)
    rw [Pi.neg_apply, ← real_iio_eq_total_minus_step, neg_mul, neg_neg]
    congr 2
    ext a
    simp [ht.le.not_gt, lt_neg]
  convert pos.sub neg using 1
  ext a
  simp only [Pi.sub_apply]
  rcases le_total a 0 with h | h <;> simp [h]

theorem fst_memLp2_coupling (x y : step_function_structure_entropy_decomposition_determinant L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (joint_step_measure x y) := by
  have := identity_memLp2 x
  rw [← coupling_fst_map_eq x y] at this
  exact this.comp_of_map measurable_fst.aemeasurable

theorem snd_memLp2_coupling (x y : step_function_structure_entropy_decomposition_determinant L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (joint_step_measure x y) := by
  have := identity_memLp2 y
  rw [← coupling_snd_map_eq x y] at this
  exact this.comp_of_map measurable_snd.aemeasurable

end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
