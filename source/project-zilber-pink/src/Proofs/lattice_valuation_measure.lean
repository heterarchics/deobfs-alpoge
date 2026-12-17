module

public import Proofs.step_measure_moments

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

theorem val_monotone_orthogonal_pair_lattice_steps_3 {a b : L} (h : a ≤ b) : val a ≤ val b := valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 h
theorem val_nonneg_orthogonal_pair_lattice_steps_3 (a : L) : 0 ≤ val a := valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 a
theorem val_le_diameter (a : L) : val a ≤ lift_sum_formula L := valued_complete_lattice.val_le_diameter a

instance (x y : step_function_structure_entropy_decomposition_determinant L) : IsFiniteMeasure (joint_step_measure x y) := (exists_product_measure_from_steps x y).choose_spec.1
instance (x : step_function_structure_entropy_decomposition_determinant L) : IsFiniteMeasure x.measure_m_equals_opaque_constant := by unfold measure_m_equals_opaque_constant; infer_instance

theorem joint_cdf_quadrant_formula (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    (joint_step_measure x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (exists_product_measure_from_steps x y).choose_spec.2 a b

private theorem union_of_Ici_neg_is_univ : ⋃ n : ℕ, Ici (-n : ℝ) = univ :=
  iUnion_eq_univ_iff.2 fun a => (exists_nat_ge (-a)).imp fun _ _ => by simp; linarith

private theorem Ici_neg_n_monotone : Monotone fun n : ℕ => Ici (-n : ℝ) := fun _ _ h =>
  Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem step_neg_n_tends_to_total (y : step_function_structure_entropy_decomposition_determinant L) :
    Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (lift_sum_formula L)) := by
  have hm : Monotone fun n : ℕ => y.step (-n) := fun _ _ h =>
    y.anti (neg_le_neg (Nat.cast_le.2 h))
  have hs : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun a =>
    (exists_nat_ge (-a)).elim fun n hn => le_iSup_of_le n (y.anti (by linarith))
  have h := hs ▸ valued_complete_lattice.val_iSup_isLUB hm.directed_le
  exact tendsto_atTop_isLUB (fun _ _ k => val_monotone_orthogonal_pair_lattice_steps_3 (hm k)) h

theorem meet_step_neg_n_tends_to_val_S (S : L) (y : step_function_structure_entropy_decomposition_determinant L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have h := step_neg_n_tends_to_total y
  have hsup : Tendsto (fun n : ℕ => val (S ⊔ y.step (-n))) atTop (𝓝 (lift_sum_formula L)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun _ => val_monotone_orthogonal_pair_lattice_steps_3 le_sup_right) (fun _ => val_le_diameter _)
  have hl := ((tendsto_const_nhds (x := val S)).add h).sub hsup
  rw [add_sub_cancel_right] at hl
  exact hl.congr fun n => by linarith [valued_lattice.val_add_modular S (y.step (-n))]

theorem Ici_determines_measure {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have h_deformation : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) :=
    ⟨fun n => Ici (-n : ℝ), fun _ => ⟨_, rfl⟩, union_of_Ici_neg_is_univ⟩
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) ?_
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun _ => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
    (fun _ => measure_ne_top _ _) ?_
  · rw [← generateFrom_prod_eq h_deformation h_deformation, ← borel_eq_generateFrom_Ici]
  · rw [iUnion_prod_of_monotone Ici_neg_n_monotone Ici_neg_n_monotone, union_of_Ici_neg_is_univ, univ_prod_univ]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    rw [← ofReal_measureReal, ← ofReal_measureReal, h]

theorem joint_measure_uniqueness (x y : step_function_structure_entropy_decomposition_determinant L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : joint_step_measure x y = μ :=
  Ici_determines_measure fun a b => (joint_cdf_quadrant_formula x y a b).trans (h a b).symm

theorem joint_measure_swap (x y : step_function_structure_entropy_decomposition_determinant L) : joint_step_measure y x = (joint_step_measure x y).map Prod.swap :=
  joint_measure_uniqueness y x fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici),
      preimage_swap_prod, joint_cdf_quadrant_formula, inf_comm]

private theorem measure_tendsto_of_monotone_union {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {s : ℕ → Set α} (hs : Monotone s) :
    Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hs)

theorem joint_measure_marginal_fst (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (joint_step_measure x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have h := measure_tendsto_of_monotone_union (joint_step_measure x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ k => prod_mono le_rfl (Ici_neg_n_monotone k)
  rw [← prod_iUnion, union_of_Ici_neg_is_univ] at h
  exact tendsto_nhds_unique h
    ((meet_step_neg_n_tends_to_val_S (x.step a) y).congr fun _ => (joint_cdf_quadrant_formula x y a _).symm)

theorem joint_measure_marginal_snd (x y : step_function_structure_entropy_decomposition_determinant L) (b : ℝ) :
    (joint_step_measure x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [joint_measure_swap y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod
    measurableSet_Ici), preimage_swap_prod, joint_measure_marginal_fst]

private theorem pushforward_fst_Ici_equals_step (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    ((joint_step_measure x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, joint_measure_marginal_fst]

private theorem pushforward_snd_Ici_equals_step (x y : step_function_structure_entropy_decomposition_determinant L) (b : ℝ) :
    ((joint_step_measure x y).map Prod.snd).real (Ici b) = val (y.step b) := by
  rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← univ_prod, joint_measure_marginal_snd]

theorem real_icI_eq_val_step (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : x.measure_m_equals_opaque_constant.real (Ici a) = val (x.step a) := pushforward_fst_Ici_equals_step x x a

theorem marginal_total_mass (x : step_function_structure_entropy_decomposition_determinant L) : x.measure_m_equals_opaque_constant.real univ = lift_sum_formula L := by
  have h := measure_tendsto_of_monotone_union x.measure_m_equals_opaque_constant Ici_neg_n_monotone
  rw [union_of_Ici_neg_is_univ] at h
  exact tendsto_nhds_unique h ((step_neg_n_tends_to_total x).congr fun _ => (real_icI_eq_val_step x _).symm)

theorem marginal_measure_uniqueness (x : step_function_structure_entropy_decomposition_determinant L) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ a, μ.real (Ici a) = val (x.step a)) : x.measure_m_equals_opaque_constant = μ :=
  Measure.ext_of_Ici _ _ fun a => by rw [← ofReal_measureReal, ← ofReal_measureReal, real_icI_eq_val_step, h]

theorem joint_measure_fst_marginal_eq (x y : step_function_structure_entropy_decomposition_determinant L) : (joint_step_measure x y).map Prod.fst = x.measure_m_equals_opaque_constant :=
  (marginal_measure_uniqueness x (pushforward_fst_Ici_equals_step x y)).symm

theorem product_measure_snd_eq_second (x y : step_function_structure_entropy_decomposition_determinant L) : (joint_step_measure x y).map Prod.snd = y.measure_m_equals_opaque_constant :=
  (marginal_measure_uniqueness y (pushforward_snd_Ici_equals_step x y)).symm

theorem product_measure_real_univ_eq_base (x y : step_function_structure_entropy_decomposition_determinant L) : (joint_step_measure x y).real univ = lift_sum_formula L := by
  rw [← marginal_total_mass x, ← joint_measure_fst_marginal_eq x y, map_measureReal_apply measurable_fst MeasurableSet.univ,
    preimage_univ]

theorem real_iio_eq_total_minus_step (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : x.measure_m_equals_opaque_constant.real (Iio a) = lift_sum_formula L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, marginal_total_mass, real_icI_eq_val_step]

private theorem lintegral_measure_times_power_finite {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
    hg.lintegral_lt_top
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem memLp_of_sq_lintegral_finite {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg (f a))]
  simpa only [Real.rpow_two] using h

theorem identity_memLp_two (x : step_function_structure_entropy_decomposition_determinant L) : MemLp (fun a : ℝ => a) 2 x.measure_m_equals_opaque_constant := by
  have hp : MemLp (fun a : ℝ => max a 0) 2 x.measure_m_equals_opaque_constant := by
    have hm : Measurable fun a : ℝ => max a 0 := by fun_prop
    refine memLp_of_sq_lintegral_finite hm ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (ae_of_all _ fun a => le_max_right a 0)
      hm.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_measure_times_power_finite x.h_integrable_on fun t ht => ?_)
    have e : {a : ℝ | t ≤ max a 0} = Ici t := by
      ext a; simp [le_max_iff, not_le.2 ht]
    rw [e, real_icI_eq_val_step]
  have hn : MemLp (fun a : ℝ => max (-a) 0) 2 x.measure_m_equals_opaque_constant := by
    have hm : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
    refine memLp_of_sq_lintegral_finite hm ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (ae_of_all _ fun a => le_max_right (-a) 0)
      hm.aemeasurable two_pos]
    have hg : IntegrableOn (fun t : ℝ => -t * (lift_sum_formula L - val (x.step (-t)))) (Ioi 0) := by
      simpa [Function.comp_def] using
        ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding).2 x.h_integrable_4
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_measure_times_power_finite hg.neg fun t ht => ?_)
    have e : {a : ℝ | t < max (-a) 0} = Iio (-t) := by
      ext a; simp [lt_max_iff, not_lt.2 ht.le, lt_neg]
    rw [e, real_iio_eq_total_minus_step]; simp
  simpa only [Pi.sub_def, max_zero_sub_max_neg_zero_eq_self] using hp.sub hn

theorem fst_memLp_two_product_measure (x y : step_function_structure_entropy_decomposition_determinant L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (joint_step_measure x y) :=
  (joint_measure_fst_marginal_eq x y ▸ identity_memLp_two x).comp_of_map measurable_fst.aemeasurable

theorem snd_memLp_two_product_measure (x y : step_function_structure_entropy_decomposition_determinant L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (joint_step_measure x y) :=
  (product_measure_snd_eq_second x y ▸ identity_memLp_two y).comp_of_map measurable_snd.aemeasurable

end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
