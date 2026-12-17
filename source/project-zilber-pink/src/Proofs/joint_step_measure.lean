module

public import Proofs.lattice_valuation_measure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.step_function_convergence
open valued_lattice step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

theorem product_interval_formula (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    joint_step_measure x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have hs : Ici a ×ˢ Iio b = (Ici a ×ˢ univ) \ (Ici a ×ˢ Ici b) := by
    ext; simp +contextual [Prod.le_def]
  rw [← ofReal_measureReal, hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), joint_measure_marginal_fst, joint_cdf_quadrant_formula, rel]

theorem rel_step_measurable (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) :
    Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  exact (Antitone.measurable fun a b h => step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (x.anti h)).sub <| Antitone.measurable
    fun a b h => step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_inf (x.anti h) (y.anti (by linarith)))

theorem lintro_rel_eq_lintrop_prod (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) :
    ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂joint_step_measure x y := by
  set E : Set ((ℝ × ℝ) × ℝ) := {q | q.2 ≤ q.1.1 ∧ q.1.2 < q.2 - r}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_snd measurable_fst.fst).inter
      (measurableSet_lt measurable_fst.snd (measurable_snd.sub_const r))
  calc _ = ∫⁻ a, joint_step_measure x y ((fun p => (p, a)) ⁻¹' E) := lintegral_congr fun a => by
        rw [← product_interval_formula]; rfl
    _ = ∫⁻ p, volume (Prod.mk p ⁻¹' E) ∂joint_step_measure x y := by
        rw [← Measure.prod_apply_symm hE, Measure.prod_apply hE]
    _ = _ := lintegral_congr fun p => by
        have : Prod.mk p ⁻¹' E = Ioc (p.2 + r) p.1 := by
          ext; simp [E, lt_sub_iff_add_lt, and_comm]
        rw [this, Real.volume_Ioc, sub_sub]

theorem difference_memLp_two (x y : step_function_structure_entropy_decomposition_determinant L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (joint_step_measure x y) :=
  (fst_memLp_two_product_measure x y).sub (snd_memLp_two_product_measure x y)

theorem integrable_max_sub_r (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (joint_step_measure x y) :=
  (((difference_memLp_two x y).integrable (by norm_num)).sub (integrable_const r)).pos_part

theorem ofReal_bochner_eq_lintrop (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) :
    ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂joint_step_measure x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂joint_step_measure x y := by
  simp [ofReal_integral_eq_lintegral_ofReal (integrable_max_sub_r x y r)
    (ae_of_all _ fun _ => le_max_right _ _)]

theorem integrable_rel_step (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) :
    Integrable fun a => rel (x.step a) (y.step (a - r)) :=
  ⟨(rel_step_measurable x y r).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => rel_nonneg_modular_lattice_metric_3 _ _)).2 (by simp [lintro_rel_eq_lintrop_prod, ← ofReal_bochner_eq_lintrop])⟩

theorem nonneg_orthogonal_pair_lattice_steps_2 (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) : 0 ≤ cross_rel x y r :=
  integral_nonneg fun _ => rel_nonneg_modular_lattice_metric_3 _ _

theorem rel_sub_eq (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) :
    ENNReal.ofReal (cross_rel x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_rel_step x y r) (ae_of_all _ fun _ => rel_nonneg_modular_lattice_metric_3 _ _)

theorem eq_drop (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) : cross_rel x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂joint_step_measure x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (nonneg_orthogonal_pair_lattice_steps_2 x y r)
    (integral_nonneg fun p : ℝ × ℝ => le_max_right (p.1 - p.2 - r) 0),
    rel_sub_eq, lintro_rel_eq_lintrop_prod, ofReal_bochner_eq_lintrop]

theorem antitone_step_function_convergence_3 (x y : step_function_structure_entropy_decomposition_determinant L) : Antitone (cross_rel x y) := fun r s h => by
  rw [eq_drop, eq_drop]
  exact integral_mono (integrable_max_sub_r x y s) (integrable_max_sub_r x y r)
    fun p => max_le_max (by linarith) le_rfl

theorem lintrop_ofReal_sub_eq_sq_div_two (u : ℝ) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : 0 < r) => ENNReal.ofReal_of_nonpos (by linarith))]
    simp
  rw [max_eq_left hu, ← Ioc_union_Ioi_eq_Ioi hu,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : u < r) => ENNReal.ofReal_of_nonpos (by linarith)), lintegral_zero, add_zero,
    ← ofReal_integral_eq_lintegral_ofReal
      (by fun_prop : Continuous fun r : ℝ => u - r).integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
    ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp [integral_id]; ring_nf

theorem max_diff_sq_integrable (x y : step_function_structure_entropy_decomposition_determinant L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (joint_step_measure x y) :=
  (difference_memLp_two x y).pos_part.integrable_sq.div_const 2

theorem lintrop_eq_bochner_sq (x y : step_function_structure_entropy_decomposition_determinant L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (cross_rel x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂joint_step_measure x y) := by
  simp_rw [rel_sub_eq, lintro_rel_eq_lintrop_prod]
  rw [lintegral_lintegral_swap (by fun_prop), ofReal_integral_eq_lintegral_ofReal
    (max_diff_sq_integrable x y) (ae_of_all _ fun _ => by positivity)]
  simp_rw [lintrop_ofReal_sub_eq_sq_div_two]

theorem integrable_on (x y : step_function_structure_entropy_decomposition_determinant L) : IntegrableOn (cross_rel x y) (Ioi 0) :=
  ⟨(antitone_step_function_convergence_3 x y).measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (nonneg_orthogonal_pair_lattice_steps_2 x y))).2
      (by simp [lintrop_eq_bochner_sq])⟩

theorem integral_eq_bochner_sq (x y : step_function_structure_entropy_decomposition_determinant L) :
    ∫ r in Ioi (0:ℝ), cross_rel x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂joint_step_measure x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (nonneg_orthogonal_pair_lattice_steps_2 x y))
    (integral_nonneg fun _ => by positivity), ← lintrop_eq_bochner_sq,
    ofReal_integral_eq_lintegral_ofReal (integrable_on x y) (ae_of_all _ (nonneg_orthogonal_pair_lattice_steps_2 x y))]

theorem sq_eq_sum_integrals (x y : step_function_structure_entropy_decomposition_determinant L) :
    symmetric_distance_orthogonal_pair_lattice_steps x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), cross_rel x y r) + ∫ r in Ioi (0:ℝ), cross_rel y x r) := by
  rw [symmetric_distance_orthogonal_pair_lattice_steps, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (nonneg_orthogonal_pair_lattice_steps_2 x y r) (nonneg_orthogonal_pair_lattice_steps_2 y x r))),
    integral_add (integrable_on x y) (integrable_on y x)]

theorem sq_eq_integral_diff_sq (x y : step_function_structure_entropy_decomposition_determinant L) : symmetric_distance_orthogonal_pair_lattice_steps x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂joint_step_measure x y := by
  have hneg : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (joint_step_measure x y) :=
    ((snd_memLp_two_product_measure x y).sub (fst_memLp_two_product_measure x y)).pos_part.integrable_sq.div_const 2
  rw [sq_eq_sum_integrals, integral_eq_bochner_sq x y, integral_eq_bochner_sq y x, joint_measure_swap x y,
    integral_map measurable_swap.aemeasurable (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (max_diff_sq_integrable x y) hneg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  rcases le_total p.1 p.2 with h | h <;> simp [h] <;> ring

end entropy_decomposition_determinant.step_function_convergence
