module

public import Proofs.lattice_val_measure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.step_function_convergence
open valued_lattice step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

theorem joint_law_of_step_product (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    joint_step_measure x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have h := measureReal_union (μ := joint_step_measure x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, pair_measure_half_line, pair_measure_quadrant_formula] at h
  rw [rel, h, add_sub_cancel_right, ofReal_measureReal]

theorem measurable_shifted_rel (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) : Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => valued_lattice.val_monotone_modular_lattice_metric_2 (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step (a - r)) := fun a b h =>
    valued_lattice.val_monotone_modular_lattice_metric_2 (inf_le_inf (x.anti h) (y.anti (sub_le_sub_right h r)))
  exact m₁.measurable.sub m₂.measurable

theorem lintegral_shifted_rel_equals_product_measure (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) : ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂joint_step_measure x y := by
  have hs : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ≤ q.2.1 ∧ q.2.2 < q.1 - r} := by measurability
  have swap := (Measure.prod_apply (μ := volume) (ν := joint_step_measure x y) hs).symm.trans (Measure.prod_apply_symm hs)
  simp only [← joint_law_of_step_product]
  refine swap.trans (lintegral_congr fun p => ?_)
  rw [show p.1 - p.2 - r = p.1 - (p.2 + r) by ring, ← Real.volume_Ioc]
  congr 1
  ext a
  simp [and_comm, lt_sub_iff_add_lt]

theorem difference_memLp_two (x y : step_function_structure_entropy_decomposition_determinant L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (joint_step_measure x y) :=
  (fst_memLp2_coupling x y).sub (snd_memLp2_coupling x y)

theorem relu_integrable_gaussian (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (joint_step_measure x y) :=
  (((difference_memLp_two x y).integrable one_le_two).sub (integrable_const r)).pos_part

theorem ofReal_integral_eq_lintegral_positive_part (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) : ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂joint_step_measure x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂joint_step_measure x y := by
  rw [ofReal_integral_eq_lintegral_ofReal (relu_integrable_gaussian x y r) (.of_forall fun p => le_max_right _ _)]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left]

theorem rel_of_step_functions_integrable (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) : Integrable fun a => rel (x.step a) (y.step (a - r)) := by
  refine ⟨(measurable_shifted_rel x y r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun a => rel_nonneg_modular_lattice_metric_2 _ _), lintegral_shifted_rel_equals_product_measure, ← ofReal_integral_eq_lintegral_positive_part]
  exact ENNReal.ofReal_lt_top

theorem distance_nonneg_orthogonal_pair_lattice_steps (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) : 0 ≤ cross_rel x y r := integral_nonneg fun _ => rel_nonneg_modular_lattice_metric_2 _ _

theorem rel_scaled_eq (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) :
    ENNReal.ofReal (cross_rel x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (rel_of_step_functions_integrable x y r) (.of_forall fun _ => rel_nonneg_modular_lattice_metric_2 _ _)

theorem dist_eq_drop (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) : cross_rel x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂joint_step_measure x y := by
  refine (ENNReal.ofReal_eq_ofReal_iff (distance_nonneg_orthogonal_pair_lattice_steps x y r) (integral_nonneg fun p => le_max_right _ _)).1 ?_
  rw [rel_scaled_eq, lintegral_shifted_rel_equals_product_measure]
  exact (ofReal_integral_eq_lintegral_positive_part x y r).symm

theorem pair_function_antitone (x y : step_function_structure_entropy_decomposition_determinant L) : Antitone (cross_rel x y) := fun r r' h =>
  integral_mono (rel_of_step_functions_integrable x y r') (rel_of_step_functions_integrable x y r) fun a =>
    rel_antimono_right _ (y.anti (sub_le_sub_left h a))

theorem lintegral_ofReal_sub_eq_max_sq (u : ℝ) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  have cut : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ∫⁻ r in Ioc (0:ℝ) (max u 0), ENNReal.ofReal (u - r) := by
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_right u 0), lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      setLIntegral_eq_zero measurableSet_Ioi, add_zero]
    exact fun r hr => ENNReal.ofReal_of_nonpos (sub_nonpos.2 ((le_max_left u 0).trans (le_of_lt hr)))
  rcases le_total u 0 with h | h
  · simp [cut, h]
  · rw [cut, max_eq_left h, ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
      ← intervalIntegral.integral_of_le h]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    ring

theorem max_diff_sq_integrable (x y : step_function_structure_entropy_decomposition_determinant L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (joint_step_measure x y) :=
  (difference_memLp_two x y).pos_part.integrable_sq.div_const 2

theorem lintegral_eq_ofReal_integral (x y : step_function_structure_entropy_decomposition_determinant L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (cross_rel x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂joint_step_measure x y) := by
  simp only [rel_scaled_eq, lintegral_shifted_rel_equals_product_measure]
  rw [lintegral_lintegral_swap (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal (max_diff_sq_integrable x y) (.of_forall fun p => by positivity)]
  simp only [lintegral_ofReal_sub_eq_max_sq]

theorem integrable_on_positive_reals_of_pair_function (x y : step_function_structure_entropy_decomposition_determinant L) : IntegrableOn (cross_rel x y) (Ioi 0) := by
  refine ⟨(pair_function_antitone x y).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (distance_nonneg_orthogonal_pair_lattice_steps x y)), lintegral_eq_ofReal_integral]
  exact ENNReal.ofReal_lt_top

theorem integral_equals_measure_of_max_diff (x y : step_function_structure_entropy_decomposition_determinant L) :
    ∫ r in Ioi (0:ℝ), cross_rel x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂joint_step_measure x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (distance_nonneg_orthogonal_pair_lattice_steps x y)) (integral_nonneg fun p => by positivity),
    ← lintegral_eq_ofReal_integral, ofReal_integral_eq_lintegral_ofReal (integrable_on_positive_reals_of_pair_function x y) (.of_forall (distance_nonneg_orthogonal_pair_lattice_steps x y))]

theorem squared_distance_as_two_integrals (x y : step_function_structure_entropy_decomposition_determinant L) :
    symmetric_distance_orthogonal_pair_lattice_steps x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), cross_rel x y r) + ∫ r in Ioi (0:ℝ), cross_rel y x r) := by
  rw [symmetric_distance_orthogonal_pair_lattice_steps, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (distance_nonneg_orthogonal_pair_lattice_steps _ _ _) (distance_nonneg_orthogonal_pair_lattice_steps _ _ _))),
    integral_add (integrable_on_positive_reals_of_pair_function x y) (integrable_on_positive_reals_of_pair_function y x)]

theorem squared_distance_integral_identity (x y : step_function_structure_entropy_decomposition_determinant L) : symmetric_distance_orthogonal_pair_lattice_steps x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂joint_step_measure x y := by
  have int := max_diff_sq_integrable y x
  rw [pair_measure_swap x y] at int
  have pair_snd_has_int_bound : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (joint_step_measure x y) := int.comp_measurable measurable_swap
  rw [squared_distance_as_two_integrals, integral_equals_measure_of_max_diff, integral_equals_measure_of_max_diff, pair_measure_swap x y, integral_map (by fun_prop) (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (max_diff_sq_integrable x y) pair_snd_has_int_bound, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  rcases le_total p.1 p.2 with h | h
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring

end entropy_decomposition_determinant.step_function_convergence
