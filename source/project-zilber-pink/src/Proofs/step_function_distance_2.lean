module

public import Proofs.joint_step_measure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.step_function_convergence
open valued_lattice step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

theorem symmetric_distance_nonnegative (x y : step_function_structure_entropy_decomposition_determinant L) : 0 ≤ symmetric_distance_orthogonal_pair_lattice_steps x y := Real.sqrt_nonneg _

theorem shift_distance_zero {x y : step_function_structure_entropy_decomposition_determinant L} {r : ℝ} (h : ∀ a, x.step a ≤ y.step (a - r)) : cross_rel x y r = 0 := by
  simp [step_function_structure_entropy_decomposition_determinant.cross_rel, valued_lattice.rel_zero_of_le (h _)]

theorem self_distance_zero (x : step_function_structure_entropy_decomposition_determinant L) : symmetric_distance_orthogonal_pair_lattice_steps x x = 0 := by
  rw [symmetric_distance_orthogonal_pair_lattice_steps, setIntegral_eq_zero_of_forall_eq_zero fun r (hr : r ∈ Ioi 0) => by
    rw [shift_distance_zero fun a => x.anti (by linarith [mem_Ioi.1 hr] : a - r ≤ a), add_zero]]
  simp

theorem shift_distance_triangle_step_function_convergence (x y z : step_function_structure_entropy_decomposition_determinant L) (r r' : ℝ) : cross_rel x z (r + r') ≤ cross_rel x y r + cross_rel y z r' := by
  have h2 := (integrable_rel_step y z r').comp_sub_right r
  unfold step_function_structure_entropy_decomposition_determinant.cross_rel
  rw [← integral_sub_right_eq_self (fun a => valued_lattice.rel (y.step a) (z.step (a - r'))) r,
    ← integral_add (integrable_rel_step x y r) h2]
  refine integral_mono (integrable_rel_step x z _) ((integrable_rel_step x y r).add h2) fun a => ?_
  simpa only [sub_sub] using valued_lattice.rel_triangle_ineq (x.step a) (y.step (a - r)) (z.step (a - r - r'))

theorem shift_distance_integral_convexity (x y z : step_function_structure_entropy_decomposition_determinant L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), cross_rel x z r ≤
      s⁻¹ * (∫ r in Ioi (0:ℝ), cross_rel x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), cross_rel y z r := by
  have key : ∀ (u v : step_function_structure_entropy_decomposition_determinant L) {c : ℝ}, 0 < c →
      ∫ r in Ioi (0:ℝ), cross_rel u v (c * r) = c⁻¹ * ∫ r in Ioi (0:ℝ), cross_rel u v r := fun u v c hc => by
    rw [integral_comp_mul_left_Ioi (cross_rel u v) 0 hc, mul_zero, smul_eq_mul]
  have int : ∀ (u v : step_function_structure_entropy_decomposition_determinant L) {c : ℝ}, 0 < c → IntegrableOn (fun r => cross_rel u v (c * r)) (Ioi 0) :=
    fun u v c hc => (integrableOn_Ioi_comp_mul_left_iff (cross_rel u v) 0 hc).2 (by
      simpa using integrable_on u v)
  rw [← key x y hs, ← key y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine setIntegral_mono (integrable_on x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have e := shift_distance_triangle_step_function_convergence x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at e

theorem distance_convexity (x y z : step_function_structure_entropy_decomposition_determinant L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    symmetric_distance_orthogonal_pair_lattice_steps x z ^ 2 ≤ s⁻¹ * symmetric_distance_orthogonal_pair_lattice_steps x y ^ 2 + t⁻¹ * symmetric_distance_orthogonal_pair_lattice_steps y z ^ 2 := by
  simp only [sq_eq_sum_integrals]
  linarith [shift_distance_integral_convexity x y z hs ht h, shift_distance_integral_convexity z y x ht hs (by linarith)]

private theorem zero_distance_step_domination {x y : step_function_structure_entropy_decomposition_determinant L} (h : symmetric_distance_orthogonal_pair_lattice_steps x y = 0) (a : ℝ) : x.step a ≤ y.step a := by
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun p : ℝ × ℝ => (p.1 - p.2) ^ 2)
    (fun p => sq_nonneg _) (difference_memLp_two x y).integrable_sq).1 (by rw [← sq_eq_integral_diff_sq, h]; norm_num)
  have hd : joint_step_measure x y (Ici a ×ˢ Iio a) = 0 := measure_mono_null (fun p hp =>
    (pow_pos (sub_pos.2 (lt_of_lt_of_le hp.2 hp.1)) 2).ne') (ae_iff.1 hae)
  exact valued_lattice.le_of_rel_nonpos_modular_lattice_metric_3 (ENNReal.ofReal_eq_zero.1 ((product_interval_formula x y a a).symm.trans hd))

theorem eq_of_dist_zero {x y : step_function_structure_entropy_decomposition_determinant L} (h : symmetric_distance_orthogonal_pair_lattice_steps x y = 0) : x = y :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => le_antisymm (zero_distance_step_domination h a)
    (zero_distance_step_domination (by simpa only [symmetric_distance_orthogonal_pair_lattice_steps, add_comm] using h) a))

theorem triangle_inequality_metric (x y z : step_function_structure_entropy_decomposition_determinant L) : symmetric_distance_orthogonal_pair_lattice_steps x z ≤ symmetric_distance_orthogonal_pair_lattice_steps x y + symmetric_distance_orthogonal_pair_lattice_steps y z := by
  rcases (symmetric_distance_nonnegative x y).eq_or_lt with h0 | ha
  · simp [eq_of_dist_zero h0.symm, self_distance_zero]
  rcases (symmetric_distance_nonnegative y z).eq_or_lt with h0 | hb
  · simp [eq_of_dist_zero h0.symm, self_distance_zero]
  have hab := add_pos ha hb
  have key := distance_convexity x y z (div_pos ha hab) (div_pos hb hab) (by field_simp)
  rw [inv_div, inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div, sq (symmetric_distance_orthogonal_pair_lattice_steps x y), sq (symmetric_distance_orthogonal_pair_lattice_steps y z),
    ← mul_assoc, ← mul_assoc, mul_div_cancel_right₀ _ ha.ne', mul_div_cancel_right₀ _ hb.ne'] at key
  nlinarith [symmetric_distance_nonnegative x z]

theorem measurable_step_distance (x y : step_function_structure_entropy_decomposition_determinant L) : Measurable fun a => D1_lt_d (x.step a) (y.step a) := by
  simpa only [dist_eq_rel_add, sub_zero, Pi.add_def] using (rel_step_measurable x y 0).add (rel_step_measurable y x 0)

private theorem ennreal_ofReal_abs_decomposition (u : ℝ) :
    ENNReal.ofReal |u| = ENNReal.ofReal u + ENNReal.ofReal (-u) := by
  rcases le_total 0 u with h | h <;>
    simp [h, abs_of_nonneg, abs_of_nonpos, ENNReal.ofReal_of_nonpos]

theorem lintegral_step_distance_change_of_variables (x y : step_function_structure_entropy_decomposition_determinant L) :
    ∫⁻ a, ENNReal.ofReal (D1_lt_d (x.step a) (y.step a)) =
      ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂joint_step_measure x y := by
  have e1 := lintro_rel_eq_lintrop_prod x y 0
  have e2 := lintro_rel_eq_lintrop_prod y x 0
  have h0 := rel_step_measurable x y 0
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 - p.2) :=
    (measurable_fst.sub measurable_snd).ennreal_ofReal
  simp only [sub_zero] at e1 e2 h0
  rw [joint_measure_swap, lintegral_map hm measurable_swap] at e2
  simp_rw [dist_eq_rel_add, ennreal_ofReal_abs_decomposition, ENNReal.ofReal_add (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _) (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _)]
  rw [lintegral_add_left h0.ennreal_ofReal, lintegral_add_left hm, e1, e2]
  simp only [Prod.fst_swap, Prod.snd_swap, neg_sub]

theorem integrable_step_distance (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable fun a => D1_lt_d (x.step a) (y.step a) := by
  exact ((integrable_rel_step x y 0).add (integrable_rel_step y x 0)).congr
    (.of_forall fun a => by simp [dist_eq_rel_add])

theorem integral_step_distance_change_of_variables (x y : step_function_structure_entropy_decomposition_determinant L) : ∫ a, D1_lt_d (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂joint_step_measure x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => dist_nonneg_modular_lattice_metric _ _)
      (measurable_step_distance x y).aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun p : ℝ × ℝ => abs_nonneg (p.1 - p.2)) (by fun_prop), lintegral_step_distance_change_of_variables]

theorem cauchy_schwarz_finite_measure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hm : 0 < μ.real univ := measureReal_univ_pos
  set m := μ.real univ
  set I := ∫ ω, f ω ∂μ
  have hA := hf.integrable_sq.const_mul (m ^ 2)
  have hB := (hf.integrable one_le_two).const_mul (2 * m * I)
  have key : 0 ≤ ∫ ω, m ^ 2 * f ω ^ 2 - 2 * m * I * f ω + I ^ 2 ∂μ :=
    integral_nonneg fun ω => by rw [Pi.zero_apply]; nlinarith [sq_nonneg (m * f ω - I)]
  rw [integral_add (f := fun ω => m ^ 2 * f ω ^ 2 - 2 * m * I * f ω) (hA.sub hB)
    (integrable_const _), integral_sub hA hB, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul] at key
  nlinarith

theorem integral_step_distance_bound (x y : step_function_structure_entropy_decomposition_determinant L) : ∫ a, D1_lt_d (x.step a) (y.step a) ≤ √(lift_sum_formula L) * symmetric_distance_orthogonal_pair_lattice_steps x y := by
  have h := cauchy_schwarz_finite_measure (difference_memLp_two x y).norm
  simp only [Real.norm_eq_abs, sq_abs, product_measure_real_univ_eq_base] at h
  rw [← sq_eq_integral_diff_sq] at h
  rw [← Real.sqrt_sq (symmetric_distance_nonnegative x y), ← Real.sqrt_mul valued_complete_lattice.weighted_sum_nonnegativity, integral_step_distance_change_of_variables]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

end entropy_decomposition_determinant.step_function_convergence
