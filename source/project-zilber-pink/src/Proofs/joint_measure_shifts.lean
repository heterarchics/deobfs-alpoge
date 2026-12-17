module

public import Proofs.lattice_valuation_measure
public import Proofs.sup_convolution_approximation

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant

namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

private theorem shift_both_coords (x y : step_function_structure_entropy_decomposition_determinant L) (c d : ℝ) :
    joint_step_measure (x.translate_step c) (y.translate_step d) = (joint_step_measure x y).map fun p => (p.1 + c, p.2 + d) := by
  apply joint_measure_uniqueness; intro a b
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    shift_step_eq_translate, shift_step_eq_translate, ← joint_cdf_quadrant_formula]
  congr 1; ext p; simp [Prod.le_def]

theorem shift_first_coord (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    joint_step_measure (x.translate_step c) y = (joint_step_measure x y).map fun p => (p.1 + c, p.2) := by
  simpa only [step_zero_eq_self, add_zero] using shift_both_coords x y c 0

private theorem measurable_p_norm (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem step_function_transforms_first_coord (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    joint_step_measure (lift_equiv (x.step a)) y = (joint_step_measure x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) := by
  apply joint_measure_uniqueness; intro s b
  rw [map_measureReal_apply ((measurable_p_norm a measurable_const measurable_const).prodMk
    measurable_snd) (measurableSet_Ici.prod measurableSet_Ici), indicator_step_value]
  split_ifs with h0 h1
  on_goal 1 => rw [top_inf_eq, ← joint_measure_marginal_snd x y b]; congr 1
  on_goal 2 => rw [← joint_cdf_quadrant_formula]; congr 1
  on_goal 3 => rw [bot_inf_eq, valued_complete_lattice.val_bot]; refine (congrArg _ ?_).trans measureReal_empty
  all_goals ext p; simp only [mem_preimage, mem_prod, mem_Ici, mem_univ, mem_empty_iff_false]
  all_goals split_ifs <;> grind

theorem x_mean_via_measure (x y : step_function_structure_entropy_decomposition_determinant L) : x.step_mean = ∫ p, p.1 ∂joint_step_measure x y := by
  rw [step_mean, ← joint_measure_fst_marginal_eq x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem y_mean_via_measure (x y : step_function_structure_entropy_decomposition_determinant L) : y.step_mean = ∫ p, p.2 ∂joint_step_measure x y := by
  rw [step_mean, ← product_measure_snd_eq_second x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem pair_fst_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.1) (joint_step_measure x y) :=
  (fst_memLp_two_product_measure x y).integrable (by norm_num)
theorem pair_snd_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.2) (joint_step_measure x y) :=
  (snd_memLp_two_product_measure x y).integrable (by norm_num)
theorem product_coords_integrable (x y : step_function_structure_entropy_decomposition_determinant L) :
    Integrable (fun p : ℝ × ℝ => p.1 * p.2) (joint_step_measure x y) :=
  (fst_memLp_two_product_measure x y).integrable_mul (snd_memLp_two_product_measure x y)

theorem mean_shift_linearity (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : fin_sum_inclusion (x.translate_step c) y = fin_sum_inclusion x y + c * y.step_mean := by
  rw [invariant_2, invariant_2, shift_first_coord, integral_map (by fun_prop) (by fun_prop)]
  simp [add_mul, integral_add (product_coords_integrable x y) ((pair_snd_integrable x y).const_mul c),
    integral_const_mul, ← y_mean_via_measure x]

theorem pairing_add_const_left (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : fin_sum_inclusion x (y.translate_step c) = fin_sum_inclusion x y + c * x.step_mean := by
  rw [hermitian_trace_form_symmetric, mean_shift_linearity, hermitian_trace_form_symmetric]

theorem zero_shift_eq_const (c : ℝ) : (0 : step_function_structure_entropy_decomposition_determinant L).translate_step c = const c :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by simp only [shift_step_eq_translate, zero_step_in_distinguished_subset, const_step_eq_ite, sub_nonpos])

theorem pairing_const_left (c : ℝ) (y : step_function_structure_entropy_decomposition_determinant L) : fin_sum_inclusion (const c) y = c * y.step_mean := by
  rw [← zero_shift_eq_const, mean_shift_linearity, zero_cone_shift_subtraction_properties, zero_add]

theorem shift_mean_adds_constant (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : (x.translate_step c).step_mean = x.step_mean + c * lift_sum_formula L := by
  rw [x_mean_via_measure _ x, shift_first_coord, integral_map (by fun_prop) (by fun_prop)]
  simp [integral_add (pair_fst_integrable x x) (integrable_const c), product_measure_real_univ_eq_base, ← x_mean_via_measure, mul_comm]

theorem support_bounded_ae_in_interval {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.measure_m_equals_opaque_constant, a ∈ Icc (-R) R := by
  have hlo : x.measure_m_equals_opaque_constant (Iio (-R)) = 0 := by
    rw [← measureReal_eq_zero_iff, real_iio_eq_total_minus_step, h₁]; simp [lift_sum_formula]
  have bound_monotone_exponent : ∀ a > R, x.measure_m_equals_opaque_constant (Ici a) = 0 := fun a ha => by
    rw [← measureReal_eq_zero_iff, real_icI_eq_val_step, h₂ a ha, valued_complete_lattice.val_bot]
  have hhi : x.measure_m_equals_opaque_constant (Ioi R) = 0 := by
    refine measure_mono_null (fun a (h : R < a) => ?_)
      (measure_iUnion_null fun n : ℕ => bound_monotone_exponent (R + 1 / (n + 1))
        (lt_add_of_pos_right R (by positivity)))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  refine ae_iff.2 (measure_mono_null (fun a ha => ?_) (measure_union_null hlo hhi))
  simpa only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, mem_Icc, not_and_or, not_le] using ha

theorem rho_uniform_decomposition (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : (t • x).step_mean = t * x.step_mean := by
  rw [smul_eq_smul_def, x_mean_via_measure _ (scaling 1 x), scaled_product_measure, integral_map (by fun_prop) (by fun_prop)]
  simp only [integral_const_mul, ← x_mean_via_measure]

theorem pairing_step_integral_formula (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    fin_sum_inclusion (lift_equiv (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂joint_step_measure x y := by
  rw [invariant_2, step_function_transforms_first_coord, integral_map
    ((measurable_p_norm a measurable_const measurable_const).prodMk measurable_snd).aemeasurable
    (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem step_one_recovers_element (S : L) : (lift_equiv S).step 1 = S :=
  step_eq_self_when_a_in_zero_one S one_pos le_rfl

theorem pairing_step_inf_val (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    fin_sum_inclusion (lift_equiv (x.step a)) (lift_equiv (y.step b)) = val (x.step a ⊓ y.step b) := by
  rw [pairing_step_integral_formula, joint_measure_swap (lift_equiv (y.step b)) x, step_function_transforms_first_coord,
    integral_map measurable_swap.aemeasurable
      (by exact (measurable_p_norm a measurable_snd measurable_const).aestronglyMeasurable),
    integral_map ((measurable_p_norm b measurable_const measurable_const).prodMk
      measurable_snd).aemeasurable (by exact ((measurable_p_norm a measurable_snd
        measurable_const).comp measurable_swap).aestronglyMeasurable), inf_comm, ← joint_cdf_quadrant_formula,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1; ext p; by_cases a ≤ p.2 <;> by_cases b ≤ p.1 <;> simp [indicator, Prod.le_def, *]

theorem pairing_of_L_eq_inf_val (S T : L) : fin_sum_inclusion (lift_equiv S) (lift_equiv T) = val (S ⊓ T) := by
  simpa only [step_one_recovers_element] using pairing_step_inf_val (lift_equiv S) (lift_equiv T) 1 1

theorem step_top_eq_const_one : lift_equiv (⊤ : L) = const 1 :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by
    rw [indicator_step_value, const_step_eq_ite]; split_ifs <;> first | rfl | (exfalso; linarith))

theorem step_bot_eq_zero : lift_equiv (⊥ : L) = 0 :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by rw [indicator_step_value, zero_step_in_distinguished_subset]; split_ifs <;> rfl)

theorem step_mean_eq_val (S : L) : (lift_equiv S).step_mean = val S := by
  rw [← one_mul (lift_equiv S).step_mean, ← pairing_const_left, ← step_top_eq_const_one, pairing_of_L_eq_inf_val, top_inf_eq]

theorem F_map_mean_zero : (0 : step_function_structure_entropy_decomposition_determinant L).step_mean = 0 := by rw [← step_bot_eq_zero, step_mean_eq_val, valued_complete_lattice.val_bot]

theorem mass_const (c : ℝ) : (const c : step_function_structure_entropy_decomposition_determinant L).step_mean = c * lift_sum_formula L := by
  rw [← zero_shift_eq_const, shift_mean_adds_constant, F_map_mean_zero, zero_add]

theorem step_second_moment_eq_val (S : L) : p_adic_norm_formula (lift_equiv S) ^ 2 = val S := by
  rw [← norm_sq_eq_sq_norm, pairing_of_L_eq_inf_val, inf_idem]

theorem second_moment_as_integral (x : step_function_structure_entropy_decomposition_determinant L) : p_adic_norm_formula x ^ 2 = ∫ a, a ^ 2 ∂x.measure_m_equals_opaque_constant := by
  rw [← norm_sq_eq_sq_norm, invariant_2, joint_measure_diagonal, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem map_preserves_measure {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight) (ht) (x : step_function_structure_entropy_decomposition_determinant L) :
    (map_step_function f boolean_component_weight ht x).measure_m_equals_opaque_constant = x.measure_m_equals_opaque_constant :=
  marginal_measure_uniqueness _ fun a => by rw [real_icI_eq_val_step, map_step_eq_apply, boolean_component_weight]

theorem map_preserves_mean {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight) (ht) (x : step_function_structure_entropy_decomposition_determinant L) :
    (map_step_function f boolean_component_weight ht x).step_mean = x.step_mean := by
  simp only [step_mean, map_preserves_measure]

theorem map_preserves_distance_orthogonal_pair_lattice_steps_3 {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight) (ht)
    (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : step_function_structure_entropy_decomposition_determinant L) : dist (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) = dist x y := by
  have hl : joint_step_measure (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) = joint_step_measure x y :=
    joint_measure_uniqueness _ _ fun a b => by rw [joint_cdf_quadrant_formula, map_step_eq_apply, map_step_eq_apply, ← hi, boolean_component_weight]
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, integral_distance_squared_formula, integral_distance_squared_formula, hl]

theorem dist_preserved_under_step_map (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : dist (x.translate_step c) (y.translate_step c) = dist x y := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, integral_distance_squared_formula, integral_distance_squared_formula, shift_both_coords,
    integral_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; ring

theorem step_bounded_by_radius {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    p_adic_norm_formula x ^ 2 ≤ R ^ 2 * lift_sum_formula L := by
  rw [second_moment_as_integral]
  calc ∫ a, a ^ 2 ∂x.measure_m_equals_opaque_constant ≤ ∫ _, R ^ 2 ∂x.measure_m_equals_opaque_constant :=
        integral_mono_ae (identity_memLp_two x).integrable_sq (integrable_const _)
          ((support_bounded_ae_in_interval h₁ h₂).mono fun a ha => sq_le_sq' ha.1 ha.2)
    _ = R ^ 2 * lift_sum_formula L := by rw [integral_const, marginal_total_mass, smul_eq_mul, mul_comm]

private theorem integrable_sign_function (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (joint_step_measure x y)) := by
  refine Integrable.mono' (((pair_snd_integrable x y).norm).comp_snd _) ?_ ?_
  · exact (Measurable.ite (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd) measurable_const).aestronglyMeasurable
  · refine Eventually.of_forall fun q => ?_
    split_ifs <;> simp

theorem interval_integrable_step_composition_orthogonal_pair_lattice_steps_3 (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    IntervalIntegrable (fun c => fin_sum_inclusion (lift_equiv (x.step c)) y) volume a b := by
  rw [intervalIntegrable_iff]
  simp_rw [pairing_step_integral_formula]
  exact (integrable_sign_function x y (a ⊓ b) (a ⊔ b)).integral_prod_left

theorem step_integral_formula_orthogonal_pair_lattice_steps_2 {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤)
    (h₂ : ∀ a > R, x.step a = ⊥)
    (y : step_function_structure_entropy_decomposition_determinant L) : fin_sum_inclusion x y = -R * y.step_mean + ∫ a in -R..R, fin_sum_inclusion (lift_equiv (x.step a)) y := by
  have hae : ∀ᵐ p ∂joint_step_measure x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [joint_measure_fst_marginal_eq]; exact support_bounded_ae_in_interval h₁ h₂)
  have opaque_X_property_from_group_data : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-R) R →
      ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    intro p hp
    have : (fun a : ℝ => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      funext a; simp [indicator, mem_Iic]
    rw [this, integral_indicator_const _ measurableSet_Iic,
      measureReal_restrict_apply measurableSet_Iic,
      Iic_inter_Ioc_of_le hp.2, Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_of_le (by linarith)]
  simp_rw [pairing_step_integral_formula]
  rw [integral_integral_swap (f := fun a (p : ℝ × ℝ) => if a ≤ p.1 then p.2 else 0)
    (integrable_sign_function x y (-R) R), integral_congr_ae (hae.mono fun p hp => opaque_X_property_from_group_data p hp),
    integral_add (product_coords_integrable x y) ((pair_snd_integrable x y).const_mul R),
    integral_const_mul, ← y_mean_via_measure, invariant_2]
  ring

end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
