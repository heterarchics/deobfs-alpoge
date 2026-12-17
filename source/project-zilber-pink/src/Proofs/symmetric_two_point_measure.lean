module
public import Proofs.step_function_convolution_3
public import Proofs.orthogonal_pair_moments
public import Proofs.lattice_step_truncation_bounds

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

def threshold_select_pair (c : ℝ) : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))

theorem symmetric_two_point_measure_formula (c : ℝ) (s : Set ℝ) : threshold_select_pair c s = (s.indicator 1 c + s.indicator 1 (-c)) / 2 := by
  rw [threshold_select_pair, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply, Measure.dirac_apply, smul_eq_mul,
    one_div, ENNReal.div_eq_inv_mul]

instance (c : ℝ) : IsProbabilityMeasure (threshold_select_pair c) :=
  ⟨by simp only [symmetric_two_point_measure_formula, indicator_univ, Pi.one_apply]
      rw [one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]⟩

theorem symmetric_two_point_cdf (c a : ℝ) :
    (threshold_select_pair c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  simp only [measureReal_def, symmetric_two_point_measure_formula, indicator_apply, mem_Ici, Pi.one_apply]
  split_ifs <;> norm_num [ENNReal.toReal_div]

def unit_factor_two (S : L) : step_function_structure_entropy_decomposition_determinant L := (lift_equiv S).translate_step (-(1 / 2))

theorem step_of_transform_eval (S : L) (a : ℝ) : (unit_factor_two S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [unit_factor_two, shift_step_eq_translate, indicator_step_value]
  split_ifs <;> first | rfl | (exfalso; linarith)

theorem transform_satisfies_box_condition_at_half (S : L) : bounded_support_step (unit_factor_two S) (1 / 2) :=
  ⟨fun a ha => by rw [step_of_transform_eval, ite_eq_left ha],
    fun a ha => by rw [step_of_transform_eval, ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 ha)]⟩

theorem shifted_step_function_one_point_lattice_measure_convolution_3 (z : step_function_structure_entropy_decomposition_determinant L) (S : L) : fin_sum_inclusion z (unit_factor_two S) = fin_sum_inclusion z (lift_equiv S) - z.step_mean / 2 := by
  rw [unit_factor_two, pairing_add_const_left]; ring

theorem transform_pair_meets_condition {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    is_orthogonal_at_level (unit_factor_two S) (unit_factor_two T) U := by
  show fin_sum_inclusion (lift_equiv U) (unit_factor_two S) + fin_sum_inclusion (lift_equiv U) (unit_factor_two T) = 0
  rw [shifted_step_function_one_point_lattice_measure_convolution_3, shifted_step_function_one_point_lattice_measure_convolution_3, pairing_of_L_eq_inf_val, pairing_of_L_eq_inf_val, step_mean_eq_val, hS, hT]; ring

variable (hm : lift_sum_formula L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem transform_is_zero : (unit_factor_two S).step_mean = 0 := by
  rw [unit_factor_two, shift_mean_adds_constant, step_mean_eq_val, hS, hm]; norm_num

theorem transform_distance_formula_one_point_lattice_measure_convolution (hT : val T = 1 / 2) : fin_sum_inclusion (unit_factor_two S) (unit_factor_two T) = val (S ⊓ T) - 1 / 4 := by
  rw [shifted_step_function_one_point_lattice_measure_convolution_3, transform_is_zero hm hS, unit_factor_two, mean_shift_linearity, pairing_of_L_eq_inf_val, step_mean_eq_val, hT]; ring

theorem transform_is_half : p_adic_norm_formula (unit_factor_two S) = 1 / 2 := by
  have h := transform_distance_formula_one_point_lattice_measure_convolution hm hS hS
  have h0 : 0 ≤ p_adic_norm_formula (unit_factor_two S) := dist_nonneg
  rw [norm_sq_eq_sq_norm, inf_idem, hS] at h
  rw [← Real.sqrt_sq h0, h,
    show (1 / 2 - 1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem transform_disjoint_meets_condition (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : is_orthogonal_pair (unit_factor_two S) (unit_factor_two T) := by
  show unit_factor_two S ⊞₂ unit_factor_two T = 0
  refine antipodal_converse (by rw [transform_is_half hm hT, transform_is_half hm hS]) ?_
  rw [transform_distance_formula_one_point_lattice_measure_convolution hm hS hT, h, valued_complete_lattice.val_bot, transform_is_half hm hS]; norm_num

theorem transform_eq_half : (unit_factor_two S).measure_m_equals_opaque_constant = threshold_select_pair (1 / 2) := by
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, real_icI_eq_val_step, symmetric_two_point_cdf, step_of_transform_eval]
  have htop : val (⊤ : L) = 1 := hm
  split_ifs <;> first | (exfalso; linarith) | norm_num [htop, hS, valued_complete_lattice.val_bot]

omit hm hS

theorem scalar_mul_scales {x : step_function_structure_entropy_decomposition_determinant L} {r : ℝ} (hx : x.measure_m_equals_opaque_constant = threshold_select_pair r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).measure_m_equals_opaque_constant = threshold_select_pair (c * r) := by
  rw [scalar_mul_orthogonal_pair_lattice_steps, hx, threshold_select_pair, threshold_select_pair, Measure.map_smul, Measure.map_add, Measure.map_dirac, Measure.map_dirac]
  · simp only [mul_neg]
  all_goals fun_prop

theorem bounded_support_step.box {x y : step_function_structure_entropy_decomposition_determinant L} {R R' : ℝ} (hx : bounded_support_step x R) (hy : bounded_support_step y R') : bounded_support_step (x ⊞₂ y) (R + R') := by
  rw [bounded_iff_step_between_constants] at hx hy ⊢
  have key (s t : ℝ) : (const s : step_function_structure_entropy_decomposition_determinant L) ⊞₂ const t = const (s + t) := by
    rw [convolution_with_constant]; ext a; simp only [shift_step_eq_translate, const_step_eq_ite, sub_le_iff_le_add]
  have lo : const (-R) ⊞₂ const (-R') ≤ x ⊞₂ y := sup_convolution_monotone hx.1 hy.1
  have hi : x ⊞₂ y ≤ const R ⊞₂ const R' := sup_convolution_monotone hx.2 hy.2
  rw [key, ← neg_add] at lo; rw [key] at hi
  exact ⟨lo, hi⟩

theorem bounded_support_step.map_step_function {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight) (ht) {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hx : bounded_support_step x R) :
    bounded_support_step (map_step_function f boolean_component_weight ht x) R :=
  ⟨fun a ha => by rw [map_step_eq_apply, hx.low a ha, ht],
    fun a ha => by rw [map_step_eq_apply, hx.high a ha, f_maps_bot_to_bot_orthogonal_pair_lattice_steps f boolean_component_weight]⟩

theorem step_real_interval_eq (x : step_function_structure_entropy_decomposition_determinant L) {a b : ℝ} (h : a ≤ b) : x.measure_m_equals_opaque_constant.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, real_icI_eq_val_step, real_icI_eq_val_step]
end entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
