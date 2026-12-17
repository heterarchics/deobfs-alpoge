module

public import Proofs.step_function_infimum
public import Proofs.measure_valuation_moments
public import Proofs.monotone_map_step_bounds

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

def threshold_select_pair (c : ℝ) : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))

theorem symmetric_two_point_measure_apply (c : ℝ) (s : Set ℝ) : threshold_select_pair c s = (s.indicator 1 c + s.indicator 1 (-c)) / 2 := by
  simp [threshold_select_pair, ENNReal.div_eq_inv_mul, mul_add]

instance (c : ℝ) : IsProbabilityMeasure (threshold_select_pair c) :=
  ⟨by rw [symmetric_two_point_measure_apply, indicator_univ, Pi.one_apply, Pi.one_apply, one_add_one_eq_two,
    ENNReal.div_self (by simp) (by simp)]⟩

theorem symmetric_two_point_measure_cdf (c a : ℝ) :
    (threshold_select_pair c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  rw [Measure.real, symmetric_two_point_measure_apply]
  by_cases h : a ≤ c <;> by_cases h' : a ≤ -c <;> simp [h, h', one_add_one_eq_two, ENNReal.div_self]

def sup_icIci_family (S : L) : step_function_structure_entropy_decomposition_determinant L := (is_unit_of_is_unit_submodule S).is_unit_translation (-(1 / 2))

theorem shifted_step_function_eval (S : L) (a : ℝ) : (sup_icIci_family S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [sup_icIci_family, shift_step_eq_translate, indicator_step_eq_ite]
  congr 1
  · exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  · congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩

theorem shifted_step_function_low_bound (S : L) : bounded_support_step (sup_icIci_family S) (1 / 2) where
  low a ha := by rw [shifted_step_function_eval, ite_eq_left ha]
  high a ha := by rw [shifted_step_function_eval, ite_eq_right (by linarith), ite_eq_right ha.not_ge]

theorem shifted_step_function_one_point_lattice_measure_convolution_3 (z : step_function_structure_entropy_decomposition_determinant L) (S : L) : inner_product_form z (sup_icIci_family S) = inner_product_form z (is_unit_of_is_unit_submodule S) - z.step_mean / 2 := by
  rw [sup_icIci_family, pairing_add_const_left]; ring

theorem shifted_step_functions {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    is_orthogonal_at_level (sup_icIci_family S) (sup_icIci_family T) U := by
  rw [is_orthogonal_at_level, shifted_step_function_one_point_lattice_measure_convolution_3, shifted_step_function_one_point_lattice_measure_convolution_3, pairing_of_L_eq_inf_val, pairing_of_L_eq_inf_val, mass_of_L_eq_val, hS, hT]; ring

variable (hm : top_val L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem shifted_step_function_zero : (sup_icIci_family S).step_mean = 0 := by rw [sup_icIci_family, mass_add_const, mass_of_L_eq_val, hm, hS]; ring

theorem shifted_step_intersection (hT : val T = 1 / 2) : inner_product_form (sup_icIci_family S) (sup_icIci_family T) = val (S ⊓ T) - 1 / 4 := by
  rw [shifted_step_function_one_point_lattice_measure_convolution_3, shifted_step_function_zero hm hS, dist_symm_normed_cone_structure, shifted_step_function_one_point_lattice_measure_convolution_3, pairing_of_L_eq_inf_val, mass_of_L_eq_val, hT, inf_comm]; ring

theorem shifted_step_function_one_point_lattice_measure_convolution_4 : poly_resultant (sup_icIci_family S) = 1 / 2 := by
  refine (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (by norm_num)).1 ?_
  rw [← dist_self_eq_norm_sq, shifted_step_intersection hm hS hS, inf_idem, hS]; norm_num

theorem shifted_step_disjoint (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : is_orthogonal_pair (sup_icIci_family S) (sup_icIci_family T) :=
  dist_zero_sufficient (by rw [shifted_step_function_one_point_lattice_measure_convolution_4 hm hS, shifted_step_function_one_point_lattice_measure_convolution_4 hm hT])
    (by rw [shifted_step_intersection hm hS hT, h, valued_complete_lattice.val_bot, shifted_step_function_one_point_lattice_measure_convolution_4 hm hS]; norm_num)

theorem shifted_step_function_one_point_lattice_measure_convolution_5 : (sup_icIci_family S).C_measure_equals = threshold_select_pair (1 / 2) :=
  unique_by_step _ fun a => by
    rw [symmetric_two_point_measure_cdf, shifted_step_function_eval]
    by_cases h : a ≤ -(1 / 2)
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by linarith), ← top_val, hm]; norm_num
    · by_cases h' : a ≤ 1 / 2 <;> simp only [h, h', ite_true, ite_false, hS, valued_complete_lattice.val_bot] <;> norm_num

omit hm hS

theorem scalar_mul_one_point_lattice_measure_convolution {x : step_function_structure_entropy_decomposition_determinant L} {r : ℝ} (hx : x.C_measure_equals = threshold_select_pair r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).C_measure_equals = threshold_select_pair (c * r) :=
  unique_by_step _ fun a => by
    have pos : (0 : ℝ) < c := by positivity
    simp only [smul_step_eq_step_div hc, ← real_icI_eq_val_step, hx, symmetric_two_point_measure_cdf, div_le_iff₀' pos, mul_neg]

theorem bounded_support_step.box {x y : step_function_structure_entropy_decomposition_determinant L} {R R' : ℝ} (hx : bounded_support_step x R) (hy : bounded_support_step y R') : bounded_support_step (x ⊞₂ y) (R + R') where
  low a ha := top_unique <| by
    refine le_trans ?_ ((x ⊞₂ y).anti (ha.trans_eq (neg_add R R')))
    simpa [hx.low _ le_rfl, hy.low _ le_rfl] using step_infimum_bounded_by_sum_step x y (-R) (-R')
  high a ha := bot_unique <| by
    refine (inf_step_le_z_step (z := const (R + R')) (fun b c => ?_) a).trans (const_step_eq_bot_gt ha).le
    by_cases hb : R < b
    · simp [hx.high b hb]
    by_cases hc : R' < c
    · simp [hy.high c hc]
    rw [const_step_eq_top_le (by linarith)]
    exact le_top

theorem bounded_support_step.ball_map {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight) (ht) {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hx : bounded_support_step x R) :
    bounded_support_step (ball_map f boolean_component_weight ht x) R where
  low a ha := by rw [map_step_eq_apply, hx.low a ha, ht]
  high a ha := by rw [map_step_eq_apply, hx.high a ha, map_bot_is_bot_orthogonal_pair_lattice_steps f boolean_component_weight]

theorem step_real_interval_eq (x : step_function_structure_entropy_decomposition_determinant L) {a b : ℝ} (h : a ≤ b) : x.C_measure_equals.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, real_icI_eq_val_step, real_icI_eq_val_step]
end entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
