module

public import Proofs.clamp_lipschitz_components
public import Proofs.height_additivity_limit
import Proofs.step_function_lipschitz_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.parameter_conditions
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant

section Shift
variable {L : Type*} [valued_complete_lattice L] (a : ℝ) (k : ℝ≥0) (y : step_function_structure_entropy_decomposition_determinant L)

def shift : ℤ := ⌊(mid a k y).step_mean⌋

def lower_component : step_function_structure_entropy_decomposition_determinant L := (mid a k y).translate_step (-shift a k y : ℤ)

def upper_component : step_function_structure_entropy_decomposition_determinant L := (def_complement_element a k y).translate_step (shift a k y)

theorem binary_op_inverse : upper_component a k y ⊞₂ lower_component a k y = y := by
  rw [upper_component, lower_component, shift_convolution_commute, op_commutativity (def_complement_element a k y), shift_convolution_commute, step_add_compose,
    op_commutativity, sup_mid_eq_self]
  simp

theorem components_satisfy_relation : step_comparability (upper_component a k y) (lower_component a k y) :=
  (mid_satisfies_relation.translate_step _).equivalence_respects_relation (mid_refines_y.translate_step _)

variable (hm : entropy_decomposition_determinant.lift_sum_formula L = 1)
include hm

theorem bound_first_component : |(lower_component a k y).step_mean| ≤ 1 := by
  have h₀ := Int.floor_le (mid a k y).step_mean
  have h₁ := Int.lt_floor_add_one (mid a k y).step_mean
  rw [lower_component, shift_mean_adds_constant, hm, abs_le, shift]
  push_cast
  constructor <;> linarith

theorem bound_shift : |(shift a k y : ℝ)| ≤ k + 1 := by
  have hw := abs_le.1 (asymptotic_bounds_and_scaling.norm_bound_from_radius_asymptotic_bounds_and_scaling hm
    (mid_is_bounded (a := a) (k := k) (y := y)) k.coe_nonneg)
  have h₀ := Int.floor_le (mid a k y).step_mean
  have h₁ := Int.lt_floor_add_one (mid a k y).step_mean
  rw [abs_le, shift]
  constructor <;> linarith [hw.1, hw.2]

theorem first_element_satisfies_condition : (lower_component a k y).bounded_support_step (2 * k + 1) := by
  have := perturbation_boundedness (mid_is_bounded (a := a) (k := k) (y := y)) (s := k + 1)
    (c := ((-shift a k y : ℤ) : ℝ)) (by simpa using bound_shift a k y hm)
  exact two_mul (k : ℝ) ▸ add_assoc (k : ℝ) k 1 ▸ this

theorem second_element_approximation {v : step_function_structure_entropy_decomposition_determinant L} {r : ℝ} (h : v.bounded_support_step r) :
    ∃ w : step_function_structure_entropy_decomposition_determinant L, w.bounded_support_step (r + (2 * k + 1)) ∧ dist (upper_component a k y) w ≤ dist y v := by
  refine ⟨(def_complement_element a k v).translate_step (shift a k y), ?_, ?_⟩
  · have := perturbation_boundedness (shift_preserves_boundedness_step_function_components (a := a) (k := k) h) (bound_shift a k y hm)
    convert this using 1
    ring
  · rw [upper_component, dist_preserved_under_step_map]
    exact shift_is_lipschitz y v

theorem distance_bound_step {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (lower_component a k y).is_rat_of (t • lift_equiv (y.step j)).is_rat_of ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have unit : normed_smul_metric_space.p_adic_norm_formula (lift_equiv (y.step j)).is_rat_of ≤ 1 := (le_R hm _).trans <| by
    nlinarith [step_second_moment_eq_val (y.step j), (valued_lattice.val_monotone_modular_lattice_metric_4 (le_top (a := y.step j))).trans_eq hm,
      (dist_nonneg : 0 ≤ normed_smul_metric_space.p_adic_norm_formula (lift_equiv (y.step j)))]
  have Z_satisfies_relation := Real.abs_le_sqrt (midpoint_distance_bound_step_function_components_3 (y := y) h₀ h₁)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg, abs_of_nonneg dist_nonneg] at Z_satisfies_relation
  rw [lower_component, valuation_scalar_invariant hm]
  refine (dist_triangle _ ((k : ℝ≥0) • lift_equiv (y.step j)).is_rat_of _).trans
    (add_le_add ((proj_dist_le_dist hm _ _).trans Z_satisfies_relation) ?_)
  rw [norm_smul_orthogonal_pair_lattice_steps, norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.dist_smul_eq]
  exact mul_le_of_le_one_right (abs_nonneg _) unit

end Shift

section admissible_sequence_structure
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem mid_preserves_condition (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (mid a k y) k := by
  refine matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integer_step_implies_bounded (fun c => ?_) (by simpa using mid_is_bounded (a := a) (k := k) (y := y))
  have e : ((⌈c⌉ : ℤ) : ℝ) ≤ k ↔ c ≤ k := by exact_mod_cast Int.ceil_le
  simp only [mid_step_formula, NNReal.coe_natCast, e, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

theorem third_element_preserves_condition (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (def_complement_element a k y) (ρ + k) := by
  refine matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integer_step_implies_bounded (fun c => ?_) (by simpa using shift_preserves_boundedness_step_function_components (a := a) (k := k) h.scaled_component_has)
  have e : ((⌈c⌉ : ℤ) : ℝ) ≤ a ↔ c ≤ a := by exact_mod_cast Int.ceil_le (z := a)
  simp only [step_formula, NNReal.coe_natCast, e]
  split_ifs
  · exact h.1 c
  · rw [h.1, Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

theorem first_element_condition_at_2k1 (hm : entropy_decomposition_determinant.lift_sum_formula (M.Sub Unit) = 1) (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (lower_component a k y) (2 * k + 1) :=
  .integer_step_implies_bounded ((mid_preserves_condition a k h).translate_step _).1 (by simpa using first_element_satisfies_condition (a : ℝ) (k : ℝ≥0) y hm)

theorem second_element_condition_at_rho_plus_2k1 (hm : entropy_decomposition_determinant.lift_sum_formula (M.Sub Unit) = 1) (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (upper_component a k y) (ρ + (2 * k + 1)) := by
  refine .integer_step_implies_bounded ((third_element_preserves_condition a k h).translate_step _).1 ?_
  rw [upper_component]
  convert perturbation_boundedness (shift_preserves_boundedness_step_function_components (a := a) (k := k) h.scaled_component_has)
    (bound_shift (a : ℝ) (k : ℝ≥0) y hm) using 1
  push_cast
  ring

end admissible_sequence_structure

section measure_minkowski_constructions
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem first_element_in_set_A (h : S.A.finite_step_range_condition y) : S.A.finite_step_range_condition (lower_component a k y) :=
  (h.of_step_refinement mid_refines_y).translate_step _

theorem second_element_in_set_A (h : S.A.finite_step_range_condition y) : S.A.finite_step_range_condition (upper_component a k y) :=
  (h.of_step_refinement mid_satisfies_relation).translate_step _

theorem degree_additivity_step_function_components (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) :
    S.d.D (upper_component a k y) + S.d.D (lower_component a k y) = S.d.D y := by
  have hr := third_element_preserves_condition a k h
  have hw := mid_preserves_condition a k h
  obtain ⟨hb, hs⟩ := mirror_pair_structure.step_additivity_of_boxplus hr hw (mid_satisfies_relation.equivalence_respects_relation mid_refines_y) S.d.deg
  rw [upper_component, lower_component, asymptotic_bounds_and_scaling.d_invariant_under, asymptotic_bounds_and_scaling.d_invariant_under]
  unfold entropy_structure.D
  conv_rhs => rw [← sup_mid_eq_self (a : ℝ) (k : ℝ≥0) y]
  rw [hr.integral_equals_finite_sum _ S.d.algebraic_independence_from_number_field S.d.degree_top_eq_zero_height_and_prime_bounds_2, hw.integral_equals_finite_sum _ S.d.algebraic_independence_from_number_field S.d.degree_top_eq_zero_height_and_prime_bounds_2,
    hb.integral_equals_finite_sum _ S.d.algebraic_independence_from_number_field S.d.degree_top_eq_zero_height_and_prime_bounds_2, hs]
  ring

theorem existence_of_step_bound (fin : S.A.finite_step_range_condition y) (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (lower_component a k y) := by
  let g (i : ℤ) := -S.d.deg ((mid (a : ℝ) (k : ℝ≥0) y).step i)
  obtain ⟨i, hi, exists_integral_point_in_submodule⟩ := Finset.exists_min_image (Finset.Ioc 0 (k : ℤ)) g ⟨1, by simp; omega⟩
  simp only [Finset.mem_Ioc] at hi
  refine ⟨a + i, by omega, by omega, ?_⟩
  rw [lower_component, asymptotic_bounds_and_scaling.d_invariant_under, entropy_structure.D, (mid_preserves_condition a k h).integral_equals_finite_sum _ S.d.algebraic_independence_from_number_field
    S.d.degree_top_eq_zero_height_and_prime_bounds_2, ← Finset.sum_neg_distrib]
  have top : (i : ℝ) ≤ k := by exact_mod_cast hi.2
  calc _ = ∑ _x ∈ Finset.Ioc 0 (k : ℤ), g i := by simp [g, mid_step_formula, hi.1.not_ge, top]
    _ ≤ _ := Finset.sum_le_sum exists_integral_point_in_submodule
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (by omega))
      fun x hx hx' => by simp at hx hx'; simp [g, mid_step_formula, show x ≤ 0 by omega, S.d.degree_top_eq_zero_height_and_prime_bounds_2]

end measure_minkowski_constructions

end entropy_decomposition_determinant.measure_minkowski_constructions.parameter_conditions
