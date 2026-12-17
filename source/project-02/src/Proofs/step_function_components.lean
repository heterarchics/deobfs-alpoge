module

public import Proofs.clamp_lipschitz_bounds
public import Proofs.height_density_additivity
import Proofs.evaluation_lipschitz_scaling

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.parameter_conditions
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant

section Shift
variable {L : Type*} [valued_complete_lattice L] (a : ℝ) (k : ℝ≥0) (y : step_function_structure_entropy_decomposition_determinant L)

def shift : ℤ := ⌊(mid a k y).step_mean⌋

def lower_component : step_function_structure_entropy_decomposition_determinant L := (mid a k y).is_unit_translation (-shift a k y : ℤ)

def upper_component : step_function_structure_entropy_decomposition_determinant L := (epsilon_index a k y).is_unit_translation (shift a k y)

theorem components_sum_to_y : upper_component a k y ⊞₂ lower_component a k y = y := by
  rw [upper_component, lower_component, shift_join_commute, add2_comm, shift_join_commute, add2_comm, step_decomposition_step_function_components, shift_add_compose_orthogonal_pair_lattice_steps]
  simp

theorem components_satisfy_relation : def_step_comparable (upper_component a k y) (lower_component a k y) :=
  (shift_refines_y.is_unit_translation _).step_refines_respects_equiv (mid_refines_y.is_unit_translation _)

variable (hm : entropy_decomposition_determinant.top_val L = 1)
include hm

theorem lower_component_norm_bound : |(lower_component a k y).step_mean| ≤ 1 := by
  rw [lower_component, mass_add_const, hm, shift, abs_le]
  push_cast
  constructor <;> linarith [Int.floor_le (mid a k y).step_mean, Int.lt_floor_add_one (mid a k y).step_mean]

theorem shift_bound_step_function_components : |(shift a k y : ℝ)| ≤ k + 1 := by
  have mean := abs_le.1 (asymptotic_bounds_and_scaling.ball_bound_abs_coord hm (mid_has (a := a) (k := k) (y := y)) k.coe_nonneg)
  rw [shift, abs_le]
  constructor <;> linarith [Int.floor_le (mid a k y).step_mean, Int.lt_floor_add_one (mid a k y).step_mean]

theorem lower_component_radius : (lower_component a k y).bounded_support_step (2 * k + 1) :=
  (perturbation_preserves mid_has (by simpa only [Int.cast_neg, abs_neg] using shift_bound_step_function_components a k y hm)).mono
    (by linarith)

theorem exists_closer_vector_at_larger_radius {v : step_function_structure_entropy_decomposition_determinant L} {r : ℝ} (h : v.bounded_support_step r) :
    ∃ w : step_function_structure_entropy_decomposition_determinant L, w.bounded_support_step (r + (2 * k + 1)) ∧ dist (upper_component a k y) w ≤ dist y v :=
  ⟨(epsilon_index a k v).is_unit_translation (shift a k y), (perturbation_preserves (shift_preserves_step_function_components h) (shift_bound_step_function_components a k y hm)).mono (by linarith),
    (shift_preserves_distance_orthogonal_pair_lattice_steps _ _ _).trans_le (shift_is_nonexpansive_step_function_components y v)⟩

theorem lower_component_distance_bound {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (lower_component a k y).shift_by_neg_mean (t • is_unit_of_is_unit_submodule (y.step j)).shift_by_neg_mean ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have min_formula : dist (mid a k y) (k • is_unit_of_is_unit_submodule (y.step j)) ≤ k * √(val (y.step a) - val (y.step (a + k))) := by
    have root := Real.le_sqrt_of_sq_le (midpoint_distance_bound_step_function_components_2 (y := y) h₀ h₁)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg] at root
  have one : normed_smul_metric_space.norm_from_origin (is_unit_of_is_unit_submodule (y.step j)) ≤ 1 :=
    (sq_le_one_iff₀ (norm_nonneg_normed_cone_structure_2 _)).1 ((norm_sq_of_L_eq_val _).trans_le ((val_le_top _).trans_eq hm))
  have upper_set : dist (k • is_unit_of_is_unit_submodule (y.step j)) (t • is_unit_of_is_unit_submodule (y.step j)) ≤ |(k : ℝ) - t| :=
    (dist_smul_eq k t _).trans_le (mul_le_of_le_one_right (abs_nonneg _) one)
  rw [lower_component, invariant_under_scaling_orthogonal_pair_lattice_steps hm]
  exact (proj_distance_le_distance hm _ _).trans ((dist_triangle _ _ _).trans (add_le_add min_formula upper_set))
end Shift

section admissible_sequence_structure
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

private theorem ceil_le_int_iff (c : ℝ) (n : ℤ) : ((⌈c⌉ : ℤ) : ℝ) ≤ n ↔ c ≤ n := by exact_mod_cast Int.ceil_le

theorem mid_preserves_property (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (mid a k y) k := by
  refine .step_constant_implies_bounded (fun c => ?_) mid_has
  have low := ceil_le_int_iff c 0
  have high := ceil_le_int_iff c k
  push_cast at low high
  simp only [mid_step_evaluation, NNReal.coe_natCast, low, high]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

theorem preserves_property_step_function_components (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (epsilon_index a k y) (ρ + k) := by
  refine .step_constant_implies_bounded (fun c => ?_) ((shift_preserves_step_function_components h.exists_bounded).mono (by simp))
  simp only [lower_step_evaluation, NNReal.coe_natCast, ceil_le_int_iff, ← h.1 c]
  rw [h.1 (c + k), Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

private theorem shift_nat_abs_bound (hm : entropy_decomposition_determinant.top_val (M.Sub Unit) = 1) (y : M.F) : (shift a k y).natAbs ≤ k + 1 := by
  have := shift_bound_step_function_components a k y hm
  rw [← Int.cast_abs, ← Nat.cast_natAbs, NNReal.coe_natCast] at this
  exact_mod_cast this

theorem lower_component_property_under_measure (hm : entropy_decomposition_determinant.top_val (M.Sub Unit) = 1) (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (lower_component a k y) (2 * k + 1) :=
  ((mid_preserves_property a k h).is_unit_translation _).weight_dominate (by have := shift_nat_abs_bound a k hm y; omega)

theorem upper_component_property_under_measure (hm : entropy_decomposition_determinant.top_val (M.Sub Unit) = 1) (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (upper_component a k y) (ρ + (2 * k + 1)) :=
  ((preserves_property_step_function_components a k h).is_unit_translation _).weight_dominate (by have := shift_nat_abs_bound a k hm y; omega)
end admissible_sequence_structure

section measure_minkowski_constructions
variable {R : ultrafilter_growth_data} {S : ramification_data_hahn_series_order_ramification R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem mem_a_of_step_right (h : S.A.finite_step_range_condition y) : S.A.finite_step_range_condition (lower_component a k y) := h.is_unit_step_domination (mid_refines_y.is_unit_translation _)

theorem mem_a_of_step_left (h : S.A.finite_step_range_condition y) : S.A.finite_step_range_condition (upper_component a k y) := h.is_unit_step_domination (shift_refines_y.is_unit_translation _)

theorem degree_additivity_under_steps (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) : S.d.D (upper_component a k y) + S.d.D (lower_component a k y) = S.d.D y := by
  have upper_component_prop := upper_component_property_under_measure a k (asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation S.A) h
  have lower_component_prop := lower_component_property_under_measure a k (asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation S.A) h
  obtain ⟨approximation_step_frobenius_approximation_convergence, sum⟩ := ramification_data_hahn_series_order_ramification.step_sum_additivity_witness_weighted_valuation upper_component_prop lower_component_prop (components_satisfy_relation _ _ y) S.d.deg
  rw [← approximation_step_frobenius_approximation_convergence.integral_discretization _ S.d.degree_bot_eq_zero_height_and_prime_bounds_2 S.d.degree_top_eq_zero_height_and_prime_bounds_2, ← upper_component_prop.integral_discretization _ S.d.degree_bot_eq_zero_height_and_prime_bounds_2 S.d.degree_top_eq_zero_height_and_prime_bounds_2,
    ← lower_component_prop.integral_discretization _ S.d.degree_bot_eq_zero_height_and_prime_bounds_2 S.d.degree_top_eq_zero_height_and_prime_bounds_2, components_sum_to_y] at sum
  simp only [entropy_structure.D, sum, neg_add]

theorem degree_bound_right_step (fin : S.A.finite_step_range_condition y) (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (lower_component a k y) := by
  obtain ⟨j, hj, uniform_valuation_bound_valuation_bound_construction⟩ := (Finset.Ioc a (a + k)).exists_max_image (fun j : ℤ => S.d.deg (y.step j))
    ⟨a + k, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
  refine ⟨j, (Finset.mem_Ioc.1 hj).1, (Finset.mem_Ioc.1 hj).2, ?_⟩
  have flat : S.d.D ((k : ℝ≥0) • is_unit_of_is_unit_submodule (y.step j)) = k * -S.d.deg (y.step j) := by
    rw [← S.d.D_of_lifted_sub, ← NNReal.coe_natCast, ← S.d.D_smul_scaling _ 0, shift_zero_eq_id_orthogonal_pair_lattice_steps]
  rw [← flat, lower_component, asymptotic_bounds_and_scaling.scaling_preserves_dimension]
  refine neg_le_neg (integral_mono (S.d.degree_step_integrable_height_and_prime_bounds_2 (fin.is_unit_step_domination mid_refines_y))
    (S.d.degree_step_integrable_height_and_prime_bounds_2 ((adelic_structure.finite_step_range_condition.is_unit_of_is_unit_submodule (fin.2 _)).smul _)) fun c => ?_)
  simp only [mid_step_evaluation, step_of_scaled_chain, NNReal.coe_natCast]
  split_ifs with c₀ c₁
  · exact le_rfl
  · rw [h.1 (a + c), Int.ceil_intCast_add]
    refine uniform_valuation_bound_valuation_bound_construction _ (Finset.mem_Ioc.2 ⟨?_, ?_⟩)
    · linarith [Int.ceil_pos.2 (not_le.1 c₀)]
    · linarith [Int.ceil_le.2 (show c ≤ (k : ℤ) by exact_mod_cast c₁)]
  · exact le_rfl
end measure_minkowski_constructions

end entropy_decomposition_determinant.measure_minkowski_constructions.parameter_conditions
