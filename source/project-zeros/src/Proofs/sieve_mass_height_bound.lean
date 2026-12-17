module

public import Proofs.step_function_degree_bounds
import Proofs.field_extension_coefficients

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ}
theorem field_element_membership (E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (h : ∀ v, A.finite_step_range_condition (E.z v)) (e : ℕ) : A.sub_module_closure_inductive (E.step_infimum_submodule e) := by
  exact (E.unit_step_membership (fun v => (h v).2) 0 e).2
theorem mass_evaluation_preserves_property (E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (h : ∀ v, A.finite_step_range_condition (E.z v)) {p : ℚ × ℚ} (hp : p ≠ 0) :
    A.finite_step_range_condition ((E.h A.mass).support_pair p) := by
  refine finite_step_range_condition.of_finite_step_set (E.divided_power_range_finite.image fun b => b.support_pair p) ?_
    fun a => Or.inr (Or.inr ⟨_, ⟨a, rfl⟩, rfl⟩)
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  simpa only [E.div_pow_map_eq_map _ hp] using good_closed_under_matrix_map _ (E.unit_step_membership (fun v => (h v).2) _ _).1
theorem field_element_property (E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (h : ∀ v, A.finite_step_range_condition (E.z v)) (p : ℚ × ℚ) : A.finite_step_range_condition (E.support_pair p) := by
  by_cases hp : E.twisted_all_steps_in_complement p
  · refine (mass_evaluation_preserves_property E h hp.1).of_step_refinement fun a => Or.inr (Or.inr ⟨a, ?_⟩)
    rw [E.step_map_divisor_eval hp]
    exact E.eq_map_step_submodule_rank_defects _ hp
  · simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.support_pair, hp] using finite_step_range_condition.zero_2
theorem bounded_matrix_family.exists_reduction_mod_prime_submodule_elimination_and_entropy_3 (E : bounded_matrix_family A k) (P : Nat.Primes)
    (h : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.parameterized_level_map v 0 0 * E.parameterized_level_map w 0 1 - E.parameterized_level_map v 0 1 * E.parameterized_level_map w 0 0) :
    ∃ E', E.matrix_family_local_compat P E' := by
  refine ⟨⟨(Int.castRingHom (algebraic_closure_zmod P)).mapMatrix ∘ E.parameterized_level_map, fun v => ?_, ?_, A.field_map P ∘ E.z,
    E.R, fun v => preserved_under_submodule_elimination_and_entropy_4 P (E.int v)⟩,
    fun _ => rfl, fun _ => rfl, rfl⟩
  · rw [Function.comp_apply, ← RingHom.map_det, E.one, map_one]
    exact one_ne_zero
  · intro v w hvw heq
    refine h hvw ((CharP.intCast_eq_zero_iff (algebraic_closure_zmod P) P _).1 ?_)
    simpa [sub_eq_zero] using heq
theorem reduction_degree_bound (E : bounded_matrix_family A k) (P : Nat.Primes) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.res P).M k) (h : E.matrix_family_local_compat P E')
    (e : ℕ) :
    A.red P (E.step_infimum_submodule e) ≤ E'.step_infimum_submodule e := by
  exact matrix_submodule_construction.reduction_degree_bound E h e
end matroid_structure_entropy_decomposition_determinant_3

namespace entropy_structure
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (C : ℝ)

def mass_height_inequality_conjecture : Prop := ∀ {k} (E : bounded_matrix_family A k) (ν : geometric_data A) (e : ℕ), 2 * E.total_rank_sum ≤ e →
  ∑ v, -d.corrected_integral_def ν (E.z v) - C * e ^ 2 * Real.log (2 * E.H * e) ≤ d.degree_plus_weighted_log ν (E.step_infimum_submodule e)
def sieve_decomposition_property : Prop := ∀ {k} (E : bounded_matrix_family A k) (e : ℕ), e ≤ 2 * E.total_rank_sum + 1 → 1 ≤ E.total_rank_sum →
  ∑ v, -d.D (E.z v) - C * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum) ≤ d.deg (E.step_infimum_submodule e) ∧
  ∃ δ : Nat.Primes → ℝ, (∀ P, 0 ≤ δ P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, δ P * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum)) ∧
    ∀ P (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.res P).M k), E.matrix_family_local_compat P E' → finite_strict_complete_distance.is_pow_of_succ (E'.step_infimum_submodule e) - finite_strict_complete_distance.is_pow_of_succ (E.step_infimum_submodule e) ≤ δ P

private theorem log_inequality_monotone_coeff {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  gcongr
  exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
theorem eventually_property_d_height_and_prime_bounds_8 : ∀ᶠ C in atTop, d.mass_height_inequality_conjecture C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E ν e he
  linarith [matrix_submodule_construction.degree_lower_bound_large_e E d ν he, log_inequality_monotone_coeff hC E.H e]
private theorem prime_sum_bound_by_divisor_function {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : bounded_matrix_family A k) (hR : 1 ≤ E.total_rank_sum) {e : ℕ}
    (he : e ≤ 2 * E.total_rank_sum + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.local_relative_measure P (matrix_submodule_construction.ratio_scale_factor E e) (matrix_submodule_construction.conditional_mid E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum) := by
  have := matrix_submodule_construction.degree_lower_bound_bounded_e E d hR he s
  rw [Finset.sum_neg_distrib] at this
  linarith [d.nonpos _ (field_element_membership E.tomatrix_step_function_data_structure E.fin e), log_inequality_monotone_coeff hC E.H E.total_rank_sum]
theorem eventually_property_height_and_prime_bounds_6 : ∀ᶠ C in atTop, d.sieve_decomposition_property C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E e he hR
  refine ⟨?_, fun P => A.local_relative_measure P (matrix_submodule_construction.ratio_scale_factor E e) (matrix_submodule_construction.conditional_mid E e),
    fun P => ENNReal.toReal_nonneg, prime_sum_bound_by_divisor_function d hC E hR he,
    fun P E' h => matrix_submodule_construction.evaluation_difference_bound_matrix_submodule_construction E d h e⟩
  have := matrix_submodule_construction.degree_lower_bound_bounded_e E d hR he ∅
  simp only [Finset.sum_empty, add_zero] at this
  linarith [log_inequality_monotone_coeff hC E.H E.total_rank_sum]
theorem eventually_property_height_and_prime_bounds_7 : ∀ᶠ C in atTop, d.prime_weighted_height_increment C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E
  refine ⟨matrix_submodule_construction.energy_minus_max_def E, matrix_submodule_construction.invariant_nonneg E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => matrix_submodule_construction.squared_norm_energy_shift E h hp hp',
      fun p hp => matrix_submodule_construction.squared_distance_energy_bound E h hp⟩⟩
  refine (Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_right (matrix_submodule_construction.truncation_upper_bound E d P)
    (Real.log_natCast_nonneg _)).trans ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun j hj => by
    simp at hj; exact prime_sum_bound_by_divisor_function d hC E (by omega) (by omega) s).trans ?_
  simp [mul_add]
end entropy_structure
end entropy_decomposition_determinant
