module

public import Proofs.degree_truncation_shift
import Proofs.splitting_field_coeff_gap

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace adelic_structure
variable {A : adelic_structure} {k : ℕ}
theorem mass_le_height_of_z_bound (E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (h : ∀ v, A.finite_step_range_condition (E.z v)) (e : ℕ) : A.sub_module_closure_inductive (E.step_infimum_submodule e) :=
  (E.unit_set_membership_of_bounds (fun v => (h v).2) e e).2
theorem mass_le_height_of_rational_point (E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (h : ∀ v, A.finite_step_range_condition (E.z v)) {p : ℚ × ℚ} (hp : p ≠ 0) :
    A.finite_step_range_condition ((E.h A.mass).support_pair p) := by
  refine ⟨(E.range_of_bound_elements_finite.image (·.support_pair p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [E.step_commutes_with_scaling_step_submodule_rank_defects, E.bound_element_eval_nonzero_point _ hp]
  exact vanishing_map_forward _ (E.unit_set_membership_of_bounds (fun v => (h v).2) _ _).1
theorem mass_le_height_all_rational_points (E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (h : ∀ v, A.finite_step_range_condition (E.z v)) (p : ℚ × ℚ) : A.finite_step_range_condition (E.support_pair p) := by
  by_cases hp : E.twisted_all_steps_in_complement p
  · exact E.step_identity_on_valid_points hp ▸ mass_le_height_of_rational_point E h hp.1
  · rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.support_pair, dite_eq_right hp]
    exact finite_step_range_condition.zero_2
theorem bounded_matrix_family.exists_reduction_mod_prime_submodule_elimination_and_entropy_2 (E : bounded_matrix_family A k) (P : Nat.Primes)
    (h : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.degree_shifted_map v 0 0 * E.degree_shifted_map w 0 1 - E.degree_shifted_map v 0 1 * E.degree_shifted_map w 0 0) :
    ∃ E', E.reduction_compatibility_submodule_elimination_and_entropy P E' := by
  refine ⟨⟨fun v => matrix_map_int_to_ring _ (E.degree_shifted_map v), fun v => ?_, fun v w hvw e => h hvw ?_, fun v => A.res_functorial_map P (E.z v), E.R,
    fun v => preserved_under_submodule_elimination_and_entropy_2 P (E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩
  · rw [← Int.cast_det, E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (algebraic_closure_zmod P)]
    push_cast
    exact sub_eq_zero.2 e
theorem reduction_mass_monotone (E : bounded_matrix_family A k) (P : Nat.Primes) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.res P).M k) (h : E.reduction_compatibility_submodule_elimination_and_entropy P E') (e : ℕ) :
    A.red P (E.step_infimum_submodule e) ≤ E'.step_infimum_submodule e := matrix_submodule_construction.reduction_mass_monotone E h e
end adelic_structure

namespace entropy_structure
open adelic_structure
variable {A : adelic_structure} (d : entropy_structure A) (C : ℝ)

def mass_height_inequality_conjecture : Prop := ∀ {k} (E : bounded_matrix_family A k) (ν : geometric_data A) (e : ℕ), 2 * E.total_rank_sum ≤ e →
  ∑ v, -d.deficiency_minus_weighted_log ν (E.z v) - C * e ^ 2 * Real.log (2 * E.H * e) ≤ d.degree_plus_weighted_log ν (E.step_infimum_submodule e)
def sieve_decomposition_property : Prop := ∀ {k} (E : bounded_matrix_family A k) (e : ℕ), e ≤ 2 * E.total_rank_sum + 1 → 1 ≤ E.total_rank_sum →
  ∑ v, -d.D (E.z v) - C * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum) ≤ d.deg (E.step_infimum_submodule e) ∧
  ∃ δ : Nat.Primes → ℝ, (∀ P, 0 ≤ δ P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, δ P * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum)) ∧
    ∀ P (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.res P).M k), E.reduction_compatibility_submodule_elimination_and_entropy P E' → finite_strict_complete_distance.log_cubed_bound (E'.step_infimum_submodule e) - finite_strict_complete_distance.log_cubed_bound (E.step_infimum_submodule e) ≤ δ P

private theorem monotone_m2_log_bound {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem eventually_property_height_and_prime_bounds_2 : ∀ᶠ C in atTop, d.mass_height_inequality_conjecture C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E ν e he
  linarith [matrix_submodule_construction.weighted_sum_lower_bound_simple E d ν he, monotone_m2_log_bound hC E.H e]

private theorem prime_sum_upper_bound {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : bounded_matrix_family A k) (hR : 1 ≤ E.total_rank_sum) {e : ℕ}
    (he : e ≤ 2 * E.total_rank_sum + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.local_relative_measure P (matrix_submodule_construction.matrix_from_cokernel E e) (matrix_submodule_construction.conditional_mid E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum) := by
  have law := matrix_submodule_construction.degree_lower_bound_with_prime_set E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (mass_le_height_of_z_bound E.tomatrix_step_function_data_structure E.fin e), monotone_m2_log_bound hC E.H E.total_rank_sum]

theorem eventually_sieve_decomposition : ∀ᶠ C in atTop, d.sieve_decomposition_property C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E e he hR
  refine ⟨?_, fun P => A.local_relative_measure P (matrix_submodule_construction.matrix_from_cokernel E e) (matrix_submodule_construction.conditional_mid E e), fun _ => ENNReal.toReal_nonneg,
    d.prime_sum_upper_bound hC E hR he, fun P E' h => matrix_submodule_construction.reduction_degree_difference_bound E d h e⟩
  have law := matrix_submodule_construction.degree_lower_bound_with_prime_set E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [monotone_m2_log_bound hC E.H E.total_rank_sum]

theorem eventually_property_height_and_prime_bounds_3 : ∀ᶠ C in atTop, d.prime_weighted_height_increment C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E
  refine ⟨matrix_submodule_construction.total_coefficient_gap E, matrix_submodule_construction.total_coefficient_gap_nonneg E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => matrix_submodule_construction.squared_norm_bound_under_isomorphism E h hp hp', fun p hp => matrix_submodule_construction.distance_squared_bound_isomorphic_curves E h hp⟩⟩
  have reindex_valuation := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (matrix_submodule_construction.tail_distance_upper_bound E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at reindex_valuation
  rw [Finset.sum_comm] at reindex_valuation
  refine reindex_valuation.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj => d.prime_sum_upper_bound hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end entropy_structure
end entropy_decomposition_determinant
