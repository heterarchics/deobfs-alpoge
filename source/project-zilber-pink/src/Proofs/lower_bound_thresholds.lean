module

public import Proofs.step_function_degree_bounds
public import Proofs.permutation_matrix_submodule_eval
public import Proofs.entropy_gaussian_bounds
public import Proofs.padic_val_log_sum
public import Proofs.sieve_mass_height_bound
public import Proofs.field_extension_coefficients

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace entropy_structure
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {y z : A.M.F} {δ R : ℝ}
theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.E_lower_bound_with_sqrt2_pi {C : ℝ} (hC : (3 + 4 * √fourth_moment_standard_gaussian) * Real.pi ≤ C) : d.bounded_approximation_property_height_and_prime_bounds C := by
  intro x δ θ hδ a hx
  have fin : A.finite_step_range_condition (((A.F x).quantize_step δ θ hδ).is_rat_trunc a) := by
    refine ⟨step_function_structure_entropy_decomposition_determinant.has_finite_step_range _ θ hδ a, fun b => ?_⟩
    rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    split_ifs
    exacts [top_submodule_is_good, base_case_is_good ⟨x, _, hx, rfl⟩, bottom_submodule_is_good]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.norm_nonneg_admissible_path_inner_product_3 hδ
  have bound : ∀ b, -d.deg ((((A.F x).quantize_step δ θ hδ).is_rat_trunc a).step b) ≤
      (3 + 4 * √fourth_moment_standard_gaussian) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    split_ifs
    · rw [d.degree_top_eq_zero_height_and_prime_bounds_2, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toadmissible_structure_entropy_decomposition_determinant.step_norm_identity hx]
      refine bin_entropy_rational_decay_bound x.norm_nonneg_admissible_path_inner_product_3 hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.algebraic_independence_from_number_field, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.degree_step_integrable_height_and_prime_bounds_3 fin).neg ((lorentzian_integrable hs).const_mul _) bound
  rw [integral_const_mul, lorentzian_integral_equals_pi_s hs] at le
  rw [D, ← integral_neg, (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes hx).2]
  exact le.trans (by nlinarith)
theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.E_lower_bound_96 {C : ℝ} (hC : 96 ≤ C) : d.triangle_and_distance_bounds C := by
  intro y z δ R hδ hR successor_x frobenius_lift_degree_bound_result hy hz
  have h := d.subadditivity_integral_with_weights hδ hR successor_x frobenius_lift_degree_bound_result hy hz d.deg d.algebraic_independence_from_number_field d.degree_top_eq_zero_height_and_prime_bounds_2 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.sup_subspace_bound hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [joint_deficiency, D]
  linarith

end entropy_structure
namespace entropy_structure
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

private theorem monotone_m2_log_bound {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.E_lower_bound_90 {C : ℝ} (hC : 90 ≤ C) : d.mass_height_inequality_conjecture C := by
  intro k E ν e he
  linarith [matrix_submodule_construction.degree_lower_bound_large_e E d ν he, monotone_m2_log_bound hC E.H e]

private theorem prime_sum_upper_bound {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : bounded_matrix_family A k) (hR : 1 ≤ E.is_real_vector) {e : ℕ}
    (he : e ≤ 2 * E.is_real_vector + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.local_relative_measure P (matrix_submodule_construction.matrix_from_cokernel E e) (matrix_submodule_construction.conditional_mid E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector) := by
  have law := matrix_submodule_construction.degree_lower_bound_bounded_e E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (field_element_membership E.tomatrix_step_function_data_structure E.fin e), monotone_m2_log_bound hC E.H E.is_real_vector]

theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.E_lower_bound_90_alt {C : ℝ} (hC : 90 ≤ C) : d.sieve_decomposition_property C := by
  intro k E e he hR
  refine ⟨?_, fun P => A.local_relative_measure P (matrix_submodule_construction.matrix_from_cokernel E e) (matrix_submodule_construction.conditional_mid E e), fun _ => ENNReal.toReal_nonneg,
    d.prime_sum_upper_bound hC E hR he, fun P E' h => matrix_submodule_construction.evaluation_difference_bound_matrix_submodule_construction E d h e⟩
  have law := matrix_submodule_construction.degree_lower_bound_bounded_e E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [monotone_m2_log_bound hC E.H E.is_real_vector]

theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.E_lower_bound_90_alt2 {C : ℝ} (hC : 90 ≤ C) : d.prime_weighted_height_increment C := by
  intro k E
  refine ⟨matrix_submodule_construction.energy_minus_max_def E, matrix_submodule_construction.invariant_nonneg E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => matrix_submodule_construction.squared_norm_energy_shift E h hp hp', fun p hp => matrix_submodule_construction.squared_distance_energy_bound E h hp⟩⟩
  have reindex_valuation := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (matrix_submodule_construction.mem_downward_closed E d P) (Real.log_natCast_nonneg P)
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
