module
public import Proofs.rat_integral_functional

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay.reduction_valuation_and_height_bounds.discriminant_product_coefficient_bounds
open entropy_decomposition_determinant

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem prime_sum_bound_by_divisor_function {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (hS : h.W.sub_module_closure_inductive S) :
    (∀ q : place_type_measure_minkowski_constructions L, (h.block_diagonal_matrix_house_bound_infrastructure q).delta_i t S ≠ ∞) ∧ ∀ s : Finset (place_type_measure_minkowski_constructions L),
      ∑ q ∈ s, ((h.block_diagonal_matrix_house_bound_infrastructure q).delta_i t S).toReal * h.normalized_log_norm_field_ext_galois_submodule q ≤ h.A.delta_i (basis_matrix_lift h.ω t) (h.e κ S) / Fintype.card h.D := by
  classical
  have hW : h.A.sub_module_closure_inductive (h.e κ S) := h.e_of_wide_module_is_full S hS
  have h_claim_4 : h.A.total_log_prime_weighted_measure (basis_matrix_lift h.ω t) (h.e κ S) ≠ ∞ := h.deg.summable _ _ hW
  have h_finite_set : ∀ P : Nat.Primes, h.A.prime_local_relation_measure P (basis_matrix_lift h.ω t) (h.e κ S) ≠ ∞ := fun P =>
    matroid_structure_entropy_decomposition_determinant_3.finite_implies_measure_finite P h_claim_4
  have kernel_nonzero_2 : ∀ q : place_type_measure_minkowski_constructions L, (h.block_diagonal_matrix_house_bound_infrastructure q).delta_i t S ≠ ∞ := by
    intro q
    have hs := h.quadratic_form_expansion_commutator_idempotent_and_matrix_bounds q.1.P {q} (by simp) t S
    rw [Finset.sum_singleton] at hs
    exact ne_top_of_le_ne_top (h_finite_set _) hs
  refine ⟨kernel_nonzero_2, fun s => ?_⟩
  set T := s.image fun p : place_type_measure_minkowski_constructions L => p.1.P with hT
  have hP : ∀ P : Nat.Primes, ∑ q ∈ s with q.1.P = P, ((h.block_diagonal_matrix_house_bound_infrastructure q).delta_i t S).toReal ≤
      h.A.local_relative_measure P (basis_matrix_lift h.ω t) (h.e κ S) := by
    intro P
    have hs := h.quadratic_form_expansion_commutator_idempotent_and_matrix_bounds P (s.filter fun q => q.1.P = P) (fun q hq => (Finset.mem_filter.1 hq).2) t S
    rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, ← ENNReal.toReal_sum (fun q _ => kernel_nonzero_2 q)]
    exact ENNReal.toReal_mono (h_finite_set P) hs
  have nonvanishing_log_representation : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have last_component_7 : ∑ q ∈ s, ((h.block_diagonal_matrix_house_bound_infrastructure q).delta_i t S).toReal * h.normalized_log_norm_field_ext_galois_submodule q =
      (∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.block_diagonal_matrix_house_bound_infrastructure q).delta_i t S).toReal) /
        (Fintype.card h.D : ℝ) := by
    rw [Finset.sum_div]
    conv_lhs => rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : place_type_measure_minkowski_constructions L => p.1.P) (t := T)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q hq => ?_
    have neg_j_tau_product := (Finset.mem_filter.1 hq).2
    simp only [Ext.normalized_log_norm_field_ext_galois_submodule, neg_j_tau_product]
    ring
  rw [last_component_7]
  gcongr
  calc ∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.block_diagonal_matrix_house_bound_infrastructure q).delta_i t S).toReal
      ≤ ∑ P ∈ T, Real.log (P : ℕ) * h.A.local_relative_measure P (basis_matrix_lift h.ω t) (h.e κ S) :=
        Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hP P) (nonvanishing_log_representation P)
    _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * h.A.local_relative_measure P (basis_matrix_lift h.ω t) (h.e κ S) :=
        Summable.sum_le_tsum T (fun P _ => mul_nonneg (nonvanishing_log_representation P)
          (by rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal]; exact ENNReal.toReal_nonneg)) (matroid_structure_entropy_decomposition_determinant_3.summable_log_primes_times h_claim_4)
    _ = h.A.delta_i (basis_matrix_lift h.ω t) (h.e κ S) := rfl

end additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay.reduction_valuation_and_height_bounds.discriminant_product_coefficient_bounds
