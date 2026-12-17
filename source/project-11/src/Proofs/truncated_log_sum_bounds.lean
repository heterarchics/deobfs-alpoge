import Proofs.prime_join_defect
import Proofs.lattice_distance_structure_2

open scoped NNReal BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous.gaussian_prime_sum_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space valued_lattice
open entropy_decomposition_determinant.measure_minkowski_constructions.mirror_pair_structure (support_function_set)

theorem log_m_factorization_identity (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ support_function_set m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  refine Eq.trans ?_ (Finset.sum_subtype_of_mem (s := m.primeFactors) (p := Nat.Prime)
    (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    fun _ hp => Nat.prime_of_mem_primeFactors hp).symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem sum_monotone_in_function {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ}
    (h : ∀ ℓ, f ℓ ≤ f' ℓ) : ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem factorization_nonneg_gaussian_prime_sum_bounds {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) :
    0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem truncated_sum_bound_main : truncated_sum_bound := by
  intro A m φ U U' hφ
  refine ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg,
    ?_⟩
  rw [log_m_factorization_identity]
  exact sum_monotone_in_function fun ℓ =>
    translated_relation_scaled_measure.dist_le_phi_mul_rel ℓ (factorization_nonneg_gaussian_prime_sum_bounds hφ ℓ) U U'

theorem truncated_sum_subadditivity_main : truncated_sum_subadditivity := by
  intro A m φ U U' u_sub hφ
  simp only [truncated_log_sum, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_monotone_in_function fun ℓ =>
    translated_relation_scaled_measure.dist_triangle_inequality_translated_relation_scaled_measure ℓ (factorization_nonneg_gaussian_prime_sum_bounds hφ ℓ) U U' u_sub

end multivariate_polynomial_homogeneous.gaussian_prime_sum_bounds
