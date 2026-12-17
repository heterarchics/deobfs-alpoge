module

public import Proofs.gaussian_step_distance_bounds
import Proofs.translated_set_distance

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space valued_lattice
open entropy_decomposition_determinant.measure_minkowski_constructions.mirror_pair_structure (support_function_set)

namespace log_factorization_decomposition

theorem log_factorization_decomposition_rational_projection_lattice_bounds_2 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ support_function_set m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem sum_log_weighted_monotone {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem factorization_weight_nonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

end log_factorization_decomposition

open log_factorization_decomposition in
theorem map_quadruple_to_restricted_triple_inr : weighted_finsupp_sum_def := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold truncated_log_weighted_sum
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [log_factorization_decomposition_rational_projection_lattice_bounds_2]
    unfold truncated_log_weighted_sum
    exact sum_log_weighted_monotone fun ℓ => translated_relation_scaled_measure.dist_le_phi_mul_rel ℓ (factorization_weight_nonneg hφ ℓ) U U'

open log_factorization_decomposition in
theorem e2 : euclidean_plane := by
  intro A m φ U U' u_sub hφ
  simp only [truncated_log_weighted_sum, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_weighted_monotone fun ℓ => translated_relation_scaled_measure.dist_triangle_inequality_translated_relation_scaled_measure ℓ (factorization_weight_nonneg hφ ℓ) U U' u_sub

end bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle
