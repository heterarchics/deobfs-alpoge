import Proofs.local_height_subadditivity_2

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

namespace height_formula_implication

theorem pair_integral_nonneg {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end height_formula_implication

open height_formula_implication in
theorem height_formula_implication_holds : height_formula_implication := by
  intro le wronskian_to_basis_cond A q a U U' ha
  have hsum := (wronskian_to_basis_cond A.F q a ha).1
  have hrel : 0 ≤ valued_lattice.rel U U' := valued_lattice.rel_nonneg_modular_lattice_metric_2 U U'
  refine ⟨?_, ?_⟩
  · unfold structure_tate_data.prime_sum_log_relation
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold structure_tate_data.prime_sum_log_relation
    calc _ ≤ ∑ ℓ ∈ (measure_minkowski_constructions.ramification_data_hahn_series_order_ramification.support_function_set (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) * valued_lattice.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (pair_integral_nonneg ℓ a) hrel)

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
