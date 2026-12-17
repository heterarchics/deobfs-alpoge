import Proofs.local_height_subadditivity_2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

namespace summable_log_times_b

theorem join_meet_identity (A : masking_structure) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.local_relation_at_prime ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.sum_submodule U') =
      (A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ (U ⊔ U')) (A.B.conjugate_tau ℓ U ⊔ A.B.conjugate_tau ℓ U') := by
  have cast : matrix_map_int_to_ring A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [structure_tate_data.local_relation_at_prime, cast, A.B.sub_module_cond, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]

theorem relation_finite_not_infinite (A : masking_structure) {U U' : A.M.Sub Unit} (hU : A.sub_module_closure_inductive U) (hU' : A.sub_module_closure_inductive U') :
    A.B.global_relation_ennreal (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.sum_submodule U') ≠ ∞ :=
  A.dg.summable _ _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule hU hU')

theorem prime_term_finite_if_sum_finite {f : Nat.Primes → ℝ≥0∞} (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) :
    f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem prime_log_f_summable {f : Nat.Primes → ℝ≥0∞} (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

end summable_log_times_b

open summable_log_times_b in
theorem summable_log_times_prime_bound : summable_log_times_b := by
  intro A U U' hU hU'
  have h := relation_finite_not_infinite A hU hU'
  simp only [structure_tate_data.global_relation_ennreal, join_meet_identity] at h
  exact ⟨prime_term_finite_if_sum_finite h, prime_log_f_summable h⟩

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
