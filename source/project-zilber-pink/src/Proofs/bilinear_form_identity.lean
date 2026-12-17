import Proofs.submodular_summability_bounds

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.matrix_valuation_lattice_height
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace summable_log_times_b

theorem bilinear_form_relation_identity (A : masking_structure) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.local_relation_at_prime ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.sum_submodule S') =
      (A.B.pl ℓ).T.rel (A.B.conjugate_tau ℓ (S ⊔ S')) (A.B.conjugate_tau ℓ S ⊔ A.B.conjugate_tau ℓ S') := by
  have cast : matrix_map_int_to_ring A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols (1 : Matrix Unit Unit A.F) (1 : Matrix Unit Unit A.F) := by
    ext k (i | i) <;> simp
  rw [structure_tate_data.local_relation_at_prime, cast, A.B.sub_module_cond, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self,
    matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]

theorem log_scaled_bilinear_form_identity (A : masking_structure) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    Real.log ℓ * A.B.prime_join_defect ℓ S S' =
      (ENNReal.ofReal (Real.log ℓ) *
        A.B.local_relation_at_prime ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.sum_submodule S')).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), bilinear_form_relation_identity]
  rfl

end summable_log_times_b

theorem summable_log_times_prime_bound : summable_log_times_b := by
  intro A S S' h h'
  have fin := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.sum_submodule S')
    (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule h h')
  simpa only [summable_log_times_b.log_scaled_bilinear_form_identity] using ENNReal.summable_toReal fin

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.matrix_valuation_lattice_height
