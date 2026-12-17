import Proofs.submodular_modular_symbol

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.matrix_valuation_lattice_height
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace summable_log_times_b

theorem bilinear_form_meet_join_identity (A : masking_structure) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.local_relation_at_prime ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.Sub_sum S') =
      (A.B.pl ℓ).T.rel (A.B.map_stab ℓ (S ⊔ S')) (A.B.map_stab ℓ S ⊔ A.B.map_stab ℓ S') := by
  have cast : matrix_map_int_to_ring A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols (1 : Matrix Unit Unit A.F) (1 : Matrix Unit Unit A.F) := by
    ext k (i | i) <;> simp
  rw [witt_vector_structure_algebraic_number_theory_minkowski.local_relation_at_prime, cast, A.B.sub_module_cond, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols,
      matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one,
    matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

theorem log_scaled_bilinear_form_to_real (A : masking_structure) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    Real.log ℓ * A.B.sup_relation_real ℓ S S' =
      (ENNReal.ofReal (Real.log ℓ) *
        A.B.local_relation_at_prime ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
            (S.Sub_sum S')).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), bilinear_form_meet_join_identity]
  rfl

end summable_log_times_b

theorem summable_log_times_b_result : summable_log_times_b := by
  intro A S S' h h'
  have fin := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (S.Sub_sum S')
    (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_sum h h')
  simpa only [summable_log_times_b.log_scaled_bilinear_form_to_real] using ENNReal.summable_toReal fin

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.matrix_valuation_lattice_height
