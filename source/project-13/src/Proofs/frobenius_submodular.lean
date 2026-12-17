import Proofs.submodular_modular_symbol

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.matrix_valuation_lattice_height
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

private theorem lattice_map_inf (A : masking_structure) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.map_stab q (S ⊓ S') = A.B.map_stab q S ⊓ A.B.map_stab q S' := by
  classical
  simpa only [closed_sub_lattice_presentation.rank_one_eq_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one] using A.B.index_map_matrix q 1 S S'

private theorem prime_level_join_relation (A : masking_structure) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.local_relation_at_prime q (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.Sub_sum S') =
      (A.B.pl q).T.rel (A.B.map_stab q (S ⊔ S')) (A.B.map_stab q S ⊔ A.B.map_stab q S') := by
  have cast : matrix_map_int_to_ring A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [witt_vector_structure_algebraic_number_theory_minkowski.local_relation_at_prime, cast, A.B.sub_module_cond, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

private theorem rel_join_ne_infinity (A : masking_structure) (q : Nat.Primes) {S S' : A.M.Sub Unit} (hS : A.sub_module_closure_inductive S)
    (hS' : A.sub_module_closure_inductive S') : (A.B.pl q).T.rel (A.B.map_stab q (S ⊔ S')) (A.B.map_stab q S ⊔ A.B.map_stab q S') ≠ ∞ := by
  have h := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.Sub_sum S')
      (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_sum hS hS')
  have hq : ENNReal.ofReal (Real.log q) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast q.2.one_lt))).ne'
  rw [← prime_level_join_relation]
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h q (by rw [htop, ENNReal.mul_top hq])

theorem frobenius_submodular_inequality : submodular_inequality_b := by
  intro A q S S' n hS hS'
  simp only [witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point, witt_vector_structure_algebraic_number_theory_minkowski.sup_relation_real, lattice_map_inf]
  exact ring_like_structure_on_relation.submodular_inequality_shift_lift_convexity (A.B.approx_dual_basis q S).1 (A.B.approx_dual_basis q S').1 (A.B.approx_dual_basis q _).1
    ((A.B.map_stab q).mono.le_map_sup S S') (rel_join_ne_infinity A q hS hS') n.pt.2

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.matrix_valuation_lattice_height
