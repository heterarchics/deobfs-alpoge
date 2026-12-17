import Proofs.submodular_summability_bounds

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.matrix_valuation_lattice_height
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

private theorem submodule_map_inf (A : masking_structure) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.conjugate_tau q (S ⊓ S') = A.B.conjugate_tau q S ⊓ A.B.conjugate_tau q S' := by
  classical
  simpa only [closed_sub_lattice_presentation.rank_one_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection] using A.B.image_intersection q 1 S S'

private theorem join_meet_identity (A : masking_structure) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.local_relation_at_prime q (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.sum_submodule S') =
      (A.B.pl q).T.rel (A.B.conjugate_tau q (S ⊔ S')) (A.B.conjugate_tau q S ⊔ A.B.conjugate_tau q S') := by
  have cast : matrix_map_int_to_ring A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [structure_tate_data.local_relation_at_prime, cast, A.B.sub_module_cond, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]

private theorem frobenius_twist_join_finite (A : masking_structure) (q : Nat.Primes) {S S' : A.M.Sub Unit} (hS : A.sub_module_closure_inductive S)
    (hS' : A.sub_module_closure_inductive S') : (A.B.pl q).T.rel (A.B.conjugate_tau q (S ⊔ S')) (A.B.conjugate_tau q S ⊔ A.B.conjugate_tau q S') ≠ ∞ := by
  have h := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.sum_submodule S') (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule hS hS')
  have hq : ENNReal.ofReal (Real.log q) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast q.2.one_lt))).ne'
  rw [← join_meet_identity]
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h q (by rw [htop, ENNReal.mul_top hq])

theorem frobenius_submodular_inequality : submodular_inequality_b := by
  intro A q S S' n hS hS'
  simp only [structure_tate_data.prime_eval_at_point, structure_tate_data.prime_join_defect, submodule_map_inf]
  exact ring_like_structure_on_relation.height_submodular_inequality_shift_lift_convexity (A.B.approx_dual_basis q S).1 (A.B.approx_dual_basis q S').1 (A.B.approx_dual_basis q _).1
    ((A.B.conjugate_tau q).mono.le_map_sup S S') (frobenius_twist_join_finite A q hS hS') n.pt.2

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.matrix_valuation_lattice_height
