module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem eval_constant_polynomial_theorem : eval_constant_polynomial_weighted_homogeneity_frobenius_approximation := by
  intro p _ a b x f
  have hz : ∀ i : Fin 2, (int_to_witt_vector p (base_ring_p p) x i).coeff 0 = (x i : base_ring_p p) := fun i =>
    map_intCast (WittVector.constantCoeff (p := p) (R := base_ring_p p)) (x i)
  simp only [specialized_evaluation_weighted_homogeneity_frobenius_approximation, pair_shift, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, lo, ev, aeval_rename]
  rw [show (fun i => (x i : base_ring_p p)) = fun i => (int_to_witt_vector p (base_ring_p p) x (pair_to_fin2 i 0).1.1).coeff (pair_to_fin2 i 0).1.2 from
    funext fun i => (hz i).symm]
  rfl

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
