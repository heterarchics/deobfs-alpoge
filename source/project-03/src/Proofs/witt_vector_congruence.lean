module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem opaque_theorem_19 : constant_coeff_congruence_weighted_homogeneity_frobenius_approximation := by
  intro p _ Φ
  have hu : ∀ i : Fin 2, WittVector.constantCoeff (teichm_ller_lift p uniform_degree_two (base_ring_p p) i) = X (pair_to_fin2 i 0) := fun i => by
    show (teichm_ller_lift p uniform_degree_two (base_ring_p p) i).coeff 0 = _
    simp [teichm_ller_lift, WittVector.coeff_mk, pair_to_fin2]
  show WittVector.constantCoeff (aeval (teichm_ller_lift p uniform_degree_two (base_ring_p p)) Φ) = lo p (reduce_phi_mod_p p Φ)
  induction Φ using MvPolynomial.induction_on with
  | C n => simp [lo, reduce_phi_mod_p]
  | add f g hf hg => simp only [map_add, reduce_phi_mod_p] at hf hg ⊢; rw [hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, reduce_phi_mod_p, aeval_X, hu] at hf ⊢
    rw [hf]
    simp [lo]

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
