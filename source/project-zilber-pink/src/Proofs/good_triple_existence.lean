import Proofs.reindex_structure_transfer
import Proofs.product_multilinear_transfer

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.U
open almost_complex_lattice_automorphic

theorem nat_poly_bound_growth_bound_predicates : matrix_transform_vanishing := fun D j => by
  obtain ⟨E, e, h⟩ := matrix_eigenvalue_lattice.nat_poly_bound_growth_bound_predicates D j
  refine ⟨E, e, h, fun R ⟨b, s, a⟩ l => ?_⟩
  have r : R ≤ R * R := Nat.le_mul_self R
  have r' : (R : ℤ) ≤ (R * R : ℕ) := Nat.cast_le.2 r
  refine ⟨le_trans b r, ⟨?_, fun k l m => ?_⟩, fun k => ?_⟩
  · have := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
    exact this.ge.trans (Nat.mul_le_mul l s.1)
  · rcases h.c e k l m with o | ⟨a, b, d, o⟩ <;> rw [o]
    exacts [Nat.cast_nonneg _, (s.2 a b d).trans r']
  · obtain ⟨P, p, q, t, u⟩ := a ((e.symm k.1).2, ())
    exact ⟨P, p, q.trans r, fun i => (t i).trans r', by rw [h.2.2]; exact u⟩
theorem sigma_maps_into_ball (ch : N.arc_relation_property) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (lv : F.theta_abelian_variety_heights) (base : divisibility_base_property) (weight_ker_subgroup : approximate_eigenvector_condition) (dq : matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) : transfer_structural_properties :=
  fun _ _ _ _ C h => matrix_eigenvalue_lattice.sigma_maps_into_ball ch cn lv dvd_rfl base weight_ker_subgroup dq three_pos C h

end fast_growing_bounds_algebraic.U
