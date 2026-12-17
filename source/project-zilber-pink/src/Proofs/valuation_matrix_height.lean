import Proofs.adjoint_jacobi_identity
import Proofs.bruhat_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant
open Matrix

theorem instance_valuation_matrix_and_height_bound : evaluation_subspace.alg_closed_G_characterization := fun _ _ _ σ => by
  obtain ⟨c, -, c1⟩ := σ.parameterized_level_map
  refine ⟨c, fun k _ _ ok ψ a f => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.at_4
  refine algebraic_group_decomposition.torus_in_group_G (δ.tor a.2 a.1.exists_right_inv.choose_spec (fun i j t => ?_) fun _ => trivial)
  have e := congrFun₂ (a.2 h) i j
  rw [f h h0, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at e
  exact (d2 i j (sub_ne_zero.1 t)).mul_right_eq_zero.1 e
theorem artin_schreier_vanishing (hR : algebraic_group_decomposition.definable_lattice_transfer) (hB : algebraic_group_decomposition.prime_field_extension) (log_height_bound_10 : algebraic_group_decomposition.Weyl_group_bounded_transversal) (hA : algebraic_group_decomposition.structural_axioms) (hI : algebraic_group_decomposition.product_in_number_field) : evaluation_subspace.standard_implies_polys := evaluation_subspace.standard_implies_polynomial_bound hR hB log_height_bound_10 hA hI instance_valuation_matrix_and_height_bound

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant
