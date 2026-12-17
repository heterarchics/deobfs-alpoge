import Proofs.intertwining_subalgebra_cone

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.flattening_exists
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
variable {H D : data_bundle_almost_complex_lattice_automorphic} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem phi_preserves_bracket (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (x : vec_2 H.n ℝ) : ad D.L ℝ (map_to_real_x φ *ᵥ x) * map_to_real_x φ = map_to_real_x φ * ad H.L ℝ x := by
  induction (mem_real_span_top : x ∈ _) using Submodule.span_induction with
  | mem x b =>
    obtain ⟨x, -, rfl⟩ := b
    rw [coe_matrix_vecMul_commute, ad_real_commutes_with_coe, ad_real_commutes_with_coe, ← rat_det_mul, ← a, rat_det_mul]
  | zero => simp [ad_zero_simultaneous_diagonalization_lie]
  | add x z _ _ a b => rw [mulVec_add, ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, intertwine_add a b]
  | smul c x _ a => rw [mulVec_smul, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, intertwine_smul c a]
end fast_growing_bounds_algebraic.irreducible_triple_structure.flattening_exists
