module
public import Proofs.eisenstein_series_formulas_2
public import Proofs.weierstrass_lattice_eq
public import Proofs.elliptic_curve_j_scaling
public import Proofs.upper_half_plane_lattice

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem same_image_implies_SL2Z_equivalence {τ₁ τ₂ : ℍ} (h : modular_j_invariant_ratio τ₁ = modular_j_invariant_ratio τ₂) :
    ∃ g : SL(2, ℤ), g • τ₁ = τ₂ := by
  obtain ⟨μ, hμ, h₄, h₆⟩ := modular_form_scaling_from_j_invariant h
  have hν : μ⁻¹ ≠ 0 := inv_ne_zero hμ
  refine same_lattice_implies_sl2z_equiv hν (lattice_eq_of_g2_g3 ?_ ?_)
  · rw [eisenstein_g2_formula, eisenstein_g2_formula, h₄]
    field_simp
  · rw [eisenstein_g3_formula, eisenstein_g3_formula, h₆]
    field_simp

end valuation_height_bounds_4
