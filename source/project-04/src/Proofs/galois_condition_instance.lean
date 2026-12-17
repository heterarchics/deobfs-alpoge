module
public import Proofs.eisenstein_series_identities

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane

theorem galois_condition_instance (hL : j_equals_analytic_j_valuation_height_bounds_5) : theta_cubic_identities := by
  intro p _ v τ
  rw [← hL τ]
  have hd := discriminant_nonzero_valuation_height_bounds_5_3 τ
  have hD : 1728 * discriminant_j_invariant τ = eisenstein_g2_scaled τ ^ 3 - eisenstein_g3_scaled τ ^ 2 := by
    rw [discriminant_j_invariant]
    ring
  simp only [scaled_weierstrass_triple, j_invariant_ratio]
  constructor
  · field_simp
    linear_combination (eisenstein_g2_scaled τ ^ 2 * weierstrass_p_at_lattice_point p v τ ^ 2) * hD
  · field_simp
    linear_combination (eisenstein_g2_scaled τ ^ 3 * eisenstein_g3_scaled τ * weierstrass_p_at_lattice_point p v τ ^ 3) * hD

end valuation_height_bounds_4
