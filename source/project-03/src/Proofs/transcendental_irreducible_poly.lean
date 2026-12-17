module
public import Proofs.adjoin_integral_degree

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

theorem transcendental_pair_structure.irreducible {k L : Type} [Field k] [Field L] [Algebra k L] {x y : L} {G : k[X][Y]}
    (h : transcendental_pair_structure x y G) : Irreducible G := by
  have := h.finite_dimensional_extension_adjoin_eval_coefficients
  have hirr : Irreducible (minpoly k⟮x⟯ y) := minpoly.irreducible (IsIntegral.of_finite k⟮x⟯ y)
  rw [h.power_basis_setup_minpoly_eq] at hirr
  exact h.monic.irreducible_of_irreducible_map _ _ hirr

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
