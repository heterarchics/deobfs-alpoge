module
public import Proofs.divx_iterate_coeff
public import Proofs.adjoin_integral_degree

@[expose] public section

noncomputable section

open char_p_frobenius_coefficients Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {t y : F} {G : k[X][Y]} (hG : transcendental_pair_structure t y G) (ht : dual_separation_condition k t)
include hG ht

theorem transcendental_pair_structure.trace_coefficient_formula (A : k[X][Y]) (j : ℕ) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A * aevalAeval t y (divX_iterate G j) /
      aevalAeval t y (derivative G)) = aeval (AdjoinSimple.gen k t) ((A %ₘ G).coeff j) := by
  have := hG.finite_dimensional_extension_adjoin_eval_coefficients
  have := ht.2
  have h := _root_.bounded_height_framework.linear_recurrence_and_polynomial_bounds.trace_coefficient_formula hG.power_basis_setup_adjoin_top
    (A.map (aeval (AdjoinSimple.gen k t) : k[X] →ₐ[k] k⟮t⟯).toRingHom) j
  rw [hG.power_basis_setup_minpoly_eq, divX_iterate_map_commutes, derivative_map, ← map_modByMonic _ hG.monic, coeff_map,
    aeval_aeval_map_compat, aeval_aeval_map_compat, aeval_aeval_map_compat] at h
  exact h

theorem transcendental_pair_structure.trace_top_coefficient_formula (A : k[X][Y]) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A / aevalAeval t y (derivative G)) =
      aeval (AdjoinSimple.gen k t) ((A %ₘ G).coeff (G.natDegree - 1)) := by
  have := hG.trace_coefficient_formula ht A (G.natDegree - 1)
  rwa [divX_iterate_monic_leading hG.monic hG.power_basis_setup_degree_positive, map_one, mul_one] at this

theorem transcendental_pair_structure.trace_product_derivative_coefficient (A : k[X][Y]) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A) =
      aeval (AdjoinSimple.gen k t) (((A * derivative G) %ₘ G).coeff (G.natDegree - 1)) := by
  rw [← hG.trace_top_coefficient_formula ht, map_mul, mul_div_assoc,
    div_self (hG.minimal_poly_derivative_nonzero_iff.2 ht), mul_one]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
