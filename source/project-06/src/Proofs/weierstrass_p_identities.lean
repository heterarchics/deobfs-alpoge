module

public import Proofs.weierstrass_addition_formula_2

@[expose] public section

namespace valuation_height_bounds_3

open WeierstrassCurve

private theorem weierstrass_polynomial_shifted (W : WeierstrassCurve ℂ) (X : ℂ) :
    weierstrass_cubic_polynomial W (X - W.b₂ / 12) = 4 * X ^ 3 - W.c₄ / 12 * X - W.c₆ / 216 := by
  simp only [weierstrass_cubic_polynomial, c₄, c₆]
  ring

private theorem weierstrass_equation_reformulated (W : WeierstrassCurve ℂ) (x y : ℂ) :
    W.toAffine.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = weierstrass_cubic_polynomial W x := by
  rw [Affine.equation_iff]
  simp only [weierstrass_cubic_polynomial, b₂, b₄, b₆]
  constructor <;> intro h
  · linear_combination 4 * h
  · linear_combination h / 4

private theorem period_pair_discriminant {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : period_pair_matches_invariants W L) : weierstrass_discriminant_valuation_height_bounds_5 L = W.Δ := by
  rw [weierstrass_discriminant_valuation_height_bounds_5, hL.1, hL.2]
  linear_combination -W.c_relation / 1728

private theorem weierstrass_p_deriv_squared_identity {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : period_pair_matches_invariants W L) {z : ℂ} (hz : z ∉ L.lattice) :
    L.derivWeierstrassP z ^ 2 = weierstrass_cubic_polynomial W (weierstrass_x_coord_valuation_height_bounds_5_2 W L z) := by
  rw [L.derivWeierstrassP_sq z hz, weierstrass_x_coord_valuation_height_bounds_5_2, weierstrass_polynomial_shifted, hL.1, hL.2]

private theorem weierstrass_deriv_zeta_relation (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) :
    2 * weierstrass_y_coord_valuation_height_bounds_5_2 W L z + W.a₁ * weierstrass_x_coord_valuation_height_bounds_5_2 W L z + W.a₃ = L.derivWeierstrassP z := by
  rw [weierstrass_y_coord_valuation_height_bounds_5_2]
  ring

theorem weierstrass_bijection_from_prereqs_valuation_height_bounds_5_2 : weierstrass_bijection_from_prereqs_valuation_height_bounds_5_3 := by
  intro hF hH W L hL
  have hΔ : W.Δ ≠ 0 := period_pair_discriminant hL ▸ (hH L).1
  refine ⟨fun z hz ↦ ?_, fun x y h ↦ ?_⟩
  · rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, weierstrass_equation_reformulated,
      weierstrass_deriv_zeta_relation, weierstrass_p_deriv_squared_identity hL hz]
  obtain ⟨z, hz, hzx⟩ := (hF L).1 (x + W.b₂ / 12)
  have hx : weierstrass_x_coord_valuation_height_bounds_5_2 W L z = x := by
    rw [weierstrass_x_coord_valuation_height_bounds_5_2, hzx]
    ring
  have hsq : L.derivWeierstrassP z ^ 2 = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
    rw [weierstrass_p_deriv_squared_identity hL hz, hx, (weierstrass_equation_reformulated W x y).1 h]
  obtain hz' | hz' := sq_eq_sq_iff_eq_or_eq_neg.1 hsq
  · refine ⟨z, hz, hx, ?_⟩
    rw [weierstrass_y_coord_valuation_height_bounds_5_2, hx, hz']
    ring
  · have hnx : weierstrass_x_coord_valuation_height_bounds_5_2 W L (-z) = x := by rw [weierstrass_x_coord_valuation_height_bounds_5_2, L.weierstrassP_neg, ← weierstrass_x_coord_valuation_height_bounds_5_2, hx]
    refine ⟨-z, by rwa [neg_mem_iff], hnx, ?_⟩
    rw [weierstrass_y_coord_valuation_height_bounds_5_2, hnx, L.derivWeierstrassP_neg, hz']
    ring

end valuation_height_bounds_3
