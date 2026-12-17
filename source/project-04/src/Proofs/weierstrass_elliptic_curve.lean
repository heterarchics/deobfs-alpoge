module
public import Proofs.weierstrass_torsion_height_bounds

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds

open WeierstrassCurve

private lemma discriminant_of_scaled_g2_g3 (g₂ g₃ : ℂ) :
    (weierstrass_curve_from_c4_c6 (g₂ / 108) (g₃ / 216)).Δ = g₂ ^ 3 - 27 * g₃ ^ 2 := by
  simp only [weierstrass_curve_from_c4_c6, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma b2_of_scaled_g2_g3_is_zero (g₂ g₃ : ℂ) : (weierstrass_curve_from_c4_c6 (g₂ / 108) (g₃ / 216)).b₂ = 0 := by
  simp [weierstrass_curve_from_c4_c6, WeierstrassCurve.b₂]

private lemma scaled_g2_g3_satisfies_predicate (Λ : PeriodPair) :
    period_pair_matches_invariants (weierstrass_curve_from_c4_c6 (Λ.g₂ / 108) (Λ.g₃ / 216)) Λ := by
  constructor <;>
  · simp only [weierstrass_curve_from_c4_c6, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring

private lemma weierstrass_p_satisfies_curve_equation (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    (weierstrass_curve_from_c4_c6 (Λ.g₂ / 108) (Λ.g₃ / 216)).toAffine.Equation (Λ.weierstrassP z)
      (Λ.derivWeierstrassP z / 2) := by
  rw [Affine.equation_iff]
  have h := Λ.derivWeierstrassP_sq z hz
  simp only [weierstrass_curve_from_c4_c6]
  linear_combination h / 4

theorem lattice_torsion_from_weierstrass_surjectivity : lattice_torsion_implication := by
  intro g_norm_bound Λ z n hΔ hz hnz
  have delta_eq_pow : (weierstrass_curve_from_c4_c6 (Λ.g₂ / 108) (Λ.g₃ / 216)).Δ ≠ 0 := by rw [discriminant_of_scaled_g2_g3]; exact hΔ
  have heq := weierstrass_p_satisfies_curve_equation Λ hz
  have hns := (Affine.equation_iff_nonsingular_of_Δ_ne_zero delta_eq_pow).mp heq
  refine ⟨hns, ?_⟩
  obtain ⟨φ, -, existence_of_differentiable_determinant_function, hx⟩ := g_norm_bound _ Λ (scaled_g2_g3_satisfies_predicate Λ)
  have hnφ : n • φ z = 0 := by
    rw [← map_nsmul, existence_of_differentiable_determinant_function, nsmul_eq_mul]
    exact hnz
  have hxz := hx z hz
  rw [b2_of_scaled_g2_g3_is_zero, zero_div, sub_zero] at hxz
  cases hφ : φ z with
  | zero => exact absurd ((existence_of_differentiable_determinant_function z).1 hφ) hz
  | some x' y' h' =>
    rw [hφ] at hxz hnφ
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hxz
    subst hxz
    rcases Affine.Y_eq_of_X_eq heq h'.1 rfl with hy | hy
    · subst hy
      exact hnφ
    · have hP : (Affine.Point.some _ _ hns) = -Affine.Point.some _ _ h' := by
        simp only [Affine.Point.neg_some, hy]
      rw [hP, smul_neg, hnφ, neg_zero]

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds
