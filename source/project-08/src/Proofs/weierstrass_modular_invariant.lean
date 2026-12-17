module
public import Proofs.period_pair_lattice
public import Proofs.eisenstein_series_formulas_2

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane

theorem weierstrass_c4_cubed_over_delta {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : period_pair_matches_invariants W L) {τ : ℍ} {μ : ℂ} (hμ : μ ≠ 0)
    (h : L.lattice = (period_pair_of_upper_half_plane τ μ hμ).lattice) : W.c₄ ^ 3 / W.Δ = modular_j_invariant_ratio τ := by
  obtain ⟨h₂, h₃⟩ := hL
  have hP : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hD : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have hg₂ : L.g₂ = (period_pair_of_upper_half_plane τ μ hμ).g₂ := by
    rw [PeriodPair.g₂, PeriodPair.g₂, period_pair_lattice_determines_G h]
  have hg₃ : L.g₃ = (period_pair_of_upper_half_plane τ μ hμ).g₃ := by
    rw [PeriodPair.g₃, PeriodPair.g₃, period_pair_lattice_determines_G h]
  have hc₄ : W.c₄ = (2 * (Real.pi : ℂ)) ^ 4 * ModularForm.E₄ τ / μ ^ 4 := by
    have := h₂.symm.trans (hg₂.trans (eisenstein_g2_formula τ μ hμ))
    field_simp at this ⊢
    linear_combination this
  have c6_ne_zero : W.c₆ = (2 * (Real.pi : ℂ)) ^ 6 * ModularForm.E₆ τ / μ ^ 6 := by
    have := h₃.symm.trans (hg₃.trans (eisenstein_g3_formula τ μ hμ))
    field_simp at this ⊢
    linear_combination this
  have hΔ : W.Δ = (2 * (Real.pi : ℂ)) ^ 12 * ModularForm.discriminant τ / μ ^ 12 := by
    apply mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0)
    rw [W.c_relation, hc₄, c6_ne_zero, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    field_simp
  rw [modular_j_invariant_ratio, hc₄, hΔ]
  field_simp

end valuation_height_bounds_4
