module
public import Proofs.weierstrass_period_lattice_2
public import Proofs.eisenstein_series_formulas

@[expose] public section

namespace valuation_height_bounds_4

open Real UpperHalfPlane

theorem eisenstein_g2_g3_formula_instance : eisenstein_g2_g3_formula := by
  intro τ μ L hμ h₁ h₂
  have hL : L = modular_form_sl2z_action.padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas τ μ hμ := by
    obtain ⟨ω₁, ω₂, h⟩ := L
    simp only at h₁ h₂
    subst h₁ h₂
    simp only [modular_form_sl2z_action.padic_integrality.period_pair_from_tau_mu_weierstrass_eisenstein_period_formulas, PeriodPair.mk.injEq, and_true]
    ring
  subst hL
  exact ⟨modular_form_sl2z_action.padic_integrality.g_two_formula τ μ hμ,
    modular_form_sl2z_action.padic_integrality.g3_of_scaled_eisenstein_construction τ μ hμ⟩

end valuation_height_bounds_4
