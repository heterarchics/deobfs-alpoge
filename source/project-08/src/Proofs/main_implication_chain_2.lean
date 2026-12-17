module
public import Proofs.weierstrass_torsion_formula

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries

theorem main_implication_chain_holds_valuation_height_bounds_5_3 : main_implication_chain_hahn_series := by
  intro h_g_intro h_eval_formulas h_intro_var_34 K _ _ p j₀ a b l θ T x₁ x_power_series hp p_ge_five hπ hT h₁ hₗ h_rotation_invariant
  obtain ⟨φ, hφ⟩ := h_g_intro K p j₀ a b l θ T x₁ x_power_series hp p_ge_five hπ hT h₁ hₗ h_rotation_invariant
  exact ⟨coeff 1 φ, φ, h_eval_formulas K p j₀ a b l θ T x₁ x_power_series φ hp p_ge_five hπ hT h₁ hₗ h_rotation_invariant hφ,
    h_intro_var_34 K p j₀ a b l θ T x₁ x_power_series φ hp p_ge_five hπ hT h₁ hₗ h_rotation_invariant hφ, hφ.2⟩

end valuation_height_bounds_4
