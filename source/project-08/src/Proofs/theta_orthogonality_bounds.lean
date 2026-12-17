module
public import Proofs.modular_form_nonvanishing

@[expose] public section

namespace valuation_height_bounds_4

open Real UpperHalfPlane

def theta_near_orthogonality : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ), security_parameter_bound ≤ p → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im →
      (∀ c : ZMod 48, 0 < ∑ x : ZMod p, ‖theta_series_component c τ x‖ ^ 2) ∧
      ∀ c c' : ZMod 48, c ≠ c' →
        ‖∑ x : ZMod p, theta_series_component c τ x * (starRingEnd ℂ) (theta_series_component c' τ x)‖ ≤
          (p : ℝ)⁻¹ * √(∑ x : ZMod p, ‖theta_series_component c τ x‖ ^ 2) *
            √(∑ x : ZMod p, ‖theta_series_component c' τ x‖ ^ 2)

def theta_torsion_shift_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (a : ZMod p), security_parameter_bound ≤ p → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → a ≠ 1 → a ≠ -1 → (∃ n ∈ Finset.Icc 1 5, a ^ n = 1 ∨ a ^ n = -1) →
      ∀ c c' : ZMod 48, c ≠ 0 →
        ∑ x : ZMod p, ‖theta_series_component c τ (a * x)‖ * ‖theta_series_component c' τ x‖ ≤
          (log p)⁻¹ * √(∑ x : ZMod p, ‖theta_series_component c τ x‖ ^ 2) *
            √(∑ x : ZMod p, ‖theta_series_component c' τ x‖ ^ 2)

def hypothesis_chain_valuation_height_bounds_5_2 : Prop :=
  theta_sum_and_bilinear_bound → theta_near_orthogonality → theta_torsion_shift_bound → period_nonvanishing_special_n

end valuation_height_bounds_4
