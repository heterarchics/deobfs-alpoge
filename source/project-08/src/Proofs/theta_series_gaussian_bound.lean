module
public import Proofs.theta_series_modular_forms

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open Real UpperHalfPlane valuation_height_bounds_4
open scoped Classical

noncomputable def theta_series_bound_modular_forms_eisenstein_galois (c : ZMod 48) (β : ℝ) : ℝ :=
  ∑' k : ℤ, exp (-β * ((c.val : ℝ) + 48 * k) ^ 2)

def sum_abs_le_theta : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ),
    ∑ x : ZMod p, ‖theta_series_component c τ x‖ ≤ theta_series_bound_modular_forms_eisenstein_galois c (2 * π * τ.im / (48 * p))

def gaussian_tail_estimates : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), 100 ≤ p → τ ∈ ModularGroup.fd →
    theta_series_bound_modular_forms_eisenstein_galois c (4 * π * τ.im / (48 * p)) ≤ 2 * ∑ x : ZMod p, ‖theta_series_component c τ x‖ ^ 2

def theta_series_sq_inequality : Prop :=
  ∀ (c : ZMod 48) (β : ℝ), 0 < β →
    theta_series_bound_modular_forms_eisenstein_galois c β ^ 2 ≤ 4 * (1 + 1 / √β) * theta_series_bound_modular_forms_eisenstein_galois c (2 * β)

def sum_sq_cauchy_schwarz_modular_forms_eisenstein_galois : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), 100 ≤ p → τ ∈ ModularGroup.fd →
    (∑ x : ZMod p, ‖theta_series_component c τ x‖) ^ 2 ≤
      100 * (1 + √(p / τ.im)) * ∑ x : ZMod p, ‖theta_series_component c τ x‖ ^ 2

def inverse_sqrt_bound : Prop := sum_abs_le_theta → gaussian_tail_estimates → theta_series_sq_inequality → sum_sq_cauchy_schwarz_modular_forms_eisenstein_galois

def eta_multiplier_and_cross_term : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p), 5 ≤ p →
    bilinear_sum_over_zmod_p (theta_series_component c τ) a b = ∑' d : ℤ, ∑' j : ℤ,
      if ((48 * d : ℤ) : ZMod p) = a then
        (exp (-(48 * π * τ.im * d ^ 2 / p)) *
          exp (-(π * τ.im * ((2 * c.val : ℝ) + 48 * d + 96 * j) ^ 2 / (48 * p))) : ℂ) *
          Complex.exp (2 * π * Complex.I * ((2 * c.val : ℝ) + 48 * d + 96 * j) *
            (τ.re * d / p - ((48 : ZMod p)⁻¹ * b).val / p))
      else 0

def gaussian_sum_bound_modular_forms_eisenstein_galois : Prop :=
  ∀ (β θ : ℝ) (u₀ : ℤ) (M : ℕ), 0 < β → 1 ≤ M →
    ‖∑' j : ℤ, (exp (-β * ((u₀ : ℝ) + M * j) ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * ((u₀ : ℝ) + M * j) * θ)‖ ≤
      (1 + 2 * √(π / β) / M) * exp (-(π ^ 2 * (M * θ - round (M * θ)) ^ 2 / (β * M ^ 2)))

def theta_coefficient_bound_or_structure : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), (2 : ℝ) ^ 200 ≤ p → τ ∈ ModularGroup.fd →
    τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) → ∀ a b : ZMod p,
      ‖bilinear_sum_over_zmod_p (theta_series_component c τ) a b‖ ≤ (∑ x : ZMod p, ‖theta_series_component c τ x‖ ^ 2) / (p : ℝ) ^ 9 ∨
        ∃ a' b' : ℤ, a = 48 * a' ∧ 2 * b = b' ∧ |(a' : ℝ)| ≤ log p * √(p / τ.im) ∧
          |(b' : ℝ)| ≤ 100 * log p * √(p * τ.im)

def theta_series_norm_bounds : Prop := eta_multiplier_and_cross_term → gaussian_sum_bound_modular_forms_eisenstein_galois → gaussian_tail_estimates → theta_coefficient_bound_or_structure

def secondary_proposition_chain : Prop := sum_sq_cauchy_schwarz_modular_forms_eisenstein_galois → theta_coefficient_bound_or_structure → valuation_height_bounds_4.theta_sum_and_bilinear_bound

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
