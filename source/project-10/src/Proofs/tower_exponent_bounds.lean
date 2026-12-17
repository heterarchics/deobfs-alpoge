module
public import Proofs.composite_bound_functions

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def constant_a_valuation_height_bounds_5 : ℕ := 35

def linear_function_p (P : ℕ → ℕ) : ℕ := 104 * P 0 + 4

def encoding_g_c (g c : ℕ) : ℕ := g + 10 ^ 21 * (c + 1) + 16

def combined_parameter_value : ℕ := encoding_g_c constant_a_valuation_height_bounds_5 (linear_function_p composite_bound_function_valuation_height_bounds_5)

noncomputable def inverse_polynomial_bound (A n : ℕ) : ℝ := 1 / (6 * ((A : ℝ) + 1) * ((n : ℝ) + 1))

def tower_exponent_bound_valuation_height_bounds_5_3 (A n : ℕ) : ℕ :=
  3 ^ (3 * ((A + 1) + 1 + (A + 1) ^ 2) + 6 +
    3 ^ 25 * (192 * 3 ^ 50 * (A + 1) ^ 2 * (n + 1) ^ 2) ^ (24 * (A + 1) * (n + 1)))

def scaled_function_d (D : ℕ → ℕ) (n : ℕ) : ℕ := 320 * 3 ^ 44 * D n

def factorial_max_bound (A : ℕ) (L : ℕ → ℕ → ℕ) (V : ℕ → ℕ) (r n : ℕ) : ℕ :=
  r.factorial * max (L A n * (6 * (A + 1) * (n + 1)) ^ r) (V n * (n + 4) ^ r)

def specialized_bound_function : ℕ → ℕ → ℕ :=
  factorial_max_bound combined_parameter_value tower_exponent_bound_valuation_height_bounds_5_3 (scaled_function_d c_n_definition)

def constant_2_pow_26 : ℕ := 2 ^ 26

def triple_bound_valuation_height_bounds_5 (r n : ℕ) : ℕ := 3 * specialized_bound_function r n

def gamma_function_exponential_bound (C : ℕ) : Prop :=
  ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖(Complex.Gamma s)⁻¹‖ ≤ exp (C * (1 + |s.im|))

def cusp_form_slash_bound_valuation_height_bounds_5_3 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → coeffs_match_qexpansion f a →
    divisor_bound_coefficients a → ∀ (σ : SL(2, ℤ)) (τ : ℍ), 2 ≤ τ.im →
      ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ‖ ≤ C * (M : ℝ) ^ 3 * exp (-τ.im / M)

def lfunction_growth_bound (C : ℕ) : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → coeffs_match_qexpansion f a →
    divisor_bound_coefficients a → analytic_continuation_of_lseries a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (C * (1 + |s.im| + log M))

def lfunction_nonvanishing_bound (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ (A n : ℕ) (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G → (∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (A * (1 + |s.im| + m))) →
      ∀ s : ℂ, ‖s - 1‖ ≤ inverse_polynomial_bound A n → ‖G s‖ ≤ L A n * exp (m / ((n : ℝ) + 1))

def lfunction_near_one_bound (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → coeffs_match_qexpansion f a →
    divisor_bound_coefficients a → analytic_continuation_of_lseries a G → is_period_function f →
      ∀ s : ℂ, ‖s - 1‖ ≤ 1 / ((n : ℝ) + 4) → ‖G s‖ ≤ C n * (M : ℝ) ^ (1 / 4 + 1 / ((n : ℝ) + 1))

def derivative_lfunction_bound (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (r n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ) (θ : ℝ), 1 ≤ M →
    coeffs_match_qexpansion f a → a 1 = 1 → divisor_bound_coefficients a → analytic_continuation_of_lseries a G → valid_params_structure f G θ →
      ‖iteratedDeriv r G 1‖ ≤ C r n * (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1))

def small_prime_not_dividing (C : ℕ) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ C * log (2 * M)

def derivative_lfunction_weierstrass_bound_valuation_height_bounds_5_2 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (r n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), elliptic_cusp_form_setup W L f →
    analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G → valid_params_structure f G θ → ∀ Ω : ℝ,
      (Ω = real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) →
        ‖iteratedDeriv r G 1‖ ≤ C r n * (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1)) *
          curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω

def grand_rh_re_formulation_valuation_height_bounds_5_3 : Prop := gamma_function_exponential_bound constant_a_valuation_height_bounds_5

def cusp_bound_from_prime_bound : Prop :=
  ∀ P : ℕ → ℕ, fourier_series_integral_formula_valuation_height_bounds_5_3 → product_measure_concentration → sl2z_action_invariance_valuation_height_bounds_5_3 → cusp_form_norm_bound_property P →
    cusp_form_slash_bound_valuation_height_bounds_5_3 (linear_function_p P)

def lfunction_growth_from_cusp_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ g c : ℕ, mellin_lfunction_identity → cusp_form_slash_bound_valuation_height_bounds_5_3 c → gamma_function_exponential_bound g →
    lfunction_growth_bound (encoding_g_c g c)

def nonvanishing_with_explicit_bound : Prop := lfunction_nonvanishing_bound tower_exponent_bound_valuation_height_bounds_5_3

def near_one_bound_from_grh : Prop :=
  ∀ D : ℕ → ℕ, mellin_lfunction_identity → divisor_count_bound_property_valuation_height_bounds_5 D → gamma_function_exponential_bound constant_a_valuation_height_bounds_5 →
    lfunction_near_one_bound (scaled_function_d D)

def derivative_bound_from_growth_nonvanishing : Prop :=
  ∀ (A : ℕ) (L : ℕ → ℕ → ℕ) (V : ℕ → ℕ), lfunction_growth_bound A → lfunction_nonvanishing_bound L →
    lfunction_near_one_bound V → derivative_lfunction_bound (factorial_max_bound A L V)

def prime_bound_explicit : Prop := small_prime_not_dividing constant_2_pow_26

def weierstrass_derivative_bound : Prop :=
  ∀ C : ℕ → ℕ → ℕ, lfunction_is_hasse → local_root_bounds_and_continuity → derivative_lfunction_bound C → height_lower_bound_c4_c6 →
    lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2 → derivative_lfunction_weierstrass_bound_valuation_height_bounds_5_2 (fun r n => 3 * C r n)

def computability_of_explicit_constants : Prop :=
  Computable₂ tower_exponent_bound_valuation_height_bounds_5_3 ∧ Computable₂ specialized_bound_function ∧ Computable₂ triple_bound_valuation_height_bounds_5

end valuation_height_bounds_4
