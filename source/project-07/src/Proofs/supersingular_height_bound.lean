module
public import Proofs.weierstrass_torsion_height

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def trace_zero_nonsingular_det {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  J.trace = 0 ∧ ∀ a : ZMod p, a ^ 2 + J.det ≠ 0

def supersingular_reduction_condition {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e J, full_p_torsion_embedding W p e ∧ trace_zero_nonsingular_det J ∧ ∀ σ, ∃ s : ℤˣ, ∀ a b,
    galois_action_on_weierstrass_points W σ (e a) = e b → galois_action_on_weierstrass_points W σ (e (a ᵥ* J)) = (s : ℤ) • e (b ᵥ* J)

def cm_by_integer_multiplication {F : Type} [Field F] (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair), period_pair_matches_invariants (W.map σ) L → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def security_parameter_bound : ℕ := 2 ^ 2 ^ 160

def height_bound_disjunction : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    security_parameter_bound ≤ p → 2 * finrank ℚ F + 1 < p → supersingular_reduction_condition W p →
      ht (j_invariant_variant W) ≤ log p ^ 21 ∨
        normalized_varying_places_height (j_invariant_variant W / 1728) ≤ (23 / 24 + 1 / p) * ht (j_invariant_variant W) + 50 * log p

def height_bound_with_discriminant_valuation_height_bounds_5 : Prop :=
  ∀ (d : ℕ) (A : ℝ), extended_graph_type d (1 / 50) A → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → security_parameter_bound ≤ p → 2 * d + 1 < p →
      supersingular_reduction_condition W p → ht (j_invariant_variant W) ≤ log p ^ 21 + 50 * |A| * (1 + log |(discr F : ℝ)|)

def prime_polynomial_bound_in_height (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → cm_by_integer_multiplication W →
    p.Prime → supersingular_reduction_condition W p → (p : ℝ) ≤ c * (finrank ℚ F + ht (j_invariant_variant W)) ^ γ

def explicit_prime_bound_expanded : Prop :=
  ∀ (c γ d : ℕ) (A : ℝ), prime_polynomial_bound_in_height c γ → extended_graph_type d (1 / 50) A →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (W : WeierstrassCurve F) (p : ℕ),
      W.Δ ≠ 0 → cm_by_integer_multiplication W → p.Prime → supersingular_reduction_condition W p →
        (p : ℝ) ≤ security_parameter_bound + 2 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
          c * (2 * (d + 50 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ

def is_valid_theta_kernel (n : ℕ) (κ : (Fin 3 → ℤ) → ℤ) : Prop :=
  (∀ v, κ v ^ 2 = if (6 : ℤ) ∣ ∑ i, v i ∧ v ⬝ᵥ v ≡ 2 * n [ZMOD 48] then 1 else 0) ∧
  (∀ v w, κ (v + 24 • w) = κ v) ∧ ∀ t : ℤ, IsCoprime t 6 → ∃ c : ℂ, ∀ x : Fin 3 → ℤ,
    ∑ y : Fin 3 → Fin 24, (κ fun i => (y i : ℕ)) *
      Complex.exp (-2 * π * Complex.I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) = c * κ x

def is_admissible_triple_valuation_height_bounds_5 (p n s k : ℕ) : Prop :=
  (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p ∧
    (p % 3 = 2 ∧ s = 1 ∧ k = 2 ∨ p % 3 = 1 ∧ s = 17 ∧ k = 10)

variable {p : ℕ} [Fact p.Prime]

noncomputable def theta_series_mod_p (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ) (x : Fin 3 → ZMod p) : ℂ :=
  ∑' v : Fin 3 → ℤ, if (fun i => (v i : ZMod p)) = x then
    κ v * Complex.exp (2 * π * Complex.I * τ * (v ⬝ᵥ v : ℤ) / (48 * p)) else 0

noncomputable def eta_power_theta_series (κ : (Fin 3 → ℤ) → ℤ) (s : ℕ) (τ : ℍ) (x : Fin 3 → ZMod p) : ℂ :=
  theta_series_mod_p κ τ x * ModularForm.eta τ ^ s

noncomputable def scaled_additive_character (t : ZMod p) : ℂ := ZMod.stdAddChar ((48 : ZMod p)⁻¹ * t)

noncomputable def cyclotomic_subring (p : ℕ) [Fact p.Prime] : Subring ℂ :=
  Subring.closure {(ZMod.stdAddChar (1 : ZMod p) : ℂ)}

def is_valid_weil_representation (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) : Prop :=
  (∀ g, ρ g * (ρ g)ᴴ = 1) ∧ (∀ g x y, (p : ℂ) ^ 2 * ρ g x y ∈ cyclotomic_subring p) ∧
  (∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∃ c : ℂ, ∀ x y,
    ρ g x y = c * scaled_additive_character ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0)) ∧
  ∀ g : SL(2, ZMod p), g 1 0 = 0 → ∃ c : ℂ, (g 0 0 = 1 → c = 1) ∧ ∀ x y,
    ρ g x y = if y = g 0 0 * x then c * scaled_additive_character (g 0 0 * g 0 1 * x ^ 2) else 0

noncomputable def weil_tensor_action (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) : ℂ := ∑ y : Fin 3 → ZMod p, (∏ i, ρ g (x i) (y i)) * φ y

noncomputable def stabilizer_orbit_set (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Finset SL(2, ZMod p) :=
  Finset.univ.filter fun g => g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)

noncomputable def orbit_sum_weil_action (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ stabilizer_orbit_set J, weil_tensor_action ρ g φ

def is_scaled_eisenstein_pair (c₄ c₆ : ℂ) (τ : ℍ) (μ : ℂ) : Prop :=
  μ ≠ 0 ∧ c₄ = μ ^ 4 * ModularForm.E₄ τ ∧ c₆ = μ ^ 6 * ModularForm.E₆ τ

end valuation_height_bounds_4
