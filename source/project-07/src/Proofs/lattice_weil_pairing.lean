module
public import Proofs.weierstrass_isogeny_lattice

@[expose] public section

namespace valuation_height_bounds_4

open NumberField Module IsDedekindDomain

def lattice_inclusion_under_embedding {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ) : Prop :=
  ∃ L₁ L₂ : PeriodPair, period_pair_matches_invariants (W₁.map σ) L₁ ∧ period_pair_matches_invariants (W₂.map σ) L₂ ∧
    ∀ ω ∈ L₁.lattice, α * ω ∈ L₂.lattice

def schanuel_conjecture_lattice_algebraicity_valuation_height_bounds_5_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ),
    W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → lattice_inclusion_under_embedding W₁ W₂ σ α → IsAlgebraic ℚ α

def lattice_inclusion_automorphism_invariance : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ)
    (τ : ℂ ≃+* ℂ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → lattice_inclusion_under_embedding W₁ W₂ σ α →
      lattice_inclusion_under_embedding W₁ W₂ ((τ : ℂ →+* ℂ).comp σ) (τ α)

def galois_scalar_action_on_weil_pairing {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, full_p_torsion_embedding W p e ∧ ∀ σ, ∃ c : ZMod p, ∀ v, galois_action_on_weierstrass_points W σ (e v) = e (c • v)

def prime_bound_from_scalar_weil_pairing : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → (p : 𝓞 F) ∈ v.asIdeal →
      v.valuation F (j_invariant_variant W) ≤ 1 → galois_scalar_action_on_weil_pairing W p →
      p ≤ 144 * finrank ℚ F + 1

def isogeny_from_large_prime_and_conditions : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    p.Prime → 144 * 480 * finrank ℚ F + 1 < p → weierstrass_curves_isogenous_at_prime W₁ W₂ p → ¬ no_nontrivial_lattice_scaling W₁ W₂ →
      (cm_by_integer_multiplication W₁ → galois_equivariant_torsion_embedding W₁ p) → weierstrass_curves_analytically_isogenous W₁ W₂

def conjecture_chain : Prop :=
  existence_of_period_pair_valuation_height_bounds_5_2 → weierstrass_p_surjectivity_and_fiber_structure → prime_bound_from_scalar_weil_pairing → isogeny_from_large_prime_and_conditions

end valuation_height_bounds_4
