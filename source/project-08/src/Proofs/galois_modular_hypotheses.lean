module
public import Proofs.galois_theta_premises
public import Proofs.torsion_modular_construction

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def galois_representation_nonvanishing : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W)
    (f : (Fin 3 → ZMod p) → AlgebraicClosure F) (ζ : AlgebraicClosure F)
    (H : Subgroup SL(2, ZMod p)) (x : Fin 3 → ZMod p),
    W.Δ ≠ 0 → security_parameter_bound ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k → is_valid_theta_kernel n κ → is_valid_weil_representation ρ →
    is_scaled_eisenstein_pair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → full_p_torsion_embedding W p e →
    (∀ x, ι (f x) = μ ^ k * eta_power_theta_series κ s τ x) → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)), σ ζ = ζ ^ t.val ∧
      (∀ a, galois_action_on_weierstrass_points W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
      ∀ x, ι (σ (f x)) = weil_tensor_action ρ g (fun y => ι (f y)) x) →
    (∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p)),
      (∀ a, galois_action_on_weierstrass_points W σ (e a) = e (a ᵥ* g.1)) → g ∈ H) →
    orbit_sum_over_subgroup ρ H (theta_series_mod_p κ τ) x ≠ 0 → cyclotomic_height_condition W p k

def conjunction_galois_modular_hypotheses : Prop :=
  theta_series_modular_transformation_valuation_height_bounds_5 → nonarchimedean_valuation_bound_valuation_height_bounds_5_3 → galois_equiv_modular_forms → elliptic_curve_height_bound_valuation_height_bounds_5_4 → galois_representation_nonvanishing

def implication_chain_to_conclusion : Prop := main_modular_construction → galois_representation_nonvanishing → torsion_eigenvalue_dichotomy

end valuation_height_bounds_4
