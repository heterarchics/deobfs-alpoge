module
public import Proofs.torsion_modular_construction

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def sum_of_two_lattice_shifts (L : PeriodPair) (p : ℕ) (a : Fin 2 → ZMod p) : ℂ :=
  (((a 0).val : ℂ) * L.ω₁ + ((a 1).val : ℂ) * L.ω₂) / p

def eisenstein_g2_g3_formula : Prop :=
  ∀ (τ : ℍ) (μ : ℂ) (L : PeriodPair), μ ≠ 0 → L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ →
    L.g₂ = μ ^ 4 * ModularForm.E₄ τ / 12 ∧ L.g₃ = μ ^ 6 * ModularForm.E₆ τ / 216

def product_formula_modular : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ) [Fact p.Prime] (τ : ℍ) (μ : ℂ) (L : PeriodPair)
    (a : Fin 2 → ZMod p) (X : ℕ → ℂ), 3 ≤ p → is_scaled_eisenstein_pair W.c₄ W.c₆ τ μ → L.ω₁ = 2 * π / μ * τ →
    L.ω₂ = 2 * π / μ → a ≠ 0 →
    (∀ k ∈ Finset.Ico 1 p, X k = L.weierstrassP (sum_of_two_lattice_shifts L p (k • a)) - W.b₂ / 12) →
      (∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W (X k)) ^ 2 / W.Δ ^ (p - 1) = discriminant_ratio_valuation_height_bounds_5 τ a

def main_conjunction_prop_valuation_height_bounds_5 : Prop := lattice_index_discriminant_relation → eisenstein_g2_g3_formula → product_formula_modular

def weierstrass_p_point_relation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (L : PeriodPair), W.Δ ≠ 0 → 3 ≤ p →
    is_scaled_eisenstein_pair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → L.ω₁ = 2 * π / μ * τ →
    L.ω₂ = 2 * π / μ → ∃ e, full_p_torsion_embedding W p e ∧ ∀ a, a ≠ 0 →
      ι ((e a).xRep 0) = L.weierstrassP (sum_of_two_lattice_shifts L p a) - ι (algebraMap F _ W.b₂) / 12 ∧
        L.derivWeierstrassP (sum_of_two_lattice_shifts L p a) ≠ 0

def main_implication_chain_1_valuation_height_bounds_5_5 : Prop := p_torsion_product_number_field_valuation_height_bounds_5_3 → weierstrass_parametrization_surjective → eisenstein_g2_g3_formula → weierstrass_p_point_relation

def field_automorphism_lifts_to_complex : Prop :=
  ∀ (K : Type) [Field K] (ι : K →+* ℂ) (σ : K ≃+* K), ∃ σ' : ℂ ≃+* ℂ, ∀ x, σ' (ι x) = ι (σ x)

def algebraically_closed_orbit_finiteness : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι : K →+* ℂ) (w : ℂ) (S : Finset ℂ),
    (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ w ∈ S) → ∃ y, ι y = w

def automorphism_lift_implies_orbit_finiteness : Prop := field_automorphism_lifts_to_complex → algebraically_closed_orbit_finiteness

def qparam_series_cusp_behavior : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ),
    20 ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k → is_valid_theta_kernel n κ → is_valid_weil_representation ρ →
      ∃ g : (Fin 3 → ZMod p) → ModularForm (Gamma p) k, (∀ x τ, g x τ = eta_power_theta_series κ s τ x) ∧
        ∀ x m, ∃ c : ℤ, (qExpansion p (g x)).coeff m = c

def hypothesis_chain_for_integer_modular_forms : Prop := theta_series_modular_transformation_valuation_height_bounds_5 → qparam_series_cusp_behavior

def eisenstein_series_weierstrass_deriv_relation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (μ : ℂ) (L : PeriodPair)
    (g₃ : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3) (upper_bound_2 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5),
    3 ≤ p → μ ≠ 0 → L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ →
    (∀ a τ', (2 * π * Complex.I) ^ 3 * g₃ a τ' = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand 3 v τ' else 0) →
    (∀ a τ', (2 * π * Complex.I) ^ 5 * upper_bound_2 a τ' = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand 5 v τ' else 0) →
      (∀ a (γ : SL(2, ℤ)), (g₃ a : ℍ → ℂ) ∣[(3 : ℤ)] γ =
        g₃ (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      (∀ a (γ : SL(2, ℤ)), (upper_bound_2 a : ℍ → ℂ) ∣[(5 : ℤ)] γ =
        upper_bound_2 (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      ∀ a, a ≠ 0 →
        L.derivWeierstrassP (sum_of_two_lattice_shifts L p a) = 2 * Complex.I * p ^ 3 * μ ^ 3 * g₃ a τ ∧
          L.weierstrassP (sum_of_two_lattice_shifts L p a) * g₃ a τ = -(p ^ 2 * μ ^ 2 * upper_bound_2 a τ)

def torsion_points_and_galois_action : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k →
    is_valid_theta_kernel n κ → is_valid_weil_representation ρ → is_scaled_eisenstein_pair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), full_p_torsion_embedding W p e ∧ (∀ x, ι (f x) = μ ^ k * eta_power_theta_series κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, galois_action_on_weierstrass_points W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = weil_tensor_action ρ g (fun y => ι (f y)) x) ∧
        ∀ L : PeriodPair, L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ → ∀ a, a ≠ 0 →
          ι ((e a).xRep 0) = L.weierstrassP (sum_of_two_lattice_shifts L p a) - ι (algebraMap F _ W.b₂) / 12

def full_implication_chain_valuation_height_bounds_5 : Prop :=
  galois_equiv_modular_forms → eisstein_series_galois_action → theta_series_modular_transformation_valuation_height_bounds_5 → qparam_series_cusp_behavior → weierstrass_p_point_relation →
    field_automorphism_lifts_to_complex → algebraically_closed_orbit_finiteness → eisenstein_series_weierstrass_deriv_relation → torsion_points_and_galois_action

def alternative_implication_chain_valuation_height_bounds_5_3 : Prop :=
  galois_equiv_modular_forms → eisstein_series_galois_action → theta_series_modular_transformation_valuation_height_bounds_5 → weierstrass_parametrization_surjective → p_torsion_product_number_field_valuation_height_bounds_5_3 → torsion_points_and_galois_action

def implication_to_valuation_height_bounds_5_5 : Prop :=
  torsion_points_and_galois_action → product_formula_modular → main_modular_construction

def implication_to_valuation_height_bounds_5_6 : Prop := torsion_points_and_galois_action → weierstrass_points_galois_action

def implication_to_valuation_height_bounds_5_7 : Prop :=
  alternative_implication_chain_valuation_height_bounds_5_3 → main_conjunction_prop_valuation_height_bounds_5 → eisenstein_g2_g3_formula → implication_to_valuation_height_bounds_5_5 →
    main_theorem_implication_a_valuation_height_bounds_5_3

end valuation_height_bounds_4
