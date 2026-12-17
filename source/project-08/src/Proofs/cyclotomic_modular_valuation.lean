module
public import Proofs.modular_form_height_bound

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open diophantine_approximation_height_bounds valuation_height_bounds_4 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def sum_over_group_elements {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ S, weil_tensor_action ρ g φ

def is_cyclotomic_modular_condition {F : Type} [Field F] (W : WeierstrassCurve F) (p s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    {L : Type} [Field L] [Algebra F L] (z : (Fin 3 → ZMod p) → L) : Prop :=
  ∃ (ι : L →+* ℂ) (τ : ℍ) (μ : ℂ), is_scaled_eisenstein_pair (ι (algebraMap F L W.c₄)) (ι (algebraMap F L W.c₆)) τ μ ∧
    ∀ x, ι (z x) = μ ^ k * sum_over_group_elements ρ S (eta_power_theta_series κ s τ) x

def cyclotomic_galois_realization : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (ι : AlgebraicClosure F →+* ℂ) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
    (ζ : AlgebraicClosure F), is_valid_weil_representation ρ → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ζ → ∃ g ∈ H, ∀ x,
      ι (σ (f x)) = weil_tensor_action ρ g (fun y => ι (f y)) x) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (alg_map_to_complex : L →+* ℂ)
        (z : (Fin 3 → ZMod p) → L), IsCyclotomicExtension {p} F L ∧
        (∀ a : F, alg_map_to_complex (algebraMap F L a) = ι (algebraMap F _ a)) ∧
        ∀ x, alg_map_to_complex (z x) = sum_over_group_elements ρ (Finset.univ.filter (· ∈ H)) (fun y => ι (f y)) x

def modular_form_existence_modular_forms_eisenstein_galois : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (x : Fin 3 → ZMod p), 20 ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k → is_valid_theta_kernel n κ →
    is_valid_weil_representation ρ → ∃ g : ModularForm (Gamma p) ((12 * 3 : ℕ) : ℤ),
      (∀ τ, g τ = (p : ℂ) ^ 144 * sum_over_group_elements ρ S (theta_series_mod_p κ τ) x ^ 24) ∧
      ∀ (γ : SL(2, ℤ)) (i : ℕ), (qExpansion p ((g : ℍ → ℂ) ∣[((12 * 3 : ℕ) : ℤ)] γ)).coeff i ∈ cyclotomic_subring p

def modular_form_implication_chain : Prop := theta_series_modular_transformation_valuation_height_bounds_5 → qparam_series_cusp_behavior → modular_form_existence_modular_forms_eisenstein_galois

def valuation_bound_from_modular_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 → 20 ≤ p →
    is_admissible_triple_valuation_height_bounds_5 p n s k → is_valid_theta_kernel n κ → is_valid_weil_representation ρ → IsCyclotomicExtension {p} F L →
    is_cyclotomic_modular_condition W p s k κ ρ S z → ∀ (w : HeightOneSpectrum (𝓞 L)) (x : Fin 3 → ZMod p),
      3 * min 0 (local_deficiency w (algebraMap F L (j_invariant_variant W))) - 144 * local_deficiency w (p : L) ≤
        local_deficiency w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))

def valuation_to_archimedean_implication : Prop := nonarchimedean_valuation_bound_valuation_height_bounds_5_3 → modular_form_existence_modular_forms_eisenstein_galois → valuation_bound_from_modular_condition

def archimedean_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 →
    security_parameter_bound ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k → is_valid_theta_kernel n κ → is_valid_weil_representation ρ → is_cyclotomic_modular_condition W p s k κ ρ S z →
      ∀ (σ : L →+* ℂ) (x : Fin 3 → ZMod p), ‖σ (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
        (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (j_invariant_variant W))‖ ^ 3

def sl2_finite_set_bounds : Prop :=
  theta_series_modular_transformation_valuation_height_bounds_5 → galois_equiv_modular_forms → elliptic_curve_height_bound_valuation_height_bounds_5_4 → qparam_series_cusp_behavior → algebraic_closure_embedding_property → root_of_unity_conjugation →
    eta_and_kappa_norm_bounds → discriminant_or_e4_lower_bound → archimedean_bound

def nonvanishing_implies_target : Prop :=
  theta_series_modular_transformation_valuation_height_bounds_5 → nonarchimedean_valuation_bound_valuation_height_bounds_5_3 → galois_equiv_modular_forms → elliptic_curve_height_bound_valuation_height_bounds_5_4 →
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (H : Subgroup SL(2, ZMod p))
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
    (ζ : AlgebraicClosure F), W.Δ ≠ 0 → security_parameter_bound ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k → is_valid_theta_kernel n κ → is_valid_weil_representation ρ →
    is_scaled_eisenstein_pair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
    (∀ x, ι (f x) = μ ^ k * eta_power_theta_series κ s τ x) → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ζ → ∃ g ∈ H, ∀ x,
      ι (σ (f x)) = weil_tensor_action ρ g (fun y => ι (f y)) x) →
    sum_over_group_elements ρ (Finset.univ.filter (· ∈ H)) (theta_series_mod_p κ τ) ≠ 0 → cyclotomic_height_condition W p k

def modular_form_cusp_condition : Prop :=
  cyclotomic_galois_realization → modular_form_implication_chain → valuation_to_archimedean_implication → sl2_finite_set_bounds → hypothesis_chain_for_integer_modular_forms →
    algebraic_closure_embedding_property → root_of_unity_conjugation → eta_and_kappa_norm_bounds → discriminant_or_e4_lower_bound → nonvanishing_implies_target

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
