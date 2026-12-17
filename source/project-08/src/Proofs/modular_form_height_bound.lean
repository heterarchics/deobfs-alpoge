module
public import Proofs.modular_form_existence

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open diophantine_approximation_height_bounds valuation_height_bounds_4 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def modular_form_congruence_condition {F : Type} [Field F] (W : WeierstrassCurve F) (p s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    {L : Type} [Field L] [Algebra F L] (z : (Fin 3 → ZMod p) → L) : Prop :=
  ∃ (ι : L →+* ℂ) (τ : ℍ) (μ : ℂ), is_scaled_eisenstein_pair (ι (algebraMap F L W.c₄)) (ι (algebraMap F L W.c₆)) τ μ ∧
    ∀ x, ι (z x) = μ ^ k * orbit_sum_weil_action ρ J (eta_power_theta_series κ s τ) x

def j_invariant_height_bound : Prop :=
  valuation_nonvanishing_modular → height_inequality_weierstrass → nonvanishing_of_eisenstein_series → elliptic_curve_height_bound_valuation_height_bounds_5_4 → theta_series_modular_transformation_valuation_height_bounds_5 →
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), W.Δ ≠ 0 → security_parameter_bound ≤ p →
    2 * finrank ℚ F + 1 < p → supersingular_reduction_condition W p → is_admissible_triple_valuation_height_bounds_5 p n s k → is_valid_theta_kernel n κ → is_valid_weil_representation ρ →
      ht (j_invariant_variant W) ≤ log p ^ 21 ∨ ∃ (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), τ ∈ ModularGroup.fd ∧
        is_scaled_eisenstein_pair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ ∧
        ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), trace_zero_nonsingular_det J → orbit_sum_weil_action ρ J (theta_series_mod_p κ τ) ≠ 0

def sl2_stabilizer_weil : Prop :=
  weierstrass_points_galois_action → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k → is_valid_theta_kernel n κ → is_valid_weil_representation ρ →
    is_scaled_eisenstein_pair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → supersingular_reduction_condition W p →
      ∃ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
        (alg_map_to_complex : L →+* ℂ) (z : (Fin 3 → ZMod p) → L), IsCyclotomicExtension {p} F L ∧ trace_zero_nonsingular_det J ∧
        (∀ a : F, alg_map_to_complex (algebraMap F L a) = ι (algebraMap F _ a)) ∧
        ∀ x, alg_map_to_complex (z x) = μ ^ k * orbit_sum_weil_action ρ J (eta_power_theta_series κ s τ) x

def modular_form_existence_with_integrality : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (x : Fin 3 → ZMod p), 20 ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k →
    is_valid_theta_kernel n κ → is_valid_weil_representation ρ → ∃ g : ModularForm (Gamma p) ((12 * 3 : ℕ) : ℤ),
      (∀ τ, g τ = (p : ℂ) ^ 144 * orbit_sum_weil_action ρ J (theta_series_mod_p κ τ) x ^ 24) ∧
      ∀ (γ : SL(2, ℤ)) (i : ℕ), (qExpansion p ((g : ℍ → ℂ) ∣[((12 * 3 : ℕ) : ℤ)] γ)).coeff i ∈ cyclotomic_subring p

def group_action_and_integral_q_expansion : Prop := theta_series_modular_transformation_valuation_height_bounds_5 → qparam_series_cusp_behavior → modular_form_existence_with_integrality

def height_lower_bound_for_z24_over_delta : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 → 20 ≤ p →
    is_admissible_triple_valuation_height_bounds_5 p n s k → is_valid_theta_kernel n κ → is_valid_weil_representation ρ → IsCyclotomicExtension {p} F L →
    modular_form_congruence_condition W p s k κ ρ J z → ∀ (w : HeightOneSpectrum (𝓞 L)) (x : Fin 3 → ZMod p),
      3 * min 0 (local_deficiency w (algebraMap F L (j_invariant_variant W))) - 144 * local_deficiency w (p : L) ≤
        local_deficiency w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))

def main_height_bound_implication_modular_forms_eisenstein_galois_3 : Prop := nonarchimedean_valuation_bound_valuation_height_bounds_5_3 → modular_form_existence_with_integrality → height_lower_bound_for_z24_over_delta

def root_of_unity_conjugation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), is_valid_weil_representation ρ →
    ∀ (σ : ℂ ≃+* ℂ) (g : SL(2, ZMod p)) (x y : ZMod p), ‖σ (ρ g x y)‖ ≤ 1

def eta_and_kappa_norm_bounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ), (∀ v, κ v ^ 2 ≤ 1) → τ ∈ ModularGroup.fd →
    ‖ModularForm.eta τ‖ ≤ 2 ∧ ∀ x : Fin 3 → ZMod p, ‖theta_series_mod_p κ τ x‖ ≤ 1000 * (p : ℝ) ^ 2

def discriminant_or_e4_lower_bound : Prop :=
  ∀ τ : ℍ, τ ∈ ModularGroup.fd → 1 / 1000 ≤ max ‖ModularForm.discriminant τ‖ (‖ModularForm.E₄ τ‖ ^ 3)

def z24_over_delta_upper_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 →
    security_parameter_bound ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k → is_valid_theta_kernel n κ → is_valid_weil_representation ρ → modular_form_congruence_condition W p s k κ ρ J z →
      ∀ (σ : L →+* ℂ) (x : Fin 3 → ZMod p), ‖σ (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
        (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (j_invariant_variant W))‖ ^ 3

def modular_form_norm_bounds : Prop :=
  theta_series_modular_transformation_valuation_height_bounds_5 → galois_equiv_modular_forms → elliptic_curve_height_bound_valuation_height_bounds_5_4 → qparam_series_cusp_behavior → algebraic_closure_embedding_property → root_of_unity_conjugation →
    eta_and_kappa_norm_bounds → discriminant_or_e4_lower_bound → z24_over_delta_upper_bound

def security_parameter_bounds : Prop :=
  j_invariant_height_bound → sl2_stabilizer_weil → main_height_bound_implication_modular_forms_eisenstein_galois_3 → modular_form_norm_bounds → group_action_and_integral_q_expansion →
    hypothesis_chain_for_integer_modular_forms → algebraic_closure_embedding_property → root_of_unity_conjugation → eta_and_kappa_norm_bounds → discriminant_or_e4_lower_bound →
      main_theorem_hypotheses_eleven

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
