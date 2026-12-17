module
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.Lift
open Module Polynomial IntermediateField
open scoped NNReal

def galois_automorphism_order : Prop := dual_universal_property_pair fun E F _ _ _ _ _ _ => ∀ (l : ℕ) (σ : F ≃ₐ[E] F), l.Prime →
  finrank E F = l → σ ≠ 1 → ∃ (ζ : dual_algebraic_closure_Q) (z : F), IsPrimitiveRoot ζ l ∧ z ≠ 0 ∧
    σ z = algebraMap dual_algebraic_closure_Q F ζ * z ∧ z ^ l ∈ Set.range (algebraMap E F) ∧ E⟮z⟯ = ⊤

def dual_lift_main_extension_dual_lift_valuations_3 : Prop := dual_kaehler_jacobian_transcendence → dual_wronskian_transfer_dual_space_heights_3 → dual_valuation_prime_power_structure → valuation_extension_algebraic → dual_differential_bound → residue_field_derivations → pth_power_valuation →
  dual_universal_property_pair fun E F _ _ _ _ _ _ => ∀ (s : ultrametric_data) (g : ℕ) (v : Valuation E ℝ≥0) (T x : Fin g → E) (φ ψ f u : E)
    (σ : F ≃ₐ[E] F) (z : F) (ζ c : dual_algebraic_closure_Q), finrank E F = s.p → dual_structure_full s v T →
    eval_2 dual_algebraic_closure_Q φ x = eval_2 dual_algebraic_closure_Q ψ T → IsPrimitiveRoot ζ s.p → s.v (ζ - 1) < s.v c → s.v c ≤ 1 → v u ≤ 1 →
    (∀ t, 1 ≤ v (u - t ^ s.p)) → v f = 1 → f = 1 + algebraMap dual_algebraic_closure_Q E c ^ s.p * u → z ^ s.p = algebraMap E F f →
    σ z = algebraMap dual_algebraic_closure_Q F ζ * z → ∃ w : Valuation F ℝ≥0,
      dual_form_representable s w (eval_2 dual_algebraic_closure_Q (algebraMap E F φ) (algebraMap E F ∘ x)) (v ψ * (s.v (ζ - 1) / s.v c) ^ (s.p - 1)) ∧
        ∀ y, w (σ y - y) * s.v c ≤ s.v (ζ - 1) * w y

def dual_lift_approximation_step : Prop := dual_kaehler_jacobian_transcendence → dual_valuation_prime_power_structure → dual_approximation → dual_universal_property_single fun E _ _ s v =>
  ∀ (g : ℕ) (T : Fin g → E) (ψ f : E) (c : dual_algebraic_closure_Q) (r : ℝ≥0), dual_structure_full s v T → ψ ≠ 0 → v (f - 1) ≤ r →
    r < 1 → c ≠ 0 → s.v c < 1 → ∃ (v' : Valuation E ℝ≥0) (T' : Fin g → E) (k : dual_algebraic_closure_Q), dual_place_compatibility s v' ∧
      matrix_submodule_retraction v' T' ∧ eval_2 dual_algebraic_closure_Q ψ T = eval_2 dual_algebraic_closure_Q (ψ * algebraMap dual_algebraic_closure_Q E c ^ g) T' ∧ v' ψ = v ψ ∧ k ≠ 0 ∧
        v' (f / algebraMap dual_algebraic_closure_Q E k ^ s.p - 1) ≤ r * s.v c

def valuation_binomial_bounds : Prop := dual_valuation_prime_power_structure → dual_universal_property_pair fun E F _ _ _ _ _ _ => ∀ (s : ultrametric_data)
  (v : Valuation F ℝ≥0) (ζ : dual_algebraic_closure_Q) (z : F) (f : E), finrank E F = s.p →
    (∀ c, v (algebraMap dual_algebraic_closure_Q F c) = s.v c) → IsPrimitiveRoot ζ s.p → E⟮z⟯ = ⊤ → z ^ s.p = algebraMap E F f →
    v (algebraMap E F f - 1) ≤ s.v (ζ - 1) ^ s.p → dual_integral_valuation_separable_condition E v ((z - 1) / algebraMap dual_algebraic_closure_Q F (ζ - 1))

end bounded_height_framework_2.gaussian_theta_transformations.Dual.Lift
