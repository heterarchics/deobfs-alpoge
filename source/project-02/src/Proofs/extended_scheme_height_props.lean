import Proofs.curve_height_bound_family
import Proofs.curve_genus_conjecture

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain smooth_proper_integral_curve IsLocalRing
open scoped NNReal

def height_inequality_with_log_term : Prop := holds_for_all_ultraproducts fun {F E} _ _ _ _ _ C C' _ f i => full_reduction_structure_axioms C' f i → ∀ (m n : ℕ)
  (ξ : Fin n → differential_submodule C' f i m) (s : Fin n → C'.field) (t : C'.field) (a : ℝ≥0), 0 < m → base_change_fiber_data C' f i m ξ s t → 0 < a →
    frame_degree C m = arithmetic_log_ratio C' a ξ s t / finrank F E + finrank ℚ F * (n * m / 2 * Real.log a)

def valuation_order_characterization_extended_scheme_height_properties : Prop := ∀ (F : Type) [Field F] (O : ValuationSubring F) [IsDiscreteValuationRing O] (𝒳 : Scheme.{0})
  [IsIntegral 𝒳] (f : 𝒳 ⟶ Spec (.of O)) U θ (y : 𝒳) (m k : ℕ), θ ≠ 0 → derivation_condition_on_open f U θ → y ∈ U →
    prime_power_etale_condition f (maximalIdeal O) y m → (flat_submodular_inequality f U θ y k ↔ k ≤ m)

def integrality_cardinality_equivalence : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (l : HeightOneSpectrum (𝓞 F))
  (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (modular_action_structure l))) (i : C.X ⟶ 𝒳) (ν : ℕ),
    (∃ _ : IsIntegral 𝒳, bounded_formally_smooth_locus C _ ν f i) ↔ full_reduction_structure_axioms C f i ∧ ENat.card (closed_point_data f (maximalIdeal _)) ≤ ν

def height_one_spectrum_properties : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (l : HeightOneSpectrum (𝓞 F)),
  count_in_N C l = scale_selection C l ∧ (2 ≤ C.genus_2 → minimal_height_bound C l = power_ring_hom C l) ∧
    (∀ m, smoothness_condition_at_level_m C (l.valuation F).valuationSubring m ↔ fiber_multiplicity_lower_bound_exists C l m) ∧
    ∀ n, height_one_bound_property C (l.valuation F).valuationSubring n ↔ ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (modular_action_structure l)))
      (i : C.X ⟶ 𝒳), patching_data_valuation_ring_core C f i ∧ n ≤ ∑ᶠ q : closed_point_data f (maximalIdeal _), q.1.2

def height_lower_bound_via_morphism : Prop := holds_for_all_ultraproducts fun {F E} _ _ _ _ _ C C' _ f i => patching_data_valuation_ring_core C' f i →
  ∀ h, height_bound_for_number_field C h → weighted_log_norm_sum_extended_scheme_height_properties f / finrank F E ≤ h

def genus_height_bound_system (g d : ℕ) (ε A : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (Δ : ℝ)
  (N : HeightOneSpectrum (𝓞 F) → ℝ), finrank ℚ F ≤ d → C.genus_2 = g → Δ = Real.log |(discr F : ℝ)| →
  (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) →
    frame_degree C 2 - frame_degree C 1 ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, threshold_power C l * N l + A ∧
    height_bound_for_number_field C ((4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : count_in_N C l ≠ 0), N l) + A) ∧
    frame_degree C 2 - frame_degree C 1 ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : count_in_N C l ≠ 0), (minimal_height_bound C l + ε) * N l + A ∧
    height_bound_for_number_field C ((4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : count_in_N C l ≠ 0), ((2 * g + 1) / (g - 1) * minimal_height_bound C l + ε) * N l + A)

def bound_implies_height_implication : Prop := finiteness_and_characterization_property → ∀ (g d : ℕ) (ε A : ℝ), 2 ≤ g → genus_height_bound_system g d ε A → height_bound_property_extended_scheme_height_properties g d ε A

def main_conjunction_of_properties_extended_scheme_height_properties : Prop := finiteness_and_characterization_property → global_zeta_properties → height_bound_with_error_scheme_height_bounds → parametric_height_bound → conjecture_genus_log_discriminant → existence_of_curves_with_smoothness → counterexample_over_Q →
  weak_weight_structure ∧ bounded_family_of_curves ∧ graded_index_type

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
