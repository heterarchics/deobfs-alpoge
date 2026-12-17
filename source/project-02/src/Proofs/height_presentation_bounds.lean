import Proofs.bounded_approximation_2

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open Module NumberField

structure presentation_data_field_extension_valuation : Type 1 extends geometric_setup_structure where
  ν : ℕ
  ν' : ℕ
  s : Fin ν → X.functionField
  r : Fin ν' → X.functionField
  k : ℕ
  composition_is_well_behaved : integral_closeness_condition π togeometric_setup_structure.log_of_bounded
  pos : 0 < k
  presentation : good_frame_structure_algebraic_number_theory_minkowski togeometric_setup_structure.log_of_bounded s r k

def distance_completeness : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (Φ : Fin N → presentation_data_field_extension_valuation), ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F), P.C.genus_2 = g → P.frame_degree = m → ∃ i w, (Φ i).height_ratio_via_pullback (Φ i).s (Φ i).r (Φ i).k m P w

def bounded_height_by_presentation (γ n : ℕ) (h : pair_height_function) : Prop := ∀ Φ : presentation_data_field_extension_valuation, ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w : ℝ), P.C.genus_2 = γ → Φ.height_ratio_via_pullback Φ.s Φ.r Φ.k (n - 1) P w → |h F P - w| ≤ c

def height_function_uniqueness : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∃ h, bounded_height_by_presentation γ n h ∧ ∀ h', bounded_height_by_presentation γ n h' ↔
  ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.C.genus_2 = γ → P.frame_degree = n - 1 → |h' F P - h F P| ≤ c

def height_asymptotic_bound_field_extension_valuation_3 : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, bounded_height_by_presentation γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus_2 = γ → P.frame_degree = n - 1 →
    h F P ≤ (1 + ε) * P.arithmetic_invariant + C

def height_comparison_between_forms : Prop := ∀ (Φ Φ' : presentation_data_field_extension_valuation) (g m : ℕ), 2 < 2 * g + m → ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w w' : ℝ), P.C.genus_2 = g → Φ.height_ratio_via_pullback Φ.s Φ.r Φ.k m P w →
    Φ'.height_ratio_via_pullback Φ'.s Φ'.r Φ'.k m P w' → w ≤ w' + c

def height_bound_with_error_function_field_extension_valuation (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, bounded_height_by_presentation γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.genus_2 = γ →
    P.frame_degree = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.arithmetic_invariant + G s + c

def height_predicate_implication : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, uniform_approximation_property_field_extension_valuation γ n h → bounded_height_by_presentation γ n h

end bounded_height_framework.smooth_proper_integral_curve
