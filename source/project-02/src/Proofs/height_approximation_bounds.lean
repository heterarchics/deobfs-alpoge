import Proofs.bounded_approximation_2

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 Module NumberField Polynomial

def Pair.pair_height_property {F : Type} [Field F] [NumberField F] (P : Pair F) (h : ℝ) : Prop :=
  (∀ (E : Type) [Field E] [NumberField E] [Algebra F E] u f (n : ℕ) (α : Fin n → E), P.monic_polynomial_divisibility_characterization u f →
    f.map (algebraMap F E) = ∏ i, (Polynomial.X - Polynomial.C (α i)) →
      pairwise_difference_log_height α ≤ finrank ℚ E * h) ∧
  ∀ j I, 0 < P.C.genus_2 → place_order_condition P.x j → P.ideal_membership_via_integrality j I → exists_height_bound_with_embeddings P.C.genus_2 I (finrank ℚ F * h)

def uniform_constant_existence_field_extension_valuation (g n : ℕ) (Q : ∀ {F : Type} [Field F] [NumberField F], Pair F → ℝ → ℝ → Prop) : Prop :=
  ∀ (Φ : geometric_setup_structure) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ),
    integral_closeness_condition Φ.π Φ.log_of_bounded → 0 < k → good_frame_structure_algebraic_number_theory_minkowski Φ.log_of_bounded s r k → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F]
      (P : Pair F) (w : ℝ), P.C.genus_2 = g → Φ.height_ratio_via_pullback s r k n P w → Q P w c

def additive_error_bound : Prop := ∀ g n, 2 < 2 * g + n → uniform_constant_existence_field_extension_valuation g n fun P w c => ∀ h, P.pair_height_property h → w ≤ h + c

def exact_height_shift_field_extension_valuation_2 : Prop := ∀ g n, 2 < 2 * g + n → uniform_constant_existence_field_extension_valuation g n fun P w c => P.pair_height_property (w + c)

def height_upper_bound_with_growth (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F), finrank ℚ F ≤ s →
  P.C.genus_2 + P.frame_degree ≤ s → P.pair_height_property ((1 + 1 / (s + 1)) * P.arithmetic_invariant + G s)

def height_approximation_with_error (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, uniform_approximation_property_field_extension_valuation γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.genus_2 = γ →
    P.frame_degree = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.arithmetic_invariant + G s + c

end bounded_height_framework.smooth_proper_integral_curve
