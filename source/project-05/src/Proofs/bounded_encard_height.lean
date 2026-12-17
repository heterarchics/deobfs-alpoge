module
public import Proofs.integral_kahler_differentials
public import Proofs.transcendence_wronskian_heights

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open NumberField Height Module

def entropy_axioms_full (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ) (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F) :
    Prop :=
  Transcendental F t ∧ IntermediateField.adjoin F {t, y} = ⊤ ∧ c ≠ 0 ∧
    ∑ p, algebraMap F K (c p) * t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) = 0

def exists_transcendental_pair_bounded_height (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (n : ℕ) (h : ℝ) : Prop :=
  ∃ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), entropy_axioms_full F K n t y c ∧ logHeight c ≤ h

def uniform_bounded_torsion_bound : Prop := ∀ g : ℕ, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], intermediate_field_condition F K → kaehler_differential_rank F K = g → (approximation_valuation_subrings_valuation_transcendence_main F K).encard ≤ B

def bounded_below_encard_implies_approximation : Prop := ∀ g : ℕ, 2 ≤ g → ∃ N n : ℕ, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K], intermediate_field_condition F K → kaehler_differential_rank F K = g →
    (N : ℕ∞) < (approximation_valuation_subrings_valuation_transcendence_main F K).encard → exists_transcendental_pair_bounded_height F K n (C * (1 + Real.log |(discr F : ℝ)|))

def height_conjectures_and_cross_ratio : Prop := ∀ g : ℕ, 2 ≤ g → ∀ d : ℕ, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K], intermediate_field_condition F K → kaehler_differential_rank F K = g →
    (approximation_valuation_subrings_valuation_transcendence_main F K).encard ≤ B

def height_upper_bound_property_with_derivation_valuation (𝒟 : Set ℕ) : Prop := bounded_height_framework.V.height_upper_bound_property_diophantine_approximation_framework_2 𝒟 fun C L => C * (1 + L)

def adelic_transcendence_setup : Prop := ∀ d : ℕ, bounded_height_framework.V.height_upper_bound_property_diophantine_approximation_framework_2 {d} fun C L => L + C

end bounded_height_framework.valuation_transcendence_main
