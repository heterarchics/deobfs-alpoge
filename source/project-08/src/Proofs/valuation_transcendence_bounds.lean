module
public import Proofs.bounded_encard_height
public import Proofs.valuation_approximation_bounds
public import Proofs.bounded_log_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open NumberField Height Module

def existence_of_special_polynomials : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n : ℕ, ∀ (F : Type) [Field F] [CharZero F] (K : Type) [Field K]
  [Algebra F K], intermediate_field_condition F K → complexity_degree F K = g → ∃ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), entropy_axioms_full F K n t y c

def adjoin_degree_bound_property : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ) (t y : K)
  (c : Fin (n + 1) × Fin (n + 1) → F), entropy_axioms_full F K n t y c → finrank (IntermediateField.adjoin F {t}) K ≤ n

def monotonicity_in_degree : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (n n' : ℕ) (h : ℝ),
  n ≤ n' → exists_transcendental_pair_bounded_height F K n h → exists_transcendental_pair_bounded_height F K n' h

def bounded_exceptional_set_condition (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    intermediate_field_condition F K → complexity_degree F K = g → ∀ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), entropy_axioms_full F K n t y c →
      {O ∈ approximation_valuation_subrings_valuation_transcendence_main F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
        logHeight₁ a ≤ A * (logHeight c + d + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def density_condition_valuation_transcendence_main (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η → ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    intermediate_field_condition F K → complexity_degree F K = g → ∀ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), entropy_axioms_full F K n t y c →
      ∀ J : ℝ, logHeight c ≤ J →
        (N : ℕ∞) < {O ∈ approximation_valuation_subrings_valuation_transcendence_main F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          logHeight₁ a ≤ A * J}.encard →
        exists_transcendental_pair_bounded_height F K n₀ (η * J + C * (1 + Real.log |(discr F : ℝ)|))

def transcendental_exceptional_bound : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], intermediate_field_condition F K →
  ∀ (t : K) (n : ℕ), Transcendental F t → finrank (IntermediateField.adjoin F {t}) K ≤ n → ∀ Z : Set F,
    {O ∈ approximation_valuation_subrings_valuation_transcendence_main F K | ∃ a ∈ Z, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤ n * Z.encard

def encard_union_bound_2 : Prop := valuation_bound_transcendental_valuation_transcendence_main → transcendental_exceptional_bound

def main_combination : Prop := existence_of_special_polynomials → adjoin_degree_bound_property → monotonicity_in_degree → transcendental_exceptional_bound → bounded_height_framework.height_conjectures_and_cross_ratio.bounded_log_height_finite →
  (∀ d : ℕ, bounded_exceptional_set_condition {d}) → (∀ d : ℕ, density_condition_valuation_transcendence_main {d}) → uniform_bounded_torsion_bound

def universal_degree_combination : Prop := existence_of_special_polynomials → monotonicity_in_degree → bounded_exceptional_set_condition Set.univ → density_condition_valuation_transcendence_main Set.univ → bounded_below_encard_implies_approximation

end bounded_height_framework.valuation_transcendence_main
