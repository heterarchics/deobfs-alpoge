module
public import Proofs.integral_kahler_differentials

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Module

def valuation_bound_transcendental_valuation_transcendence_main : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], intermediate_field_condition F K →
  ∀ t : K, Transcendental F t → ∀ a : F,
    {O ∈ approximation_valuation_subrings_valuation_transcendence_main F K | t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤
      finrank (IntermediateField.adjoin F {t}) K

def incomparable_valuations : Prop := ∀ (K : Type) [Field K] (r : ℕ) (O : Fin r → ValuationSubring K),
  (∀ i j, i ≠ j → ¬ O i ≤ O j) → ∀ i, ∃ x : K, (O i).valuation (x - 1) < 1 ∧ ∀ j, j ≠ i → (O j).valuation x < 1

def incomparability_of_valuation_rings : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], intermediate_field_condition F K →
  ∀ O O' : ValuationSubring K, O ∈ approximation_valuation_subrings_valuation_transcendence_main F K → O' ∈ approximation_valuation_subrings_valuation_transcendence_main F K → O ≤ O' → O = O'

def valuation_linear_independence_2 : Prop := incomparable_valuations → incomparability_of_valuation_rings → valuation_bound_transcendental_valuation_transcendence_main

end bounded_height_framework.valuation_transcendence_main
