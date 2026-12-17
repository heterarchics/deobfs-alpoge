module
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Module

section heights_valuations_kahler
variable (F K : Type) [Field F] [Field K] [Algebra F K]

structure intermediate_field_condition : Prop where
  fg : (⊤ : IntermediateField F K).FG
  trdeg : Algebra.trdeg F K = 1
  closed : ∀ x : K, IsAlgebraic F x → x ∈ Set.range (algebraMap F K)

def valuation_subring_contains_base (O : ValuationSubring K) : Prop := ∀ c : F, algebraMap F K c ∈ O

def algebraic_dependence_pair (O : ValuationSubring K) (s : Ω[K⁄F]) : Prop :=
  ∃ (n : ℕ) (a u : Fin n → K), (∀ i, a i ∈ O) ∧ (∀ i, u i ∈ O) ∧ s = ∑ i, a i • KaehlerDifferential.D F K (u i)

def kaehler_differential_integral_everywhere (s : Ω[K⁄F]) : Prop := ∀ O : ValuationSubring K, valuation_subring_contains_base F K O → algebraic_dependence_pair F K O s

def kaehler_differential_rank : ℕ := finrank F (Submodule.span F {s : Ω[K⁄F] | kaehler_differential_integral_everywhere F K s})

def approximation_valuation_subrings_valuation_transcendence_main : Set (ValuationSubring K) :=
  {O | valuation_subring_contains_base F K O ∧ ∀ x ∈ O, ∃ c : F, O.valuation (x - algebraMap F K c) < 1}

end heights_valuations_kahler

end bounded_height_framework.valuation_transcendence_main
