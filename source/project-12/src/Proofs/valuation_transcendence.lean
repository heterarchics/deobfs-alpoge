module
public import Proofs.good_basis_valuation_transcendence

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial

section Local
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def is_uniformizer_valuation_transcendence_main (O : ValuationSubring K) (π : K) : Prop :=
  π ∈ O ∧ π ≠ 0 ∧ ∀ x ∈ O, O.valuation x < 1 ↔ ∃ y ∈ O, x = π * y

def t_is_integral_with_small_aeval (t : K) (P : k[X]) (O : ValuationSubring K) : Prop :=
  valuation_subring_contains_base k K O ∧ t ∈ O ∧ O.valuation (aeval t P) < 1

def mem_kahler_span_of_valuation_subring (O : ValuationSubring K) (w : Ω[K⁄k]) : Prop :=
  w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}

def integral_closure_set_valuation_transcendence_main (t : K) (P : k[X]) : Set K := {x | ∀ O : ValuationSubring K, t_is_integral_with_small_aeval k K t P O → x ∈ O}

end Local

end bounded_height_framework.valuation_transcendence_main
