module
public import Proofs.integral_kahler_differentials
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial IntermediateField

section Reduced
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def elements_in_all_valuation_rings_containing_t (t : K) : Set K := {x | ∀ O : ValuationSubring K, valuation_subring_contains_base k K O → t ∈ O → x ∈ O}

def elements_in_all_valuation_rings_not_containing_t (t : K) : Set K := {x | ∀ O : ValuationSubring K, valuation_subring_contains_base k K O → t ∉ O → x ∈ O}

open Classical in
def iterated_pderiv_list (t u : K) : K :=
  if h : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K t then h.choose else 0

structure good_basis_structure_valuation_transcendence_main {ι : Type} [Fintype ι] (t : K) (ω : ι → K) (d : ι → ℤ) : Prop where
  indep : LinearIndependent k⟮t⟯ ω
  span : Submodule.span k⟮t⟯ (Set.range ω) = ⊤
  fin : ∀ x : K, x ∈ elements_in_all_valuation_rings_containing_t k K t ↔ ∃ p : ι → k[X], x = ∑ l, aeval t (p l) * ω l
  inf : ∀ x : K, x ∈ elements_in_all_valuation_rings_not_containing_t k K t ↔ ∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧
    x = ∑ l, aeval t (a l) / aeval t (b l) * (ω l * t ^ (-d l))

structure good_basis_with_unit_structure {ι : Type} [Fintype ι] (t : K) (ω : ι → K) (d : ι → ℤ) (l₀ : ι) : Prop
    extends good_basis_structure_valuation_transcendence_main k K t ω d where
  one : ω l₀ = 1
  zero : d l₀ = 0
  pos : ∀ l, l ≠ l₀ → 0 < d l
  trace_zero : ∀ l, l ≠ l₀ → Algebra.trace k⟮t⟯ K (ω l) = 0

end Reduced

end bounded_height_framework.valuation_transcendence_main
