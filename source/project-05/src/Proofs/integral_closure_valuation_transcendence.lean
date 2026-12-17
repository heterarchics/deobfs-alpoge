module
public import Proofs.good_basis_valuation_transcendence
public import Proofs.hankel_determinant_filtration

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial IntermediateField

def integral_via_valuation_subrings : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K], intermediate_field_condition k K →
  ∀ x : K, (∀ O : ValuationSubring K, valuation_subring_contains_base k K O → x ∈ O) → x ∈ Set.range (algebraMap k K)

def integral_closure_iff_adjoin : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (t x : K),
  x ∈ elements_in_all_valuation_rings_containing_t k K t ↔ IsIntegral (Algebra.adjoin k ({t} : Set K)) x

def kaehler_differential_basis : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], intermediate_field_condition k K →
  ∀ t : K, Transcendental k t → KaehlerDifferential.D k K t ≠ 0 ∧
    ∀ w : Ω[K⁄k], ∃ s : K, w = s • KaehlerDifferential.D k K t

def kaehler_rank_bound : Prop := kaehler_differential_basis → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  intermediate_field_condition k K → 2 ≤ kaehler_differential_rank k K → ∃ (s₁ s₂ : Ω[K⁄k]) (t : K), kaehler_differential_integral_everywhere k K s₁ ∧ kaehler_differential_integral_everywhere k K s₂ ∧
    s₂ ≠ 0 ∧ s₁ = t • s₂ ∧ Transcendental k t

def integral_closure_module_basis : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], intermediate_field_condition k K →
  ∀ t : K, Transcendental k t → ∃ (m : ℕ) (e : Fin m → K), LinearIndependent k⟮t⟯ e ∧
    Submodule.span k⟮t⟯ (Set.range e) = ⊤ ∧ ∀ x : K, x ∈ elements_in_all_valuation_rings_containing_t k K t ↔ ∃ p : Fin m → k[X], x = ∑ l, aeval t (p l) * e l

def localization_adjoin_transcendental : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], intermediate_field_condition k K →
  ∀ t : K, Transcendental k t → ∃ (m : ℕ) (f : Fin m → K), LinearIndependent k⟮t⟯ f ∧
    Submodule.span k⟮t⟯ (Set.range f) = ⊤ ∧ ∀ x : K, x ∈ elements_in_all_valuation_rings_not_containing_t k K t ↔ ∃ a b : Fin m → k[X],
      (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * f l

def basis_comparison_property : Prop := smith_normal_form_ratfunc → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  intermediate_field_condition k K → ∀ t : K, Transcendental k t → ∀ (m : ℕ) (e f : Fin m → K),
    LinearIndependent k⟮t⟯ e → Submodule.span k⟮t⟯ (Set.range e) = ⊤ →
    (∀ x : K, x ∈ elements_in_all_valuation_rings_containing_t k K t ↔ ∃ p : Fin m → k[X], x = ∑ l, aeval t (p l) * e l) →
    LinearIndependent k⟮t⟯ f → Submodule.span k⟮t⟯ (Set.range f) = ⊤ →
    (∀ x : K, x ∈ elements_in_all_valuation_rings_not_containing_t k K t ↔ ∃ a b : Fin m → k[X], (∀ l, b l ≠ 0) ∧
      (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * f l) →
    ∃ (ω : Fin m → K) (d : Fin m → ℤ), good_basis_structure_valuation_transcendence_main k K t ω d

def integral_algebraic_elements_and_weighted_basis : Prop := integral_via_valuation_subrings → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  intermediate_field_condition k K → ∀ t : K, Transcendental k t → ∀ (m : ℕ) (ω : Fin m → K) (d : Fin m → ℤ),
    good_basis_structure_valuation_transcendence_main k K t ω d → ∃ (ω' : Fin m → K) (d' : Fin m → ℤ) (l₀ : Fin m), good_basis_with_unit_structure k K t ω' d' l₀

end bounded_height_framework.valuation_transcendence_main
