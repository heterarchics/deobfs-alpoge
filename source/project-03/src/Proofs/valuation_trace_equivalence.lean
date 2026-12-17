module
public import Proofs.valuation_transcendence
public import Mathlib.RingTheory.DedekindDomain.Different

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial IntermediateField

def uniformizer_existence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ O : ValuationSubring K, valuation_subring_contains_base k K O →
    (∃ x : K, x ∉ O) → ∃ π : K, is_uniformizer_valuation_transcendence_main K O π

def uniformizer_divisibility_closure : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ (O : ValuationSubring K) (π : K), valuation_subring_contains_base k K O →
    is_uniformizer_valuation_transcendence_main K O π → ∀ u ∈ O, kaehler_differential_ratio_valuation_transcendence_main k K π u ∈ O

def transcendental_degree_one_fundamentals : Prop := uniformizer_divisibility_closure → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ (O : ValuationSubring K) (π : K), valuation_subring_contains_base k K O →
    is_uniformizer_valuation_transcendence_main K O π → ∀ s : K,
      mem_kahler_span_of_valuation_subring k K O (s • KaehlerDifferential.D k K t) ↔ s / kaehler_differential_ratio_valuation_transcendence_main k K t π ∈ O

def irreducible_polynomial_valuation_ratio : Prop := uniformizer_divisibility_closure → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (t : K) (P : k[X]) (O : ValuationSubring K) (π : K), Transcendental k t → FiniteDimensional k⟮t⟯ K →
    Irreducible P → type_extension_compatible k K t P O → is_uniformizer_valuation_transcendence_main K O π →
      kaehler_differential_ratio_valuation_transcendence_main k K t π * aeval t P / π ∈ O ∧ π / (kaehler_differential_ratio_valuation_transcendence_main k K t π * aeval t P) ∈ O

def ramification_not_divide_discriminant : Prop := ∀ (A B : Type) [CommRing A] [IsDomain A] [IsDedekindDomain A] [CommRing B] [IsDomain B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] [Algebra ℚ A] (p : Ideal A)
  [p.IsMaximal] (P : Ideal B) [P.IsPrime] (e : ℕ), p ≠ ⊥ → 0 < e → P ^ e ∣ p.map (algebraMap A B) →
    ¬ P ^ (e + 1) ∣ p.map (algebraMap A B) → ¬ P ^ e ∣ differentIdeal A B

def trace_valuation_equivalence : Prop := ramification_not_divide_discriminant → uniformizer_existence → ∀ (k K : Type) [Field k] [CharZero k] [Field K]
  [Algebra k K] (t : K) (P : k[X]), Transcendental k t → FiniteDimensional k⟮t⟯ K → Irreducible P → ∀ s : K,
    (∀ x ∈ integral_closure_set_valuation_transcendence_main k K t P, ∃ a b : k[X], ¬ P ∣ b ∧ (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b) ↔
      ∀ O : ValuationSubring K, type_extension_compatible k K t P O → ∀ π : K, is_uniformizer_valuation_transcendence_main K O π → s * aeval t P / π ∈ O

def kaehler_trace_equivalence_valuation_transcendence_main : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (P : k[X]),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → Irreducible P → ∀ s : K,
    (∀ O : ValuationSubring K, type_extension_compatible k K t P O → mem_kahler_span_of_valuation_subring k K O (s • KaehlerDifferential.D k K t)) ↔
      ∀ x ∈ integral_closure_set_valuation_transcendence_main k K t P, ∃ a b : k[X], ¬ P ∣ b ∧ (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b

def valuation_transcendence_and_wronskian : Prop := uniformizer_existence → uniformizer_divisibility_closure → transcendental_degree_one_fundamentals → irreducible_polynomial_valuation_ratio →
  ramification_not_divide_discriminant → trace_valuation_equivalence → kaehler_trace_equivalence_valuation_transcendence_main

end bounded_height_framework.valuation_transcendence_main
