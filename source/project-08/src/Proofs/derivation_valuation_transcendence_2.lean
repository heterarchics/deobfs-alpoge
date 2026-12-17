module
public import Proofs.witt_kahler_differential
public import Proofs.valuation_trace_equivalence
public import Proofs.valuation_transcendence_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial IntermediateField bounded_height_framework.V
open valuation_height_bounds_4.heights_valuations_kahler (transcendental_extension_with_trivial_residues_heights_valuations_kahler)

def derivation_valuation_existence_valuation_transcendence_main : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K →
  ∀ (D : Derivation k K K) (t : K), D t = 1 → ∀ (A : Type) [Fintype A] (s : A → K), (∀ a, kaehler_differential_condition_heights_valuations_kahler k t (s a)) →
    ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → ∃ u ∈ V, u⁻¹ ∈ V ∧ D u ≠ 0 ∧
      (∀ a, s a / D u ∈ V) ∧ ∀ a b, (s a * D (s b) - s b * D (s a)) / D u ^ 3 ∈ V

def valuation_subring_existence_2 : Prop := ∀ (k K U : Type) [Field k] [Field K] [Algebra k K] (Y : U → Finset K),
  (∀ u, ∀ y ∈ Y u, y ≠ 0) → (∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → ∃ u, ∀ y ∈ Y u, y ∈ V) →
    ∃ Ξ : Finset U, ∀ φ : Ξ → K, (∀ u : Ξ, φ u ∈ Y u.1) →
      ∃ P : MvPolynomial Ξ k, MvPolynomial.constantCoeff P = 0 ∧ MvPolynomial.aeval (fun u : Ξ => (φ u)⁻¹) P = 1

def valuation_ring_homomorphism_properties_2 : Prop := derivation_valuation_existence_valuation_transcendence_main → valuation_subring_existence_2 → auxiliary_decomposition_data_height_bound_specialization

def derivations_and_valuation_subrings : Prop := uniformizer_existence → uniformizer_divisibility_closure → transcendental_degree_one_fundamentals → intermediate_field_finite_generation → derivation_valuation_existence_valuation_transcendence_main

end bounded_height_framework.valuation_transcendence_main
