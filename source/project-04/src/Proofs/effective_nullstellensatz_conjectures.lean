import Proofs.bounded_field_transcendence
import Proofs.effective_nullstellensatz_bound

set_option autoImplicit false
namespace transcendence_main_conjectures.span_relation_weighted_sum_generators
open MvPolynomial IntermediateField special_subvariety_dynamical_conjectures GT E291425 Set NumberField Module Height
open derivation_approximation_framework.span_relation_weighted_sum_generators (main_sieve_estimate morphism_group)
open valuation_height_framework (defect_of_curve)

def main_estimates_and_descent : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ n : ℕ, ∀ m ≥ G n, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  derivation_approximation_framework.algebraic_elements_in_bottom k K → transcendence_basis_derivation_property k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → adjoin k {a | ∃ g g', integrality_condition_valuation_transcendence D m g ∧ integrality_condition_valuation_transcendence D m g' ∧ a = g / g'} = ⊤
def bounded_intermediate_subfields : Prop := uniform_bound_property_transcendence_main_conjectures fun _ B k L _ _ _ => {W : IntermediateField k L | transcendence_basis_derivation_property k W}.encard ≤ B
def adjugate_height_bound : Prop := uniform_bound_property_transcendence_main_conjectures fun _ B k L _ _ _ => ∀ (W : Type) [Field W] [Algebra k W], transcendence_basis_derivation_property k W → ENat.card (W →ₐ[k] L) ≤ B
def separating_polynomial_property_bounded_degree_variety_conjectures : Prop := uniform_degree_bound_scheme fun _ B K X => (∃ e, derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e X) → prime_ideal_approximation B K X
def orbit_height_bound : Prop := uniform_degree_bound_scheme fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ morphism_group K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, is_prime_variety X Z ∧ main_sieve_estimate B Z ∧ ∀ e, ¬ derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e Z
def noetherian_fiberwise_analysis : Prop := uniform_degree_bound_scheme fun {k _ N} _ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → transcendence_basis_derivation_property k (adjoin k (range ξ))) → (morphism_group K X).encard ≤ B
def main_multivariable_approximation : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ) (X : Set (Fin N → k)), N ≤ σ → main_sieve_estimate σ X →
  ∀ (R : Type) [Field R] [Algebra k R] (ξ : Fin N → R), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → transcendence_basis_derivation_property k (adjoin k (range ξ)) →
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ G σ ∧ aeval ξ P ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra k E] [transcendental_extension_class_derivation_conductor_valuation k E] (y : Fin N → E),
      (∀ Q : MvPolynomial (Fin N) k, aeval ξ Q = 0 → aeval y Q = 0) → aeval y P ≠ 0 → ∀ i, max_fiber_cardinality k (y i) ≤ G σ * (defect_of_curve k E - 1)
def exists_nonvanishing_homogeneous (q : ℕ → ∀ (Ω : Type) [Field Ω] {σ N : ℕ}, (Fin σ → MvPolynomial (Fin N) Ω) → MvPolynomial (Fin N) Ω → Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (Ω k R : Type) [Field Ω] [Field k] [IsAlgClosed k] [CharZero k] [Field R] [Algebra Ω k] [Algebra k R] (σ N : ℕ)
    (T : Fin σ → MvPolynomial (Fin N) Ω) (ξ : Fin N → R), N ≤ σ → (∀ i, (T i).totalDegree ≤ σ) →
    (∀ P : MvPolynomial (Fin N) k, aeval ξ P = 0 ↔ ∀ x : Fin N → k, (∀ i, aeval x (T i) = 0) → eval x P = 0) → adjoin k (range ξ) ≠ ⊥ → transcendence_basis_derivation_property k (adjoin k (range ξ)) →
      ∃ P : MvPolynomial (Fin N) Ω, P.totalDegree ≤ G σ ∧ (∃ x : Fin N → k, (∀ i, aeval x (T i) = 0) ∧ aeval x P ≠ 0) ∧ q (G σ) Ω T P
def valuation_bound_instance : Prop := exists_nonvanishing_homogeneous fun B Ω _ _ N T P => ∀ (k E : Type) [Field k] [IsAlgClosed k] [Field E] [Algebra k E] [transcendental_extension_class_derivation_conductor_valuation k E] [Algebra Ω E] (H : ℕ),
  (∀ i α, max_fiber_cardinality k (algebraMap Ω E ((T i).coeff α)) ≤ H) → (∀ α, max_fiber_cardinality k (algebraMap Ω E (P.coeff α)) ≤ B * H) ∧
    ∀ y : Fin N → E, (∀ i, aeval y (T i) = 0) → aeval y P ≠ 0 → ∀ i, max_fiber_cardinality k (y i) ≤ B * (H + defect_of_curve k E)
def parameter_constraints_structure_lattice_approximation_construction : Prop := exists_nonvanishing_homogeneous fun B Ω _ _ N T P => ∀ (F : Type) [Field F] [NumberField F] [Algebra Ω F] (H : ℝ),
  (∀ i α, logHeight₁ (algebraMap Ω F ((T i).coeff α)) ≤ H) → (∀ α, logHeight₁ (algebraMap Ω F (P.coeff α)) ≤ B * (H + finrank ℚ F)) ∧
    ∀ y : Fin N → F, (∀ i, aeval y (T i) = 0) → aeval y P ≠ 0 →
      ∀ i, logHeight₁ (y i) ≤ B * (H + Real.log |(discr F : ℝ)| + finrank ℚ F * (1 + Real.log (finrank ℚ F)) ^ B)
def extends_concentration_data : Prop := main_estimates_and_descent ∧ bounded_intermediate_subfields ∧ adjugate_height_bound
def number_field_height : Prop := separating_polynomial_property_bounded_degree_variety_conjectures ∧ orbit_height_bound ∧ noetherian_fiberwise_analysis
def measure_minkowski_constructions : Prop := main_multivariable_approximation ∧ valuation_bound_instance ∧ parameter_constraints_structure_lattice_approximation_construction
end transcendence_main_conjectures.span_relation_weighted_sum_generators
