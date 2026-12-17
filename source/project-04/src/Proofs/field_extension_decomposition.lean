import Proofs.derivation_determinant_divisibility

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework
open MvPolynomial IntermediateField special_subvariety_dynamical_conjectures GT

def entropy_method_data (p : ∀ (k Ω R : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R], Prop) : Prop :=
  ∀ (k Ω R : Type) [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R], p k Ω R
def algebraic_elements_in_bottom (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] : Prop := ∀ a : R, IsAlgebraic Ω a → a ∈ (⊥ : IntermediateField Ω R)
def derivation_extension_data {Ω R L I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L) : Prop :=
  ⨆ i, (ι i).fieldRange = ⊤ ∧ Algebra.trdeg Ω L = Fintype.card I * Algebra.trdeg Ω R

def intermediate_field_existence_for_large_n_derivation_approximation_framework : Prop := entropy_method_data fun k Ω R _ _ _ _ _ _ => algebraic_elements_in_bottom Ω R → transcendence_basis_derivation_property Ω R →
  ∃ n₀, ∀ n ≥ n₀, ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] (ι : Fin n → R →ₐ[Ω] L), derivation_extension_data ι →
    ∃ W : IntermediateField k L, transcendence_basis_derivation_property k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def transitivity_of_finitely_generated_property : Prop := entropy_method_data fun k Ω R _ _ _ _ _ _ => transcendence_basis_derivation_property k Ω → transcendence_basis_derivation_property Ω R → transcendence_basis_derivation_property k R
def valuation_subring_transfer_property_derivation_approximation_framework : Prop := entropy_method_data fun k Ω R _ _ _ _ _ _ => (⊤ : IntermediateField k R).FG → Algebra.trdeg k Ω = 1 →
  ∀ (O : ValuationSubring R) (S : Type) [Field S] [Algebra k S] (φ : O →+* S), Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k R c, h⟩ = algebraMap k S c) → (∃ t : Ω, algebraMap Ω R t ∉ O) →
    Algebra.trdeg k S = Algebra.trdeg Ω R → transcendence_basis_derivation_property k S → transcendence_basis_derivation_property Ω R

section
variable {N : ℕ}
def main_sieve_estimate (δ : ℕ) (X : Set (Fin N → dual_algebraic_closure_Q)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) dual_algebraic_closure_Q), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}
def valuation_dominance_condition_main_multivariable_approximation (δ : ℕ) (X : Set (Fin N → dual_algebraic_closure_Q)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra dual_algebraic_closure_Q L) (ξ : Fin N → L) (a : Fin δ → MvPolynomial (Fin N) dual_algebraic_closure_Q) (b : MvPolynomial (Fin N) dual_algebraic_closure_Q)
    (W : IntermediateField dual_algebraic_closure_Q L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin dual_algebraic_closure_Q (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ transcendence_basis_derivation_property dual_algebraic_closure_Q W
def morphism_group (K : IntermediateField ℚ dual_algebraic_closure_Q) (X : Set (Fin N → dual_algebraic_closure_Q)) : Set (Fin N → dual_algebraic_closure_Q) := {x ∈ X | ∀ i, x i ∈ K}
end
def uniform_degree_bound_scheme (p : ∀ {N : ℕ}, ℕ → ℕ → IntermediateField ℚ dual_algebraic_closure_Q → Set (Fin N → dual_algebraic_closure_Q) → Prop) : Prop :=
  ∀ N δ d : ℕ, ∃ B, ∀ K : IntermediateField ℚ dual_algebraic_closure_Q, Module.rank ℚ K ≤ d → ∀ X : Set (Fin N → dual_algebraic_closure_Q), main_sieve_estimate δ X → p δ B K X

def separating_polynomial_property_bounded_degree_variety_conjectures : Prop := uniform_degree_bound_scheme fun δ B K X => valuation_dominance_condition_main_multivariable_approximation δ X →
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ morphism_group K X, eval x P = 0
def implicit_function_data_main_multivariable_approximation : Prop := ∀ μ : ℕ → ℕ, uniform_degree_bound_scheme fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ morphism_group K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, is_prime_variety X Z ∧ ∃ e ≤ B, main_sieve_estimate e Z ∧ ¬ valuation_dominance_condition_main_multivariable_approximation (μ e) Z
def noetherian_fiberwise_analysis : Prop := uniform_degree_bound_scheme fun {N} _ B K X => (∀ (L : Type) [Field L] [Algebra dual_algebraic_closure_Q L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → transcendence_basis_derivation_property dual_algebraic_closure_Q (adjoin dual_algebraic_closure_Q (Set.range ξ))) → (morphism_group K X).encard ≤ B
def integral_valuation_height : Prop := ∀ δ d : ℕ, ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (q : Polynomial K), Module.finrank ℚ K ≤ d →
  Squarefree q → q.natDegree ∈ Set.Icc 5 δ → {p : K × K | p.2 ^ 2 = q.eval p.1}.encard ≤ B

def extends_concentration_data : Prop := intermediate_field_existence_for_large_n_derivation_approximation_framework ∧ transitivity_of_finitely_generated_property ∧ valuation_subring_transfer_property_derivation_approximation_framework
def field_galois_approximation : Prop := extends_concentration_data ∧ separating_polynomial_property_bounded_degree_variety_conjectures ∧ implicit_function_data_main_multivariable_approximation ∧ noetherian_fiberwise_analysis ∧ integral_valuation_height

end derivation_approximation_framework
