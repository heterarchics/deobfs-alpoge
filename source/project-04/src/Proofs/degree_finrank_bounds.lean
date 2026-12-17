import Proofs.valuation_transcendence_2
import Proofs.valuation_divisibility_scheme
import Proofs.bounded_field_extensions
import Proofs.valuation_intermediate_field

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.S
open MvPolynomial IntermediateField Set GT Module
open derivation_approximation_framework (for_alg_closed_char_zero uniform_bound_alg_closed for_all_field_extensions field_extension_finitely_generated independent_pair_structure)
open derivation_approximation_framework.span_relation_weighted_sum_generators (main_sieve_estimate)
open reduction_valuation_roth (witt_ideal)
open Fintype (card)
def adjoin_degree_finrank_bound : Prop := uniform_bound_alg_closed fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (x : ι → K) (g : ι → MvPolynomial ι k) δ, adjoin k (range x) = ⊤ → (∀ i, (g i).totalDegree ≤ δ) →
  (AlgebraicIndependent k fun i => aeval x (g i)) → finrank (adjoin k (range fun i => aeval x (g i))) K ≤ (δ + 1) ^ card ι
def isolated_zero_encard_bound : Prop := for_alg_closed_char_zero fun k _ => ∀ (ι : Type) [Fintype ι] δ (T : Set (MvPolynomial ι k)), (∀ A ∈ T, A.totalDegree ≤ δ) → let X := {x : ι → k | ∀ A ∈ T, eval x A = 0}
  {x ∈ X | ∃ q, eval x q ≠ 0 ∧ ∀ x' ∈ X, eval x' q ≠ 0 → x' = x}.encard ≤ ((δ + 1) ^ card ι : ℕ)
def variety_cover_bound : Prop := for_alg_closed_char_zero fun k _ => ∀ (ι : Type) [Fintype ι] δ (T : Set (MvPolynomial ι k)), (∀ A ∈ T, A.totalDegree ≤ δ) → ∃ 𝒵 : Set (Set (ι → k)), 𝒵.encard ≤ ((2 * δ + 4) ^ card ι : ℕ) ∧
  ⋃₀ 𝒵 = {x | ∀ A ∈ T, eval x A = 0} ∧ ∀ Z ∈ 𝒵, special_subvariety_dynamical_conjectures.is_prime_variety univ Z
def inductive_property_scheme_degree_finrank_bounds (p : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (N : ℕ), ℕ → (Fin N → L) → Prop) : Prop := for_alg_closed_char_zero fun k _ => ∀ (L : Type) [Field L] [Algebra k L] N δ (X : Set (Fin N → k)) (ξ : Fin N → L),
  main_sieve_estimate δ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (range ξ) = ⊤ → p k L N δ ξ
def minpoly_nat_degree_degree_finrank_bounds (k : Type) {L σ : Type} [Field k] [Field L] [Algebra k L] (w : Option σ → L) : ℕ := (minpoly (adjoin k (range (w ∘ some))) (w none)).natDegree
def principal_ideal_degree_bound : Prop := inductive_property_scheme_degree_finrank_bounds fun k _ _ _ _ N δ ξ => ∀ c ≥ δ, ∀ (σ : Type) [Fintype σ] (a : Option σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k), let w := fun o => aeval ξ (a o) / aeval ξ b
  (∀ o, (a o).totalDegree ≤ c) → b.totalDegree ≤ c → AlgebraicIndependent k (w ∘ some) → ¬ AlgebraicIndependent k w →
    ∃ R, witt_ideal k w = Ideal.span {R} ∧ R.degreeOf none = minpoly_nat_degree_degree_finrank_bounds k w ∧ R.totalDegree ≤ (N + 1) * (c + 2) ^ N
def transcendence_basis_embedding_bound : Prop := valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme → inductive_property_scheme_degree_finrank_bounds fun k L _ _ _ N δ ξ => ∀ (W : Type) [Field W] [Algebra k W], transcendence_basis_derivation_property k W → Nonempty (W →ₐ[k] L) → ∃ d ≤ N, ∃ w : Option (Fin d) → W,
  IsTranscendenceBasis k (w ∘ some) ∧ adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Option (Fin d) → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
    (∀ o, (a o).totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16)) ∧ b.totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16) ∧ aeval ξ b ≠ 0 ∧ ∀ o, j (w o) = aeval ξ (a o) / aeval ξ b
def relative_trdeg_of_embeddings {k L ρ σ : Type} [Field k] [Field L] [Algebra k L] [Fintype ρ] (β : ρ → L) (c : Option σ → ρ → k) (o : σ) : L := (∑ l, c (some o) l • β l) / ∑ l, c none l • β l
def algebraic_closing_transfer : Prop := for_all_field_extensions fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → field_extension_finitely_generated k K → independent_pair_structure F j → ∀ (π ρ σ : Type) [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → K) (i : Option (Option σ) → ρ → π) (p : π → k) (η : π → F),
  let w := relative_trdeg_of_embeddings β fun o l => p (i o l); let w' : Option σ → L := relative_trdeg_of_embeddings (j ∘ β) fun o l => η (i o l); adjoin k (range η) = ⊤ → witt_ideal k η ≤ witt_ideal k p → ∑ l, p (i none l) • β l ≠ 0 → AlgebraicIndependent k (w ∘ some) → ¬ AlgebraicIndependent F w' → minpoly_nat_degree_degree_finrank_bounds F w' ≤ minpoly_nat_degree_degree_finrank_bounds k w →
    transcendence_basis_derivation_property k (adjoin k (range w)) → transcendence_basis_derivation_property F (adjoin F (range w'))
def subsingleton_adjoin_image : Prop := for_alg_closed_char_zero fun k _ => ∀ (L π ρ σ : Type) [Field L] [Algebra k L] [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → L) (i : Option (Option σ) → ρ → π) (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (Z : Set (π → k)), let w := fun p : π → k => relative_trdeg_of_embeddings β fun o l => p (i o l); field_extension_finitely_generated k L → special_subvariety_dynamical_conjectures.is_prime_variety univ Z → (∀ p ∈ Z, ∑ l, p (i none l) • β l ≠ 0 → aeval (w p) (map (eval p) R) = 0) →
    ((fun p => adjoin k (range (w p))) '' {p ∈ Z | ∑ l, p (i none l) • β l ≠ 0 ∧ map (eval p) R ≠ 0 ∧ AlgebraicIndependent k (w p ∘ some) ∧ R.degreeOf none ≤ minpoly_nat_degree_degree_finrank_bounds k (w p) ∧
      transcendence_basis_derivation_property k (adjoin k (range (w p)))}).Subsingleton
def index_finset_sigma : Prop := valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme → inductive_property_scheme_degree_finrank_bounds fun k L _ _ _ N δ _ => {W : IntermediateField k L | transcendence_basis_derivation_property k W}.encard ≤ (2 ^ (δ + 2) ^ 2 ^ (2 * N + 24) : ℕ)
def TM : Prop := valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme → derivation_approximation_framework.adjugate_height_bound → index_finset_sigma → valuation_axioms_and_properties.number_field_counting_bounds
def main_implication_from_degree : Prop := valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme → valuation_axioms_and_properties.number_field_counting_bounds → valuation_axioms_and_properties.derivation_growth_bounded_extension
end transcendence_main_conjectures.S
