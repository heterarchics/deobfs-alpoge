import Proofs.effective_vanishing_prop
import Proofs.degree_finrank_bounds
import Proofs.bounded_degree_family_2
import Proofs.bounded_degree_property_schema

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.Y
open MvPolynomial IntermediateField Set GT Module NumberField
open derivation_approximation_framework (for_alg_closed_char_zero uniform_bound_alg_closed for_all_field_extensions entropy_method_data field_extension_finitely_generated independent_pair_structure algebraic_elements_in_bottom)
open derivation_approximation_framework.span_relation_weighted_sum_generators (main_sieve_estimate morphism_group)
open transcendence_main_conjectures.W (iterated_ack)
open transcendence_main_conjectures.S (minpoly_nat_degree_degree_finrank_bounds relative_trdeg_of_embeddings)
open effective_complexity_bounds (monomial_product_eval_multilinear_expansion_and_weighted_bounds bounded_degree_ideal_with_card_condition independent_over_k U)
open reduction_valuation_roth (witt_ideal)
open Fintype (card)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q is_prime_variety)
def bounded_growth_witness (k d : ℕ) (p : ℕ → ℕ → Prop) : Prop := ∃ C : ℕ → ℕ, (∀ s, C s ≤ iterated_ack k (100 ^ d) s) ∧ ∀ s, p s (C s)
section
variable {K ι ν : Type} [Field K] [Algebra dual_algebraic_closure_Q K]
def zero_set_of_polynomials (T : Set (MvPolynomial (ι ⊕ ν) dual_algebraic_closure_Q)) (κ : ι → K) : Set (ν → K) := {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0}
def filtration_structure_valuation_submodule_constructions (n : ℕ) (x : ι → K) (a : K) : Prop := ∃ P : MvPolynomial (Option ι) dual_algebraic_closure_Q, monomial_product_eval_multilinear_expansion_and_weighted_bounds n P ∧ aeval (·.elim a x) P = 0 ∧ ∃ a' : K, aeval (·.elim a' x) P ≠ 0
end
def fintype_indexed_property (s : ℕ) (p : ∀ (K ι : Type) [Field K] [Algebra dual_algebraic_closure_Q K] [Fintype ι] (N : ℕ), Set (MvPolynomial (ι ⊕ Fin N) dual_algebraic_closure_Q) → (ι → K) → Prop) : Prop :=
  ∀ (K ι : Type) [Field K] [Algebra dual_algebraic_closure_Q K] [IsAlgClosed K] [Uncountable K] [Fintype ι] N T κ, card ι + N ≤ s → (∀ A ∈ T, monomial_product_eval_multilinear_expansion_and_weighted_bounds s A) → p K ι N T κ
def automorphic_forms : Prop := bounded_growth_witness 19 1 fun g C => ∀ (K : Type) [Field K] [CharZero K], ∀ M ≤ g, ∀ n (x : Fin M → K) (T : Fin n → Fin M), adjoin ℚ (range x) = ⊤ → IsTranscendenceBasis ℚ (x ∘ T) →
  (∀ b, bounded_polynomial_systems.algebraic_independence_bounding.bounded_dependence_with_constant g (x ∘ T) (x b)) → transcendence_basis_derivation_property ℚ K → ∀ (F : Type) [Field F] [NumberField F] (y : Fin M → F), finrank ℚ F ≤ g → (discr F).natAbs ≤ g → witt_ideal ℚ x ≤ witt_ideal ℚ y →
    bounded_polynomial_systems.algebraic_independence_bounding.bounded_algebraic_dependence C (y ∘ T) ∨ ∀ i, Height.logHeight₁ (y i) ≤ C
def filtration_structure_module_map_teichmuller_2 : Prop := bounded_growth_witness 19 2 fun g C => ∀ (K σ : Type) [Field K] [Algebra dual_algebraic_closure_Q K] [Fintype σ] (w : σ → K), bounded_degree_ideal_with_card_condition g w → transcendence_basis_derivation_property dual_algebraic_closure_Q (adjoin dual_algebraic_closure_Q (range w)) → adjoin dual_algebraic_closure_Q (range w) ≠ ⊥ →
  ∃ P ∉ witt_ideal dual_algebraic_closure_Q w, monomial_product_eval_multilinear_expansion_and_weighted_bounds C P ∧ ∀ y : σ → dual_algebraic_closure_Q, (∀ i, y i ∈ bounded_ackermann_dependence_framework.galois_stability_and_eigenvalue_rigidity g) → witt_ideal dual_algebraic_closure_Q w ≤ witt_ideal dual_algebraic_closure_Q y → eval y P = 0
def approximation_by_bounded_points : Prop := ∀ (K ι : Type) [Field K] [Algebra dual_algebraic_closure_Q K] [IsAlgClosed K] [Uncountable K] [Fintype ι] (G : ℕ → ℕ), Monotone G → (∀ n, n ≤ G n) → ∀ t : ι → K,
  ∃ n ≤ (U 30 ∘ G)^[card ι + 1] (card ι), ∃ ξ : ι → K, bounded_degree_ideal_with_card_condition n ξ ∧ independent_over_k (G n) (witt_ideal dual_algebraic_closure_Q ξ) t
def specialization_preservation_bounded_degree_implications : Prop := entropy_method_data fun k F L _ _ _ _ _ _ => ∀ (F' L' π σ : Type) [Field F'] [Field L'] [Algebra k F'] [Algebra F' L'] [Fintype π] [Fintype σ] (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (η : π → F) (p : π → F') (w : Option σ → L) (w' : Option σ → L'), adjoin k (range η) = ⊤ → adjoin k (range p) = ⊤ → witt_ideal k η ≤ witt_ideal k p → adjoin F (range w) = ⊤ → adjoin F' (range w') = ⊤ →
    AlgebraicIndependent F (w ∘ some) → AlgebraicIndependent F' (w' ∘ some) → aeval w (map (aeval η).toRingHom R) = 0 → aeval w' (map (aeval p).toRingHom R) = 0 →
      map (aeval p).toRingHom R ≠ 0 → R.degreeOf none ≤ minpoly_nat_degree_degree_finrank_bounds F' w' → transcendence_basis_derivation_property F' L' → transcendence_basis_derivation_property F L
def prop_transfer_solution_existence : Prop := valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme → bounded_growth_witness 7 3 fun s C => fintype_indexed_property s fun K ι _ _ _ _ T κ => ∀ η : ι → K, bounded_degree_ideal_with_card_condition s η → independent_over_k C (witt_ideal dual_algebraic_closure_Q η) κ → (∃ e, derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e (zero_set_of_polynomials T κ)) → ∃ e, derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e (zero_set_of_polynomials T η)
def main_conclusion_two : Prop := for_alg_closed_char_zero fun k _ => ∀ (L π ρ σ : Type) [Field L] [Algebra k L] [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → L) (i : Option (Option σ) → ρ → π) (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (Z : Set (π → k)), let w := fun p : π → k => relative_trdeg_of_embeddings β fun o l => p (i o l)
  let G := {p ∈ Z | ∑ l, p (i none l) • β l ≠ 0 ∧ map (eval p) R ≠ 0 ∧ AlgebraicIndependent k (w p ∘ some) ∧ R.degreeOf none ≤ minpoly_nat_degree_degree_finrank_bounds k (w p)}
  field_extension_finitely_generated k L → is_prime_variety univ Z → (∀ p ∈ Z, ∑ l, p (i none l) • β l ≠ 0 → aeval (w p) (map (eval p) R) = 0) → ∀ p ∈ G, ∀ p' ∈ G, transcendence_basis_derivation_property k (adjoin k (range (w p))) → adjoin k (range (w p)) = adjoin k (range (w p'))
def prop_minimal_prime_membership : Prop := bounded_growth_witness 7 3 fun s C => ∀ (K ι π : Type) [Field K] [Algebra dual_algebraic_closure_Q K] [IsAlgClosed K] [Uncountable K] [Fintype ι] [Fintype π] (S : Set (ι ⊕ π → K)) (κ : ι → K), card ι + card π ≤ s → effective_complexity_bounds.set_closed_under_vanishing_equivalence s S →
  ∀ q ∈ (vanishingIdeal K {p | Sum.elim κ p ∈ S}).minimalPrimes, ∃ p, Sum.elim κ p ∈ S ∧ q ≤ witt_ideal K p ∧ ∀ l, filtration_structure_valuation_submodule_constructions C κ (p l)
def prop_field_generation_by_ratios : Prop := valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme → bounded_growth_witness 7 4 fun s C => fintype_indexed_property s fun K _ _ _ _ N T κ => ∀ (L : Type) [Field L] [Algebra K L] (ξ : Fin N → L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ zero_set_of_polynomials T κ, eval x P = 0) →
  ∀ W ≤ adjoin K (range ξ), transcendence_basis_derivation_property K W → ∃ (a : Option (Fin (N + 1)) → MvPolynomial (Fin N) K), (∀ o, (a o).totalDegree ≤ C ∧ ∀ α, filtration_structure_valuation_submodule_constructions C κ ((a o).coeff α)) ∧ aeval ξ (a none) ≠ 0 ∧
    W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none))
def prop_intermediate_field_decomposition : Prop := bounded_growth_witness 7 2 fun s C => entropy_method_data fun k Ω R _ _ _ _ _ _ => ∀ (F L κ μ : Type) [Field F] [Field L] [Algebra Ω F] [Algebra F L] [Algebra Ω L] [Algebra k L] [IsScalarTower Ω F L] [IsScalarTower k Ω L]
  [Fintype κ] [Fintype μ] (j : R →ₐ[Ω] L) q (t : Fin q → Ω) (y : κ → R) (ω : F) (w : μ → L) (e : μ → Ω), let z := Sum.elim (algebraMap Ω R ∘ t) y
  IsAlgClosed F → Algebra.IsAlgebraic Ω F → algebraic_elements_in_bottom Ω R → independent_pair_structure F j → IsTranscendenceBasis k t → adjoin k (range e) = ⊤ → V.cardinality_bounded_dependence_with_constant k s z → card μ ≤ s →
    (∀ i, w i ∈ adjoin Ω (insert (algebraMap F L ω) (range j))) → (∀ a ∈ insert (algebraMap F L ω) (range w ∪ range (algebraMap Ω L ∘ e)), ∃ P ≠ (0 : MvPolynomial (Option (Fin q ⊕ κ)) k),
      P.totalDegree ≤ s ∧ aeval (·.elim a (j ∘ z)) P = 0) → transcendence_basis_derivation_property F (adjoin F (range w)) → adjoin F (range w) ≠ ⊥ →
      ∃ (E : IntermediateField Ω R) (d : ℕ) (u : Fin d → E) (θ : E) (P : MvPolynomial (Option (Fin q ⊕ Fin d)) k), let x : Option (Fin q ⊕ Fin d) → R := (·.elim θ (Sum.elim (algebraMap Ω R ∘ t) (u ·)))
        0 < d ∧ transcendence_basis_derivation_property Ω E ∧ IsTranscendenceBasis Ω u ∧ (adjoin k (range x) : Set R) = E ∧ P ≠ 0 ∧ aeval x P = 0 ∧ q + d + P.totalDegree ≤ C
def prop_optimal_tuple_existence : Prop := valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme → effective_nullstellensatz_statement_transcendence_main_conjectures → bounded_growth_witness 8 1 fun s C => fintype_indexed_property s fun K _ _ _ _ N T η => bounded_degree_ideal_with_card_condition s η → (∃ e, derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e (zero_set_of_polynomials T η)) → ∃ n ≤ C, ∃ ξ : Fin n × Fin N → K,
  (∀ i, (fun l => ξ (i, l)) ∈ zero_set_of_polynomials T η) ∧ (∀ x : Fin n × Fin N → K, (∀ i, (fun l => x (i, l)) ∈ zero_set_of_polynomials T η) → witt_ideal dual_algebraic_closure_Q (Sum.elim η ξ) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim η x)) ∧
    ∃ W ≤ adjoin dual_algebraic_closure_Q (range (Sum.elim η ξ)), W ≠ ⊥ ∧ transcendence_basis_derivation_property dual_algebraic_closure_Q W
def prop_rational_vanishing_polynomial : Prop := valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme → effective_nullstellensatz_statement_transcendence_main_conjectures → bounded_growth_witness 19 3 fun s C => fintype_indexed_property s fun K ι _ _ _ N T η => bounded_degree_ideal_with_card_condition s η → (∃ e, derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e (zero_set_of_polynomials T η)) → ∃ n ≤ C, ∃ P : MvPolynomial (ι ⊕ Fin n × Fin N) dual_algebraic_closure_Q, monomial_product_eval_multilinear_expansion_and_weighted_bounds C P ∧
  (∃ x : Fin n × Fin N → K, (∀ i, (fun l => x (i, l)) ∈ zero_set_of_polynomials T η) ∧ aeval (Sum.elim η x) P ≠ 0) ∧ ∀ (κ : ι → ℚ) (x : Fin n × Fin N → ℚ), witt_ideal dual_algebraic_closure_Q η ≤ witt_ideal dual_algebraic_closure_Q (fun i => (κ i : dual_algebraic_closure_Q)) →
    (∀ i, (fun l => (x (i, l) : dual_algebraic_closure_Q)) ∈ zero_set_of_polynomials T fun i => (κ i : dual_algebraic_closure_Q)) → eval (fun o => ((Sum.elim κ x o : ℚ) : dual_algebraic_closure_Q)) P = 0
def derivation_quantifier_scheme (k d : ℕ) (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop := bounded_growth_witness k d fun s C => ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], ∀ N ≤ s, ∀ t : Set k,
  AlgebraicIndepOn ℚ id t → ∀ X : Set (Fin N → k), p s C (adjoin ℚ t) X
def prop_zariski_dense_covering : Prop := valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme → effective_nullstellensatz_statement_transcendence_main_conjectures → derivation_quantifier_scheme 20 1 fun s C Ω X => (∃ T : Set (MvPolynomial _ _), (∀ A ∈ T, A.totalDegree ≤ s ∧ ∀ α, A.coeff α ∈ Ω) ∧ X = {x | ∀ A ∈ T, eval x A = 0}) →
  (∃ e, derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e X) → prime_ideal_approximation C Ω X
def prop_decomposition_and_linear_preservation : Prop := bounded_growth_witness 7 3 fun s C => for_alg_closed_char_zero fun k _ => ∀ N ≤ s, ∀ X : Set (Fin N → k), main_sieve_estimate s X → (∃ 𝒵 : Set (Set _), 𝒵.encard ≤ C ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, is_prime_variety X Z ∧ main_sieve_estimate C Z) ∧
  ∀ M ≤ s, ∀ f : (Fin N → k) →ₗ[k] Fin M → k, main_sieve_estimate C {y | ∀ P, (∀ x ∈ X, eval (f x) P = 0) → eval y P = 0}
def prop_covering_without_solutions : Prop := valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme → effective_nullstellensatz_statement_transcendence_main_conjectures → derivation_quantifier_scheme 21 1 fun s C Ω X => main_sieve_estimate s X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ C ∧ morphism_group Ω X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, is_prime_variety X Z ∧ main_sieve_estimate C Z ∧ ∀ e, ¬ derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e Z
def conjunction_of_three_conditions_bounded_degree_implications : Prop := valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme → effective_nullstellensatz_statement_transcendence_main_conjectures → number_field_height.separating_polynomial_property_bounded_degree_variety_conjectures ∧ number_field_height.orbit_height_bound ∧ number_field_height.noetherian_fiberwise_analysis
end transcendence_main_conjectures.Y
