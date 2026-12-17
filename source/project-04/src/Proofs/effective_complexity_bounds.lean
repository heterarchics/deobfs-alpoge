import Proofs.empty_module_15
import Proofs.bounded_degree_ideals
import Proofs.bounded_complex_properties
import Proofs.valuation_subring_integrality
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField reduction_valuation_roth E291425 bounded_ackermann_dependence_framework bounded_polynomial_systems.algebraic_independence_bounding
open algebraic_height_dependence (ht_power_le_one)
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace effective_complexity_bounds

def trivial_spectrum_instance (K : Type) : fast_growing_bounds_algebraic.relation_data_fast_growing_bounds_algebraic K := ⟨Unit, fun _ x y => x = y⟩
def nontrivial_valuation_subrings (K : Type) [Field K] : fast_growing_bounds_algebraic.relation_data_fast_growing_bounds_algebraic K := ⟨{O : ValuationSubring K // O ≠ ⊤}, fun O x y => O.1.valuation x ≤ O.1.valuation y⟩
def uniform_bound_forall (P : ∀ (K σ κ : Type) [Field K] [Algebra dual_algebraic_closure_Q K] [Fintype σ] [Fintype κ], ℕ → Prop) : Prop :=
  ∀ (K σ κ : Type) [Field K] [Algebra dual_algebraic_closure_Q K] [Fintype σ] [Fintype κ] g, card σ + card κ ≤ g → P K σ κ g
def uniform_bound_alg_closed (P : ∀ (K σ κ : Type) [Field K] [Algebra dual_algebraic_closure_Q K] [Fintype σ] [Fintype κ], ℕ → Prop) : Prop :=
  uniform_bound_forall fun K σ κ _ _ _ _ g => IsAlgClosed K → P K σ κ g
def valuation_order_equivalence_effective_complexity_bounds {σ K K' : Type} [Field K] [Algebra dual_algebraic_closure_Q K] [Field K'] [Algebra dual_algebraic_closure_Q K'] (g : ℕ) (O : ValuationSubring K) (z : σ → K)
    (O' : ValuationSubring K') (z' : σ → K') : Prop :=
  ∀ P Q, monomial_product_eval_multilinear_expansion_and_weighted_bounds g P → monomial_product_eval_multilinear_expansion_and_weighted_bounds g Q → (O.valuation (aeval z P) ≤ O.valuation (aeval z Q) ↔ O'.valuation (aeval z' P) ≤ O'.valuation (aeval z' Q))

def ranking_property : Prop := uniform_bound_forall fun K σ κ _ _ _ _ g => (∀ P : MvPolynomial σ dual_algebraic_closure_Q, monomial_product_eval_multilinear_expansion_and_weighted_bounds g P → (∀ e, monomial_product_eval_multilinear_expansion_and_weighted_bounds g (homogeneousComponent e P)) ∧
    (∀ i, monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 1 g) (pderiv i P)) ∧ (∀ f : σ → MvPolynomial κ dual_algebraic_closure_Q, (∀ i, monomial_product_eval_multilinear_expansion_and_weighted_bounds g (f i)) → monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 1 g) (bind₁ f P)) ∧
    (∀ f : σ → MvPolynomial σ dual_algebraic_closure_Q, (∀ i, monomial_product_eval_multilinear_expansion_and_weighted_bounds g (f i)) → ∀ b ≤ g, monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 1 g) ((bind₁ f)^[b] P)) ∧
    (∀ f : σ → κ, monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 1 g) (rename f P)) ∧ ∀ c : σ → dual_algebraic_closure_Q, (∀ i, dimension_parameters g (c i)) → dimension_parameters (U 1 g) (aeval c P)) ∧
  (∀ f : κ → MvPolynomial σ dual_algebraic_closure_Q, (∀ l, monomial_product_eval_multilinear_expansion_and_weighted_bounds g (f l)) → monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 1 g) (∑ l, f l) ∧ monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 1 g) (∏ l, f l)) ∧
  (∀ H : MvPolynomial σ ℤ, main_estimates_and_descent g H → monomial_product_eval_multilinear_expansion_and_weighted_bounds (g + 2) (map (algebraMap ℤ dual_algebraic_closure_Q) H)) ∧ {P : MvPolynomial σ dual_algebraic_closure_Q | monomial_product_eval_multilinear_expansion_and_weighted_bounds g P}.encard ≤ U 1 g ∧
  {I : Ideal (MvPolynomial σ dual_algebraic_closure_Q) | ideal_generated_by_bounded_degree_elements_effective_complexity_bounds g I}.encard ≤ U 1 g ∧ (∀ z : σ → K, (∃ P ≠ 0, monomial_product_eval_multilinear_expansion_and_weighted_bounds g P ∧ aeval z P = 0) → bounded_algebraic_dependence (U 1 g) z) ∧
  ∀ y : κ → K, AlgebraicIndependent dual_algebraic_closure_Q y → {a | cardinality_bounded_dependence_with_constant y g a}.encard ≤ U 1 g ∧ ∀ w : σ → K, (∀ l, cardinality_bounded_dependence_with_constant y g (w l)) →
    (∀ a, exists_bounded_degree_ratio_representation g w a → cardinality_bounded_dependence_with_constant y (U 1 g) a) ∧ ∀ δ : Derivation dual_algebraic_closure_Q K K, (∀ t, cardinality_bounded_dependence_with_constant y g (δ (y t))) → ∀ l, cardinality_bounded_dependence_with_constant y (U 1 g) (δ (w l))
def effective_field_structure : Prop := uniform_bound_alg_closed fun K σ _ _ _ _ _ g => fast_growing_bounds_algebraic.K.effective_transfer_property (trivial_spectrum_instance K) ∧ fast_growing_bounds_algebraic.K.effective_transfer_property (nontrivial_valuation_subrings K) ∧ (Uncountable K → fast_growing_bounds_algebraic.K.tensor_ranking_property (trivial_spectrum_instance K)) ∧
  (∀ c : K, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry g c → ∃ c', dimension_parameters (g + 2) c' ∧ algebraMap dual_algebraic_closure_Q K c' = c) ∧ (∀ c, dimension_parameters g c → fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (U 1 g) (algebraMap dual_algebraic_closure_Q K c)) ∧
  (∀ S : Set (σ → K), (set_closed_under_vanishing_equivalence g S → fast_growing_bounds_algebraic.invariant_under_equivalence (trivial_spectrum_instance K) (U 2 g) fun _ z => z ∈ S) ∧ (fast_growing_bounds_algebraic.invariant_under_equivalence (trivial_spectrum_instance K) g (fun _ z => z ∈ S) → set_closed_under_vanishing_equivalence (U 2 g) S))
def effective_transfer_property : Prop := uniform_bound_alg_closed fun K σ κ _ _ _ _ g => (∀ (L : Type) [Field L] [Algebra dual_algebraic_closure_Q L] (z : σ → L) (z' : σ → K) (w : κ → L), cost_structure (U 9 g) z z' →
    ∃ w', cost_structure g (Sum.elim z w) (Sum.elim z' w')) ∧ (∀ z : σ → K, ∃ c : σ → dual_algebraic_closure_Q, (∀ i, dimension_parameters (U 9 g) (c i)) ∧ cost_structure g z c) ∧
  (∀ S : Set (σ → dual_algebraic_closure_Q), set_closed_under_vanishing_equivalence g S → S.Finite → S.ncard ≤ U 9 g ∧ ∀ c ∈ S, ∀ i, dimension_parameters (U 9 g) (c i)) ∧
  ∀ (O O' : ValuationSubring K) (z z' : σ → K) (w : κ → K), O ≠ ⊤ → O' ≠ ⊤ → valuation_order_equivalence_effective_complexity_bounds (U 9 g) O z O' z' → ∃ w', valuation_order_equivalence_effective_complexity_bounds g O (Sum.elim z w) O' (Sum.elim z' w')
def height_reduction_statement : Prop := ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K) (_ : Algebra Ω K)
  (_ : IsScalarTower k Ω K), Uncountable K ∧ ∀ (σ : Type) [Finite σ], (∀ p : Ideal (MvPolynomial σ k), p.IsPrime → ∃ z : σ → K, witt_ideal k z = p) ∧
    ∀ p : Ideal (MvPolynomial σ Ω), p.IsPrime → ∃ z : σ → K, witt_ideal Ω z = p

def effective_vanishing_ideal : Prop := uniform_bound_alg_closed fun K σ κ _ _ _ _ g => (∀ (S : Set (κ ⊕ σ → K)) (a : κ → K), Uncountable K → set_closed_under_vanishing_equivalence g S → let I := vanishingIdeal K {x | Sum.elim a x ∈ S}
    I.minimalPrimes.ncard ≤ U 9 g ∧ ∀ q ∈ insert I I.minimalPrimes, ideal_generated_by_total_degree_bounded_elements (U 9 g) q ∧
      (IsEmpty κ → q = Ideal.span {f ∈ q | ∃ P, monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 15 g) P ∧ map (algebraMap dual_algebraic_closure_Q K) P = f})) ∧
  ∀ V : Submodule dual_algebraic_closure_Q (σ → dual_algebraic_closure_Q), set_closed_under_vanishing_equivalence g (V : Set (σ → dual_algebraic_closure_Q)) → V = Submodule.span dual_algebraic_closure_Q {c ∈ V | ∀ i, dimension_parameters (U 15 g) (c i)}
def property_closed_under_supremum : Prop := uniform_bound_forall fun K σ _ _ _ _ _ g => ∀ (S : Set (σ → K)) z, set_closed_under_vanishing_equivalence g S → z ∈ S →
  ∃ p : Ideal (MvPolynomial σ dual_algebraic_closure_Q), p.IsPrime ∧ ideal_generated_by_bounded_degree_elements_effective_complexity_bounds (U 20 g) p ∧ p ≤ witt_ideal dual_algebraic_closure_Q z ∧ ∀ z', independent_over_k g p z' → z' ∈ S
def effective_transcendence_bounds : Prop := uniform_bound_forall fun K σ κ _ _ _ _ g => (∀ (a : σ → K) (b : κ → K), bounded_degree_ideal_with_card_condition g a → (∀ l, exists_bounded_degree_ratio_representation g a (b l)) → bounded_degree_ideal_with_card_condition (U 35 g) b) ∧
  (∀ I : Ideal (MvPolynomial σ dual_algebraic_closure_Q), ideal_generated_by_bounded_degree_elements_effective_complexity_bounds g I → ∀ p ∈ I.minimalPrimes, ideal_generated_by_bounded_degree_elements_effective_complexity_bounds (U 25 g) p) ∧
  (∀ p : Ideal (MvPolynomial σ dual_algebraic_closure_Q), p.IsPrime → (∃ P ∉ p, monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 2 g) P ∧ ∀ Q ∉ p, monomial_product_eval_multilinear_expansion_and_weighted_bounds g Q → Q ∣ P) ∧
    ∃ P ∉ p, monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 2 g) P ∧ (∃ e, P.IsHomogeneous e) ∧ ∀ Q ∉ p, monomial_product_eval_multilinear_expansion_and_weighted_bounds g Q → (∃ e, Q.IsHomogeneous e) → Q ∣ P) ∧
  (∀ (a : σ → K) (f : κ → σ), ideal_generated_by_total_degree_bounded_elements g (witt_ideal dual_algebraic_closure_Q a) → ideal_generated_by_total_degree_bounded_elements (U 20 g) (witt_ideal dual_algebraic_closure_Q (a ∘ f))) ∧
  ∀ (a : σ → K) (t : K), bounded_degree_ideal_with_card_condition g a → Transcendental (adjoin dual_algebraic_closure_Q (Set.range a)) t → bounded_degree_ideal_with_card_condition (g + 1) fun o : Option σ => o.elim t a
def effective_algebraic_independence : Prop := uniform_bound_forall fun K σ κ _ _ _ _ g => ∀ (a : σ → K) (y : κ → K), AlgebraicIndependent dual_algebraic_closure_Q y → ((∀ l, cardinality_bounded_dependence_with_constant y g (a l)) → bounded_degree_ideal_with_card_condition (U 60 g) a) ∧
  ((∀ l, exists_nonzero_poly_vanishing_at_point y g (a l)) → ideal_generated_by_total_degree_bounded_elements (U 40 g) (witt_ideal dual_algebraic_closure_Q a)) ∧ (bounded_degree_ideal_with_card_condition g a → Set.range y ⊆ Set.range a → ∀ l, a l ∈ finite_vanishing_set_exists (Set.range y) → cardinality_bounded_dependence_with_constant y (U 40 g) (a l))
def effective_linear_relations : Prop := uniform_bound_forall fun K σ _ _ _ _ _ g => ∀ a : σ → K, (bounded_degree_ideal_with_card_condition g a → ∀ c : σ → dual_algebraic_closure_Q, ∑ i, c i • a i = 0 →
    c ∈ Submodule.span dual_algebraic_closure_Q {c' : σ → dual_algebraic_closure_Q | ∑ i, c' i • a i = 0 ∧ ∀ i, dimension_parameters (U 30 g) (c' i)}) ∧
  ∀ P : MvPolynomial σ dual_algebraic_closure_Q, P.totalDegree ≤ g → bounded_degree_ideal_with_card_condition g (fun o : Option σ => o.elim (aeval a P) a) →
    ∃ P', monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 70 g) P' ∧ P'.support ⊆ P.support ∧ aeval a P' = aeval a P
def effective_height_comparison : Prop := uniform_bound_forall fun K σ κ _ _ _ _ g => ∀ (a : σ → K) (b : κ → K), bounded_degree_ideal_with_card_condition g (Sum.elim a b) →
  (∀ O : ValuationSubring K, Over dual_algebraic_closure_Q O → value_group_of_family O a ≤ value_group_of_family O b) → ∃ N : ℕ, 0 < N ∧ N ≤ U 90 g ∧ ∀ (α : σ → dual_algebraic_closure_Q) (β : κ → dual_algebraic_closure_Q),
    witt_ideal dual_algebraic_closure_Q (Sum.elim a b) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim α β) → (∀ v : NumberField.InfinitePlace dual_algebraic_closure_Q, ⨆ i, v (α i) ≤ N * ⨆ i, v (β i)) ∧
      (∀ q : proper_valuation_subring, q.v N * value_group_of_family q.1 α ≤ value_group_of_family q.1 β) ∧ (α ≠ 0 → abs_log_height α ≤ abs_log_height β + U 91 g)
def effective_height_bound_number_field : Prop := (∀ g (a : dual_algebraic_closure_Q), (minpoly ℚ a).natDegree ≤ g → ht_power_le_one a ≤ g → dimension_parameters (U 1 g) a) ∧
  bounded_ackermann_dependence_framework.is_pull_family fun Ω _ _ _ _ G M => ∀ g, U 1 g ≤ G → (∀ t, M.val (M.y t) ∈ galois_stability_and_eigenvalue_rigidity g) → ∃ E : number_field_data, Module.finrank ℚ E.F ≤ U 2 g ∧ ∀ a, cardinality_bounded_dependence_with_constant M.y g a →
    M.val a ∈ E.F ∧ M.ht a ≤ U 1 g * (∑ t, M.ht (M.y t) + 1)
end effective_complexity_bounds
