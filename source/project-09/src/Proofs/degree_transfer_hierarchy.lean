module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework
open MvPolynomial

def algebraic_independent_partition : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K), (∀ i, bounded_dependence_with_constant g E.y (c i)) →
  ∃ (s : Finset γ) (t : Finset E.τ), s.card + t.card = Fintype.card E.τ ∧
    AlgebraicIndependent ℚ (Sum.elim (fun i : s => c i) (fun i : t => E.y i)) ∧
    AlgebraicIndependent (gen c) (fun i : t => E.y i)

def linear_independence_coefficient_transfer : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ γ κ ι : Type) [Fintype κ] [Fintype ι]
  (u : τ → K) (c : γ → K) (e : κ → K) (Q : MvPolynomial (τ ⊕ γ) ℤ) (P : Option ι → κ → MvPolynomial (τ ⊕ γ) ℤ)
  (v : Option ι → K) (b : ι → K), AlgebraicIndependent (gen c) u → LinearIndependent (gen (Sum.elim u c)) e →
  aeval (Sum.elim u c) Q ≠ 0 → (∀ m, aeval (Sum.elim u c) Q * v m = ∑ k, aeval (Sum.elim u c) (P m k) * e k) →
  (∀ j, b j ∈ gen c) → ((∑ j, b j * v (some j) = v none) ↔ ∀ (k : κ) (β : τ →₀ ℕ),
    ∑ j, b j * aeval c ((sumAlgEquiv ℤ τ γ (P (some j) k)).coeff β) = aeval c ((sumAlgEquiv ℤ τ γ (P none k)).coeff β))

section
variable (G : ℕ → ℕ)

def matroid_extension : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (τ' : Type) [Fintype τ'] (y' : τ' → E.K) (x : E.K),
  Fintype.card τ' = Fintype.card E.τ → E.good_tuple_structure_truncated_gauge_approximation g y' → bounded_dependence_with_constant g E.y x → bounded_dependence_with_constant (G g) y' x

def existence_of_nonzero_polynomial_relation : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ κ μ : Type) [Fintype γ] [Fintype κ] [Fintype μ]
  (w : γ → E.K) (e : κ → E.K) (v : μ → E.K), (∀ i, E.y i ∈ gen w) → E.good_tuple_structure_truncated_gauge_approximation g w → E.good_tuple_structure_truncated_gauge_approximation g e → Fintype.card μ ≤ g →
  (∀ m, bounded_dependence_with_constant g E.y (v m) ∧ v m ∈ Submodule.span (gen w) (Set.range e)) →
    ∃ (Q : MvPolynomial γ ℤ) (P : μ → κ → MvPolynomial γ ℤ), main_estimates_and_descent (G g) Q ∧ (∀ m k, main_estimates_and_descent (G g) (P m k)) ∧
      aeval w Q ≠ 0 ∧ ∀ m, aeval w Q * v m = ∑ k, aeval w (P m k) * e k

end

def bounded_dependence_growth : Prop := ∀ G, non_indep_bounded_is_small G → matroid_extension fun g => G (g + 1)

def fourth_iterate_degree_transfer : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → polynomial_l1_norm_height → ∀ G, good_function_structure_probabilistic_independence_bounds G → span_membership_decomposition G → Quot G → existence_of_nonzero_polynomial_relation G^[4]

def span_from_degree_transfer : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → polynomial_l1_norm_height → algebraic_independent_partition → linear_independence_coefficient_transfer → ∀ G, good_function_structure_probabilistic_independence_bounds G →
  matroid_extension (fun g => G (g + 1)) → existence_of_nonzero_polynomial_relation G^[4] → number_field_p_adic_transfer G → cramer_rule_determinant G → Span G^[10]

def chain_of_seven_growth_hierarchy_propositions : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → polynomial_l1_norm_height → algebraic_independent_partition → linear_independence_coefficient_transfer → bounded_dependence_growth →
  fourth_iterate_degree_transfer → span_from_degree_transfer → lift_preserves_prop_i_bounded_complexity_framework_2

end bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework
