import Proofs.witt_vector_identities
import Proofs.special_linear_generation

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

def lipschitz_implication_statement : Prop := zeta_xi_predicate_quantifier fun ζ ξ κ => encoding_properties ζ ξ κ → ∀ l, continuity_bound_property ξ l → encoding_lipschitz_property ξ l

def sparse_matrix_entropy_witt_vector : Prop := p_adic_separation_and_convergence → zeta_xi_predicate_quantifier fun {p} _ _ _ {n} ζ ξ κ => encoding_properties ζ ξ κ →
  ∀ κ₁ l, minkowski_functional_axioms ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → product_finite_type → ZMod (p ^ n)) (V : B → product_finite_type → ZMod (p ^ n)),
    uniform_random_variable (fun ω α => Sum.elim Z V α ω) → uniform_random_variable (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, norm_compatibility_condition ζ ξ (Sum.elim Z V) (.inr b) N ∧ norm_compatibility_condition ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (teichmuller_matrix b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (teichmuller_matrix b k c t) (Pi.single ((), j) 1)) ≤ 4 * l * √(probabilistic_independence_bounds.H fun ω => Z k ω - Z' k ω)

def lipschitz_main_statement : Prop := p_adic_separation_and_convergence → transvection_special_linear → matrix_extension_to_sl → xi_implies_property → integral_element_implies_membership → integral_element_implies_membership_v2 →
  sparse_matrix_entropy_witt_vector → zeta_xi_predicate_quantifier fun ζ ξ κ => encoding_properties ζ ξ κ →
  ∀ κ₁ l, minkowski_functional_axioms ζ κ κ₁ l → continuity_bound_property ξ l

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
