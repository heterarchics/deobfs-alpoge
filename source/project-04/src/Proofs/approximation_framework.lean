import Proofs.integer_valued_process
import Proofs.local_approximation

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

def approximation_embedding_invariance : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ),
  transcendence_basis_structure Z z π → ∀ e : τ ↪ σ, transcendence_basis_structure (Z ∘ e) (z ∘ e) π

def approximation_componentwise : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ),
  transcendence_basis_structure Z z π → ∀ α, field_extension_data (Z α) (z α) π

def approximation_group_action_invariance : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ),
  transcendence_basis_structure Z z π → ∀ g : exists_renaming_subgroup, transcendence_basis_structure (transformed_process g Z) z π

def approximation_additivity_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_valued_function) (z : σ → ℝ) (π π' : ℝ),
  transcendence_basis_structure Z z π → (∀ α, Loc (Z' α)) → exists_nonvanishing_homogeneous Z Z' π' → transcendence_basis_structure Z' z (π + π')

def approximation_polynomial_compatibility_approximation_framework : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → integer_valued_function) (π : ℝ), exists_nonvanishing_homogeneous Z Z' π →
  ∀ f : τ → (σ → ℤ) → ℤ, exists_nonvanishing_homogeneous (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def approximation_measure_bound_approximation_framework : Prop := ∀ (X : integer_valued_function) (x π : ℝ), field_extension_data X x π → probability_x (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def approximation_update_dependent_function_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ), transcendence_basis_structure Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    transcendence_basis_structure (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z (π + 2 * N / Real.exp (z α))

def existence_of_approximating_extension : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset pair_index_type_entropy_decomposition_determinant) (w : τ → ℝ),
  ∃ (V : τ → integer_valued_function) (I' : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I I' ∧ entropy_decomposition_matrix_word_quotient_entropy_2 V w I'

def approximation_sum_combination_approximation_framework : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π π' : ℝ)
  (V Y : τ → integer_valued_function) (w N : τ → ℝ) (I I' : Finset pair_index_type_entropy_decomposition_determinant),
  entropy_decomposition_matrix_word_quotient_entropy_2 V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set pair_index_type_entropy_decomposition_determinant)) → (∀ α, DependsOn (Z α) (I : Set pair_index_type_entropy_decomposition_determinant)) →
  transcendence_basis_structure Z z π → (∀ β, 0 ≤ N β) → probability_x (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  transcendence_basis_structure (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w) (π + π' + ∑ β, 2 * N β / Real.exp (w β))

def approximation_equivalence_preservation : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z Z' : σ → integer_valued_function) (V V' : τ → integer_valued_function) (w : τ → ℝ)
  (I I' K K' : Finset pair_index_type_entropy_decomposition_determinant),
  entropy_decomposition_matrix_word_quotient_entropy_2 V w I' → entropy_decomposition_matrix_word_quotient_entropy_2 V' w K' → Disjoint I I' → Disjoint K K' → (∀ α, DependsOn (Z α) (I : Set pair_index_type_entropy_decomposition_determinant)) →
  (∀ α, DependsOn (Z' α) (K : Set pair_index_type_entropy_decomposition_determinant)) → C_measure_equals Z = C_measure_equals Z' → C_measure_equals (Sum.elim Z V) = C_measure_equals (Sum.elim Z' V')

def renaming_exists_with_dependency_bound : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_valued_function) (I : Finset pair_index_type_entropy_decomposition_determinant) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set pair_index_type_entropy_decomposition_determinant)) → (∀ α, DependsOn (Z' α) (I : Set pair_index_type_entropy_decomposition_determinant)) → instance_transfer (C_measure_equals Z) (C_measure_equals Z') ≤ π →
  ∃ g : exists_renaming_subgroup, Renaming g.1 I ∧ exists_nonvanishing_homogeneous (transformed_process g Z) Z' π

def renaming_exists_local : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_valued_function) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → instance_transfer (C_measure_equals Z) (C_measure_equals Z') ≤ π → ∃ g : exists_renaming_subgroup, exists_nonvanishing_homogeneous (transformed_process g Z) Z' π

def single_variable_separation_bound : Prop := ∀ (X : integer_valued_function) (x π : ℝ), field_extension_data X x π → 0 ≤ x →
  ∃ g : exists_renaming_subgroup, probability_x (fun ω => loc_rename g (probabilistic_independence_bounds.shifted_exp_index x 0) ω ≠ X ω) ≤ π

def entropy_bound_with_query_costs : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ), transcendence_basis_structure Z z π →
  ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) → approximation_data_structure_inner_product_convergence Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def local_implies_encoding_exists : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_valued_function) (π : ℝ),
  (∀ α, Loc (Z α)) → approximation_data_structure_inner_product_convergence Z (fun _ => q) π → ∃ E, good_polynomial_condition_approximation_framework q Z E π

def encoding_with_disjoint_auxiliary_set : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_valued_function) (I K : Finset pair_index_type_entropy_decomposition_determinant) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set pair_index_type_entropy_decomposition_determinant)) → approximation_data_structure_inner_product_convergence Z (fun _ => q) π →
  ∃ (E : σ → product_finite_type → ZMod q) (I' : Finset pair_index_type_entropy_decomposition_determinant), Disjoint K I' ∧ (∀ α, DependsOn (E α) ((I : Set pair_index_type_entropy_decomposition_determinant) ∪ I')) ∧ good_polynomial_condition_approximation_framework q Z E π

def encoding_additive_under_closeness_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z Z' : σ → integer_valued_function) (E : σ → product_finite_type → ZMod q)
  (p π : ℝ), good_polynomial_condition_approximation_framework q Z E p → exists_nonvanishing_homogeneous Z Z' π → good_polynomial_condition_approximation_framework q Z' E (p + π)

def encoding_invariant_under_renaming_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_valued_function) (E : σ → product_finite_type → ZMod q) (p : ℝ),
  good_polynomial_condition_approximation_framework q Z E p → (∀ α, Loc (Z α)) → ∀ g : exists_renaming_subgroup, good_polynomial_condition_approximation_framework q (transformed_process g Z) (fun α => loc_rename g (E α)) p

def encoding_preserved_under_surjective_homomorphism_approximation_framework : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → integer_valued_function) (E : σ → product_finite_type → ZMod q) (p : ℝ) (Y : τ → integer_valued_function) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  good_polynomial_condition_approximation_framework q Z E p → Function.Surjective Φ → (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  good_polynomial_condition_approximation_framework q Y (fun β ω => Φ (fun α => E α ω) β) p

def encoding_linear_combination_forward_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_valued_function) (E : σ → product_finite_type → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), good_polynomial_condition_approximation_framework q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  good_polynomial_condition_approximation_framework q (elementary_row_equiv Z α γ β χ) (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def encoding_linear_combination_inverse_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_valued_function) (E' : σ → product_finite_type → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), α ≠ γ → IsUnit (β : ZMod q) → good_polynomial_condition_approximation_framework q (elementary_row_equiv Z α γ β χ) E' p →
  ∃ E, good_polynomial_condition_approximation_framework q Z E p ∧ E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def encoding_difference_entropy_bound : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_valued_function) (E E' : σ → product_finite_type → ZMod q)
  (p p' : ℝ), good_polynomial_condition_approximation_framework q Z E p → good_polynomial_condition_approximation_framework q Z E' p' → p + p' ≤ 1 / 2 → ∀ α,
  probabilistic_independence_bounds.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

def closeness_symmetric_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_valued_function) (π : ℝ), exists_nonvanishing_homogeneous Z Z' π → exists_nonvanishing_homogeneous Z' Z π

def closeness_triangle_inequality : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → integer_valued_function) (π π' : ℝ), exists_nonvanishing_homogeneous Z Z' π → exists_nonvanishing_homogeneous Z' Z'' π' → exists_nonvanishing_homogeneous Z Z'' (π + π')

def encoding_monotone_in_cost : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_valued_function) (E : σ → product_finite_type → ZMod q) (p p' : ℝ),
  good_polynomial_condition_approximation_framework q Z E p → p ≤ p' → good_polynomial_condition_approximation_framework q Z E p'

def encoding_preserved_under_embedding_approximation_framework : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → integer_valued_function) (E : σ → product_finite_type → ZMod q) (p : ℝ), good_polynomial_condition_approximation_framework q Z E p → ∀ e : τ ↪ σ, good_polynomial_condition_approximation_framework q (Z ∘ e) (E ∘ e) p

def equivariance_of_relation_under_group_action_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_valued_function) (π : ℝ) (g : exists_renaming_subgroup),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → exists_nonvanishing_homogeneous Z Z' π → exists_nonvanishing_homogeneous (transformed_process g Z) (transformed_process g Z') π

def group_action_compatibility_approximation_framework : Prop := ∀ {σ : Type} (g g' : exists_renaming_subgroup) (Z : σ → integer_valued_function), transformed_process (g * g') Z = transformed_process g (transformed_process g' Z)

def monotonicity_of_relation_in_parameter : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π π' : ℝ), transcendence_basis_structure Z z π → π ≤ π' → transcendence_basis_structure Z z π'

def relation_under_swap_with_shift : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ), transcendence_basis_structure Z z π →
  ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ, transcendence_basis_structure (elementary_row_equiv Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

def composition_of_relations_via_group_element : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_valued_function) (z : σ → ℝ) (π π' : ℝ),
  transcendence_basis_structure Z z π → transcendence_basis_structure Z' z π' → ∃ g : exists_renaming_subgroup, exists_nonvanishing_homogeneous (transformed_process g Z) Z' (π + π')

def all_axioms_conjunction_approximation_framework : Prop :=
  approximation_embedding_invariance ∧ approximation_componentwise ∧ approximation_group_action_invariance ∧ approximation_additivity_approximation_framework ∧ approximation_polynomial_compatibility_approximation_framework ∧ approximation_measure_bound_approximation_framework ∧ approximation_update_dependent_function_approximation_framework ∧ existence_of_approximating_extension ∧ approximation_sum_combination_approximation_framework ∧ equivariance_of_relation_under_group_action_approximation_framework ∧ group_action_compatibility_approximation_framework ∧
  renaming_exists_with_dependency_bound ∧ renaming_exists_local ∧ single_variable_separation_bound ∧ entropy_bound_with_query_costs ∧ local_implies_encoding_exists ∧ encoding_with_disjoint_auxiliary_set ∧ encoding_additive_under_closeness_approximation_framework ∧ encoding_invariant_under_renaming_approximation_framework ∧ encoding_preserved_under_surjective_homomorphism_approximation_framework ∧ encoding_linear_combination_forward_approximation_framework ∧
  encoding_linear_combination_inverse_approximation_framework ∧ encoding_difference_entropy_bound ∧ closeness_symmetric_approximation_framework ∧ closeness_triangle_inequality ∧ encoding_monotone_in_cost ∧ encoding_preserved_under_embedding_approximation_framework ∧ monotonicity_of_relation_in_parameter ∧ relation_under_swap_with_shift ∧ composition_of_relations_via_group_element

end bounded_height_framework.E
