import Proofs.integer_process_measure_bound
import Proofs.local_approximation

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

def approximation_embedding_invariance : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ),
  realizes_L Z z π → ∀ e : τ ↪ σ, realizes_L (Z ∘ e) (z ∘ e) π

def approximation_componentwise : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ),
  realizes_L Z z π → ∀ α, field_structure_field_extension_transfer (Z α) (z α) π

def approximation_group_action_invariance : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ),
  realizes_L Z z π → ∀ g : exists_renaming_subgroup, realizes_L (transformed_process g Z) z π

def approximation_additivity_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_valued_function) (z : σ → ℝ) (π π' : ℝ),
  realizes_L Z z π → (∀ α, Loc (Z' α)) → twisted_all_steps_in_complement Z Z' π' → realizes_L Z' z (π + π')

def approximation_polynomial_compatibility_approximation_framework : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → integer_valued_function) (π : ℝ), twisted_all_steps_in_complement Z Z' π →
  ∀ f : τ → (σ → ℤ) → ℤ, twisted_all_steps_in_complement (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def probability_tail_bound_approximation_framework : Prop := ∀ (X : integer_valued_function) (x π : ℝ), field_structure_field_extension_transfer X x π →
    probability_x (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def perturbation_bound_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ),
    realizes_L Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    realizes_L (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z (π + 2 * N / Real.exp (z α))

def existence_of_approximating_extension : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset pair_index_type_entropy_decomposition_determinant) (w : τ → ℝ),
  ∃ (V : τ → integer_valued_function) (I' : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I I' ∧ entropy_decomposition_matrix_word_quotient_entropy_2 V w I'

def independent_combination_bound : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π π' : ℝ)
  (V Y : τ → integer_valued_function) (w N : τ → ℝ) (I I' : Finset pair_index_type_entropy_decomposition_determinant),
  entropy_decomposition_matrix_word_quotient_entropy_2 V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set pair_index_type_entropy_decomposition_determinant)) →
      (∀ α, DependsOn (Z α) (I : Set pair_index_type_entropy_decomposition_determinant)) →
  realizes_L Z z π → (∀ β, 0 ≤ N β) → probability_x (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  realizes_L (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w) (π + π' + ∑ β, 2 * N β / Real.exp (w β))

def renaming_approximation : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_valued_function) (I : Finset pair_index_type_entropy_decomposition_determinant) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set pair_index_type_entropy_decomposition_determinant)) → (∀ α, DependsOn (Z' α) (I : Set pair_index_type_entropy_decomposition_determinant)) →
      total_variation_distance (C_measure_equals Z) (C_measure_equals Z') ≤ π →
  ∃ g : exists_renaming_subgroup, Renaming g.1 I ∧ twisted_all_steps_in_complement (transformed_process g Z) Z' π

def renaming_exists_local : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_valued_function) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → total_variation_distance (C_measure_equals Z) (C_measure_equals Z') ≤ π → ∃ g : exists_renaming_subgroup, twisted_all_steps_in_complement (transformed_process g Z) Z' π

def single_variable_separation_bound : Prop := ∀ (X : integer_valued_function) (x π : ℝ), field_structure_field_extension_transfer X x π → 0 ≤ x →
  ∃ g : exists_renaming_subgroup, probability_x (fun ω => loc_rename g (probabilistic_independence_bounds.shifted_exp_index x 0) ω ≠ X ω) ≤ π

def power_bound_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ), realizes_L Z z π →
  ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) → approximation_data_structure_inner_product_convergence Z Q (π + ∑ α, if Q α =
      1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def existence_of_approximation_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_valued_function)
    (π : ℝ),
  (∀ α, Loc (Z α)) → approximation_data_structure_inner_product_convergence Z (fun _ => q) π → ∃ E, good_polynomial_condition_approximation_framework q Z E π

def existence_with_independence : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_valued_function)
    (I K : Finset pair_index_type_entropy_decomposition_determinant) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set pair_index_type_entropy_decomposition_determinant)) → approximation_data_structure_inner_product_convergence Z (fun _ => q) π →
  ∃ (E : σ → product_finite_type → ZMod q) (I' : Finset pair_index_type_entropy_decomposition_determinant), Disjoint K I' ∧
      (∀ α, DependsOn (E α) ((I : Set pair_index_type_entropy_decomposition_determinant) ∪ I')) ∧ good_polynomial_condition_approximation_framework q Z E π

def additivity_of_entropy_bound_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z Z' : σ → integer_valued_function)
    (E : σ → product_finite_type → ZMod q)
  (p π : ℝ), good_polynomial_condition_approximation_framework q Z E p → twisted_all_steps_in_complement Z Z' π → good_polynomial_condition_approximation_framework q Z' E (p + π)

def group_action_preserves_entropy_bound : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_valued_function)
    (E : σ → product_finite_type → ZMod q) (p : ℝ),
  good_polynomial_condition_approximation_framework q Z E p → (∀ α, Loc (Z α)) → ∀ g : exists_renaming_subgroup, good_polynomial_condition_approximation_framework q (transformed_process g Z) (fun α => loc_rename g (E α)) p

def surjective_homomorphism_preserves_entropy_bound : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ)
    [NeZero q]
  (Z : σ → integer_valued_function) (E : σ → product_finite_type → ZMod q) (p : ℝ) (Y : τ → integer_valued_function) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  good_polynomial_condition_approximation_framework q Z E p → Function.Surjective Φ →
      (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  good_polynomial_condition_approximation_framework q Y (fun β ω => Φ (fun α => E α ω) β) p

def elementary_update_preserves_entropy_bound : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_valued_function)
    (E : σ → product_finite_type → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), good_polynomial_condition_approximation_framework q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  good_polynomial_condition_approximation_framework q (elementary_row_equiv Z α γ β χ) (Function.update E α fun ω =>
      (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def elementary_update_factorization_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_valued_function)
    (E' : σ → product_finite_type → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), α ≠ γ → IsUnit (β : ZMod q) → good_polynomial_condition_approximation_framework q (elementary_row_equiv Z α γ β χ) E' p →
  ∃ E, good_polynomial_condition_approximation_framework q Z E p ∧ E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def entropy_difference_bound_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_valued_function)
    (E E' : σ → product_finite_type → ZMod q)
  (p p' : ℝ), good_polynomial_condition_approximation_framework q Z E p → good_polynomial_condition_approximation_framework q Z E' p' → p + p' ≤ 1 / 2 → ∀ α,
  probabilistic_independence_bounds.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

def closeness_symmetric_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_valued_function) (π : ℝ), twisted_all_steps_in_complement Z Z' π → twisted_all_steps_in_complement Z' Z π

def additivity_of_partition_condition : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → integer_valued_function) (π π' : ℝ), twisted_all_steps_in_complement Z Z' π →
    twisted_all_steps_in_complement Z' Z'' π' → twisted_all_steps_in_complement Z Z'' (π + π')

def monotonicity_of_entropy_bound_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → integer_valued_function)
    (E : σ → product_finite_type → ZMod q) (p p' : ℝ),
  good_polynomial_condition_approximation_framework q Z E p → p ≤ p' → good_polynomial_condition_approximation_framework q Z E p'

def embedding_preserves_entropy_bound : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ)
    [NeZero q]
  (Z : σ → integer_valued_function) (E : σ → product_finite_type → ZMod q) (p : ℝ), good_polynomial_condition_approximation_framework q Z E p → ∀ e : τ ↪ σ,
      good_polynomial_condition_approximation_framework q (Z ∘ e) (E ∘ e) p

def equivariance_of_relation_under_group_action_approximation_framework : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_valued_function) (π : ℝ) (g : exists_renaming_subgroup),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → twisted_all_steps_in_complement Z Z' π → twisted_all_steps_in_complement (transformed_process g Z) (transformed_process g Z') π

def group_action_compatibility_approximation_framework : Prop := ∀ {σ : Type} (g g' : exists_renaming_subgroup) (Z : σ → integer_valued_function), transformed_process (g * g') Z = transformed_process g (transformed_process g' Z)

def monotonicity_of_real_entropy_bound : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π π' : ℝ), realizes_L Z z π →
    π ≤ π' → realizes_L Z z π'

def elementary_update_real_entropy_bound_approximation_framework_3 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (π : ℝ),
    realizes_L Z z π →
  ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ, realizes_L (elementary_row_equiv Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

def composition_of_relations_via_group_element : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_valued_function) (z : σ → ℝ) (π π' : ℝ),
  realizes_L Z z π → realizes_L Z' z π' → ∃ g : exists_renaming_subgroup, twisted_all_steps_in_complement (transformed_process g Z) Z' (π + π')

def all_entropy_properties_conjunction_approximation_framework_3 : Prop :=
  approximation_embedding_invariance ∧ approximation_componentwise ∧ approximation_group_action_invariance ∧ approximation_additivity_approximation_framework ∧ approximation_polynomial_compatibility_approximation_framework ∧ probability_tail_bound_approximation_framework ∧ perturbation_bound_approximation_framework ∧ existence_of_approximating_extension ∧
      independent_combination_bound ∧ equivariance_of_relation_under_group_action_approximation_framework ∧ group_action_compatibility_approximation_framework ∧
  renaming_approximation ∧ renaming_exists_local ∧ single_variable_separation_bound ∧ power_bound_approximation_framework ∧ existence_of_approximation_approximation_framework ∧ existence_with_independence ∧ additivity_of_entropy_bound_approximation_framework ∧ group_action_preserves_entropy_bound ∧ surjective_homomorphism_preserves_entropy_bound ∧
      elementary_update_preserves_entropy_bound ∧
  elementary_update_factorization_approximation_framework ∧ entropy_difference_bound_approximation_framework ∧ closeness_symmetric_approximation_framework ∧ additivity_of_partition_condition ∧ monotonicity_of_entropy_bound_approximation_framework ∧ embedding_preserves_entropy_bound ∧ monotonicity_of_real_entropy_bound ∧ elementary_update_real_entropy_bound_approximation_framework_3 ∧ composition_of_relations_via_group_element

end bounded_height_framework.E
