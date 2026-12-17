import Proofs.bounded_system_complexity
import Proofs.cartan_subalgebra_variety

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure MvPolynomial
open fast_growing_bounds_algebraic (growth_param_conditions A fast_growing_structure iterate_99)
open good_triples_height (parametric_algebraic_dependence)
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix)
open matrix_quadratic_form_bounds.F (theta_specialization)

section
variable {g r j : ℕ} {B : augmented_filter_structure g} {B' : augmented_filter_structure (g * j)} (e : Fin j × Fin B.D.n ≃ Fin B'.D.n) (M : ℕ)
def reindex_family_via_equiv_structure_transfer_via_reindexing (p : Fin j → B.P r) : B'.P (r * j) := (theta_series_lie_algebra.lie_ideal_dimension_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing j fun i => (p i).1, fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e fun i => (p i).2)
def bounded_of_succ (W : Set (B'.P (r * j))) : Set (Fin j → B.P r) := {q | ∃ p, (∀ i, p i ∈ B.X r ∧ q i ∈ jet_universe_contains_special_set M {p i}) ∧ reindex_family_via_equiv_structure_transfer_via_reindexing e p ∈ W}
def is_special_set_diophantine_approximation_bounds_8 (Z : Set (Fin j → B.P r)) : Prop := ∃ l p, good_sequence_properties l (reindex_family_via_equiv_structure_transfer_via_reindexing e p) ∧ shifted_set l (reindex_family_via_equiv_structure_transfer_via_reindexing e p) ⊆ Set.range (reindex_family_via_equiv_structure_transfer_via_reindexing e) ∧ Z = bounded_of_succ e M (shifted_set l (reindex_family_via_equiv_structure_transfer_via_reindexing e p))
def neighborhood_of_lifted_point (p : Fin j → B.P r) : Set (Fin j → B.P r) := bounded_of_succ e M (shifted_set (combined_lie_algebra ⊥ (reindex_family_via_equiv_structure_transfer_via_reindexing e p)) (reindex_family_via_equiv_structure_transfer_via_reindexing e p))
end
def minimal_model_scheme (Q : ∀ (g r j : ℕ) (B : augmented_filter_structure g) (B' : augmented_filter_structure (g * j)), (Fin j × Fin B.D.n ≃ Fin B'.D.n) → Prop) : Prop :=
  ∀ g r j B B' e, fast_growing_bounds_algebraic.U.product_dimension_structure e → Q g r j B B' e
structure lifting_condition_integrality_embedding_bounded {g : ℕ} (B : augmented_filter_structure g) (r M : ℕ) {κ : Type} [Fintype κ] (θ : vec_2 B.D.n ℝ → κ → ℂ) : Prop where
  tag_of : 0 < M ∧ 3 ∣ M ∧ (∃ c 𝒯, theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c 𝒯) ∧ ∃ 𝒯, B.D.Base M θ 𝒯
  mod : ∃ 𝒯, matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting (B.X r) (slice_by_index (theta_series_lie_algebra.co M) θ) 𝒯
  sep : ∀ x ∈ B.X r, ∀ z ∈ B.X r, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (slice_by_index (theta_series_lie_algebra.co M) θ x) (slice_by_index (theta_series_lie_algebra.co M) θ z) ↔ z ∈ jet_universe_contains_special_set M {x}
  alg : ∀ (l : B.L r) x, compatible_tau_lie l x → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (jet_universe_contains_special_set M (shifted_set l x)) ∧
    matrix_quadratic_form_bounds.F.dim (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (jet_universe_contains_special_set M (shifted_set l x)) = product_height l x
def good_params_divisible_by_three_diophantine_approximation_bounds_8 : Prop := ∀ g, matrix_quadratic_form_bounds.chain_threshold_structure fun M => 3 ∣ M → ∀ r (B : augmented_filter_structure g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → lifting_condition_integrality_embedding_bounded B r M θ
def good_params_for_seven_diophantine_approximation_bounds_8 : Prop := ∀ g M, good_triples_height.OpSubgroupStructure 7 g M → ∀ r (B : augmented_filter_structure g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → lifting_condition_integrality_embedding_bounded B r M θ
def product_structure_property : Prop := minimal_model_scheme fun g r j B B' e => Function.Injective (reindex_family_via_equiv_structure_transfer_via_reindexing (r := r) e) ∧ (∀ p, reindex_family_via_equiv_structure_transfer_via_reindexing e p ∈ B'.X (r * j) ↔ ∀ i, p i ∈ B.X r) ∧
  (∃ k, ∀ z, good_sequence_properties k z ↔ z ∈ B'.X (r * j) ∧ z ∈ Set.range (reindex_family_via_equiv_structure_transfer_via_reindexing (r := r) e)) ∧
  (∀ l (p : Fin j → B.P r) i, compatible_tau_lie l (reindex_family_via_equiv_structure_transfer_via_reindexing e p) → ∃ k, compatible_tau_lie k (p i) ∧ shifted_set k (p i) = {z | reindex_family_via_equiv_structure_transfer_via_reindexing e (Function.update p i z) ∈ shifted_set l (reindex_family_via_equiv_structure_transfer_via_reindexing e p)}) ∧
  ∀ (l : B.L r) x (p : Fin j → B.P r), compatible_tau_lie l x → (∀ i, p i ∈ shifted_set l x) →
    product_height (combined_lie_algebra ⊥ (reindex_family_via_equiv_structure_transfer_via_reindexing e p)) (reindex_family_via_equiv_structure_transfer_via_reindexing e p) ≤ (g + r) ^ 2 + B.E.n + ∑ i, product_height (l ⊓ combined_lie_algebra ⊥ (p i)) (p i)
def product_variety_transfer_property : Prop := minimal_model_scheme fun _ r j B B' e => ∀ M M' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : _ → κ → ℂ) (θ' : _ → κ' → ℂ), M ∣ M' →
  lifting_condition_integrality_embedding_bounded B r M θ → lifting_condition_integrality_embedding_bounded B' (r * j) M' θ' → let X := Set.univ.pi fun _ : Fin j => B.X r
  let Θ := fun (p : Fin j → B.P r) (c : Fin j → _) => ∏ i, slice_by_index (theta_series_lie_algebra.co M) θ (p i) (c i)
  (∀ Z, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization Θ) Z → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B'.X _) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M') θ')) (jet_universe_contains_special_set M' (reindex_family_via_equiv_structure_transfer_via_reindexing e '' Z))) ∧
  ∀ W ⊆ jet_universe_contains_special_set M' (reindex_family_via_equiv_structure_transfer_via_reindexing e '' X), matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B'.X _) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M') θ')) W → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization Θ) (bounded_of_succ e M W) ∧
    matrix_quadratic_form_bounds.F.dim X (theta_specialization Θ) (bounded_of_succ e M W) = matrix_quadratic_form_bounds.F.dim (B'.X _) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M') θ')) W
def product_schmidt_property : Prop := minimal_model_scheme fun g r j B B' e => ∀ M M' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : _ → κ → ℂ) (θ' : _ → κ' → ℂ), M ∣ M' →
  lifting_condition_integrality_embedding_bounded B r M θ → lifting_condition_integrality_embedding_bounded B' (r * j) M' θ' → product_dimension_structure (B.X r) (slice_by_index (theta_series_lie_algebra.co M) θ) (is_toric_image_set M ⊥) (exists_bounded_solution_with_divisibility M ⊥) j ((g + r) ^ 2 + B.E.n) (is_special_set_diophantine_approximation_bounds_8 e M) (neighborhood_of_lifted_point e M) ∧
  ∀ Z W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (Set.univ.pi fun _ => B.X r) (theta_specialization fun p (c : Fin j → _) => ∏ i, slice_by_index (theta_series_lie_algebra.co M) θ (p i) (c i)) Z →
    matrix_quadratic_form_bounds.F.is_maximal_irreducible_in (Set.univ.pi fun _ => B.X r) (theta_specialization fun p (c : Fin j → _) => ∏ i, slice_by_index (theta_series_lie_algebra.co M) θ (p i) (c i)) (is_special_set_diophantine_approximation_bounds_8 e M) Z W →
      ∃ W', matrix_quadratic_form_bounds.F.is_maximal_irreducible_in (B'.X _) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M') θ')) (is_toric_image_set M' ⊥) (jet_universe_contains_special_set M' (reindex_family_via_equiv_structure_transfer_via_reindexing e '' Z)) W' ∧ W = bounded_of_succ e M W'
def main_hypothesis_chain_diophantine_approximation_bounds_8 : Prop := local_contractibility → dimension_and_lattice_properties → product_structure_property → product_variety_transfer_property → product_schmidt_property
def monotone_bound_existence_diophantine_approximation_bounds_8_2 (S : zeta_measure_structure) : Prop := ∀ g r M (B : augmented_filter_structure g), lifting_condition_integrality_embedding_bounded B r M ((S.C B.D).θ M) →
  ∃ c, Monotone c ∧ fiber_bound_from_delta (B.X r) (slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M)) (is_toric_image_set M ⊥) c
def main_implication_diophantine_approximation_bounds_8 : Prop := good_params_divisible_by_three_diophantine_approximation_bounds_8 → product_schmidt_property → degree_growth_transfer → iterate_covering_property → ∀ S, property_finiteness S → monotone_bound_existence_diophantine_approximation_bounds_8_2 S

def parametric_scheme (Q : ∀ (n : ℕ) (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ) (g r : ℕ) (B : augmented_filter_structure g) (𝔲 : theta_series_lie_algebra.Sub r) (_ : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) (_M : ℕ) (κ : Type) [Fintype κ],
    (B.P r → κ → ℂ) → Subgroup (gl_int n) → Prop) : Prop :=
  universal_tuple_predicate fun n D μ₀ g r B 𝔲 e => ∀ M (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) Γ, lifting_condition_integrality_embedding_bounded B r M θ → e.arithmetic_group_condition_automorphic_transfer_framework M Γ → Q n D μ₀ g r B 𝔲 e M _ (slice_by_index (theta_series_lie_algebra.co M) θ) Γ
def iterative_bound_property_diophantine_approximation_bounds_8 : Prop := parametric_scheme fun _ D μ₀ _ r B _ e M κ _ Θ Γ => ∀ b (c c' : ℕ → ℕ), growth_param_conditions b → Fintype.card κ ≤ b → Monotone c → Monotone c' →
  (∀ x, x ≤ c x) → pair_correlation_complexity e Θ M Γ c → fiber_bound_from_delta (B.X r) Θ (is_toric_image_set M ⊥) c' → bounded_finiteness_of_irreducible_components D μ₀ Γ fun δ => c (A 1 (c' (c δ) + b))
def simple_monotone_existence : Prop := parametric_scheme fun _ _ _ _ _ _ _ e M _ _ Θ Γ => ∃ c, Monotone c ∧ pair_correlation_complexity e Θ M Γ c
def evaluation_agreement_submodule : Prop := divisibility_base_property → embedding_existence_automorphic_transfer_framework → ring_structure_axiom → good_params_divisible_by_three_diophantine_approximation_bounds_8 → iterative_bound_property_diophantine_approximation_bounds_8 → refined_iterate_covering → simple_monotone_existence → ∀ S, monotone_bound_existence_diophantine_approximation_bounds_8_2 S → existence_of_some_bound
def ackermann_bound_implication : Prop := good_params_for_seven_diophantine_approximation_bounds_8 → iterative_bound_property_diophantine_approximation_bounds_8 → refined_iterate_covering → theta_series_lie_algebra.lie_ideal_dimension_bounds.level9_witness_bound → ∀ F, fast_growing_structure F → (∀ R, growth_param_conditions R → F R ≤ ack 10 R) → linear_independence_existence_diophantine_approximation_bounds_8 F → factorial_divisibility_condition F → zero_dimension_growth_condition F → ackermann_bound_with_non_degeneracy_diophantine_approximation_bounds_8
end diophantine_approximation_bounds_7
