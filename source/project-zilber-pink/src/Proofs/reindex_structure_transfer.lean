import Proofs.bounded_resolution

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.U
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix MvPolynomial
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix)
open good_triples_height (parametric_algebraic_dependence)
open matrix_quadratic_form_bounds.F (theta_specialization)

section
variable {D E : data_bundle_almost_complex_lattice_automorphic} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n) {κ : Type}
def reindex_family_via_equiv_structure_transfer_via_reindexing {R : Type} (p : Fin j → vec_2 D.n R) : vec_2 E.n R := fun k => p (e.symm k).1 (e.symm k).2
def product_dimension_structure : Prop := (∀ (R : Type) [CommRing R] x y, ad E.L R (reindex_family_via_equiv_structure_transfer_via_reindexing e x) *ᵥ reindex_family_via_equiv_structure_transfer_via_reindexing e y = reindex_family_via_equiv_structure_transfer_via_reindexing e fun i => ad D.L R (x i) *ᵥ y i) ∧
  (∀ p, reindex_family_via_equiv_structure_transfer_via_reindexing e p ∈ E.X ↔ ∀ i, p i ∈ D.X) ∧ E.y₀ = reindex_family_via_equiv_structure_transfer_via_reindexing e fun _ => D.y₀
def reindexed_product_function (θ : vec_2 D.n ℝ → κ → ℂ) (z : vec_2 E.n ℝ) (c : Fin j → κ) : ℂ := ∏ i, θ (fun a => z (e (i, a))) (c i)
variable (D) (θ : vec_2 D.n ℝ → κ → ℂ)
abbrev vector_weight_support (W : Set (vec_2 D.n ℝ)) : Prop := matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (theta_specialization θ) W
abbrev good_dim (W : Set (vec_2 D.n ℝ)) : ℕ := matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) W
abbrev relation_monotone_zero_level (W : Set (vec_2 D.n ℝ)) : ℤ := matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 D.X (theta_specialization θ) D.is_toric_image_set W
def nonvanishing_polynomial_condition_subvariety_transcendence_framework (d : ℕ) (V : Set (vec_2 D.n ℝ)) : Prop := ∃ Θ : MvPolynomial κ ℂ, complex_structure_matrix Set.univ d Θ ∧
  (∃ y ∈ V, eval (θ y) Θ ≠ 0) ∧ ∀ W, vector_weight_support D θ W → W ⊆ V → relation_monotone_zero_level D θ W < relation_monotone_zero_level D θ V → ∀ y ∈ W, eval (θ y) Θ = 0
def degree_bound_function_property (f : ℕ → ℕ) : Prop := ∀ d V, vector_weight_support D θ V → parametric_algebraic_dependence θ (good_dim D θ V) d V → nonvanishing_polynomial_condition_subvariety_transcendence_framework D θ (f d) V
end
def has_rational_scaling : Set ℂ := Set.range (Rat.cast : ℚ → ℂ)
def filter_mul_step (n d : ℕ) : ℕ := n * (d + 1) ^ (n + 1)
def uniformly_for_all_pairs (P : ∀ (D E : data_bundle_almost_complex_lattice_automorphic) (j : ℕ) (_ : Fin j × Fin D.n ≃ Fin E.n) (_ : D.galois_descent_data_approximation_admissibility), Prop) : Prop :=
  ∀ D E j e C, product_dimension_structure e → P D E j e C

def matrix_transform_vanishing : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) j, ∃ (E : data_bundle_almost_complex_lattice_automorphic) (e : Fin j × Fin D.n ≃ Fin E.n), product_dimension_structure e ∧ ∀ R, bounded_integral_element_bounded_integrality D R → j ≤ R → bounded_integral_element_bounded_integrality E (R * R)
def transfer_structural_properties : Prop := uniformly_for_all_pairs fun D E _ e C => (∃ 𝒯, matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting E.X (reindexed_product_function e (C.θ 3)) 𝒯) ∧ matrix_quadratic_form_bounds.F.homogeneous_span_condition (reindexed_product_function e (C.θ 3)) matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C E.X ∧
  (∀ W, transfer_structure_congruence.compatible_subring_structure E 3 W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X (theta_specialization (reindexed_product_function e (C.θ 3))) W) ∧
  ∀ p q, reindex_family_via_equiv_structure_transfer_via_reindexing e q ∈ jet_universe_contains_special_set (E.tag_of 3) {reindex_family_via_equiv_structure_transfer_via_reindexing e p} ↔ ∀ i, q i ∈ jet_universe_contains_special_set (D.tag_of 3) {p i}
def ultrafilter_limit_structure_probabilistic_independence_bounds_3 : Prop := uniformly_for_all_pairs fun D E j e _ => ∀ U y₀ (p : Fin j → vec_2 D.n ℝ), D.compatible_tau_lie U y₀ → (∀ i, p i ∈ D.shifted_set U y₀) →
  E.sd (reindex_family_via_equiv_structure_transfer_via_reindexing e p) ≤ D.n + ∑ i, Module.finrank ℂ ↥(D.slice U (p i) ⊓ D.slice (D.minimal_sub_object (p i)) (p i))
def lub_bound_property : Prop := uniformly_for_all_pairs fun D E j e C => ∀ V (p : Fin j → vec_2 D.n ℝ) (k : ℕ), vector_weight_support D (C.θ 3) V → (∀ i, p i ∈ V) →
  (∀ U y, D.compatible_tau_lie U y → V ⊆ jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y) → k ≤ D.product_height U y) →
  (∀ q : Fin j → vec_2 D.n ℝ, (∀ i, q i ∈ V) → reindex_family_via_equiv_structure_transfer_via_reindexing e q ∈ E.neighborhood_set_construction (reindex_family_via_equiv_structure_transfer_via_reindexing e p)) → j * k ≤ E.sd (reindex_family_via_equiv_structure_transfer_via_reindexing e p)
def adjoin_closure_property : Prop := uniformly_for_all_pairs fun D E j e C => ∀ (W : Fin j → Set (vec_2 D.n ℝ)) (K : Subfield ℂ), Countable K → IsAlgClosed K →
  (∀ i, vector_weight_support D (C.θ 3) (W i)) → ∃ p : Fin j → vec_2 D.n ℝ, (∀ i, p i ∈ W i ∧ W i ⊆ matrix_quadratic_form_bounds.F.unit_avoidance_subset D.X (C.θ 3) K (p i)) ∧
    (∀ q : Fin j → vec_2 D.n ℝ, (∀ i, q i ∈ W i) → reindex_family_via_equiv_structure_transfer_via_reindexing e q ∈ matrix_quadratic_form_bounds.F.unit_avoidance_subset E.X (reindexed_product_function e (C.θ 3)) K (reindex_family_via_equiv_structure_transfer_via_reindexing e p)) ∧
    ∑ i, good_dim D (C.θ 3) (W i) ≤ good_dim E (reindexed_product_function e (C.θ 3)) (matrix_quadratic_form_bounds.F.unit_avoidance_subset E.X (reindexed_product_function e (C.θ 3)) K (reindex_family_via_equiv_structure_transfer_via_reindexing e p))
def auxiliary_system_transfer : Prop := ∀ (κ : Type) [Fintype κ] v d j R, growth_param_conditions R → Fintype.card κ ≤ R → d ≤ R → j ≤ R →
  ∀ c : Fin (filter_mul_step (Fintype.card κ) d + j * v + 2) → Fin j → κ, ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ complex_structure_matrix has_rational_scaling (A 1 R) P ∧
    ∀ (B : Type) (X : Set B) (θ : B → κ → ℂ) 𝒯 V, matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X θ 𝒯 → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) V → matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) V = v →
      parametric_algebraic_dependence θ v d V → ∀ p : Fin j → B, (∀ i, p i ∈ V) → eval (fun l => ∏ i, θ (p i) (c l i)) P = 0
def degree_growth_transfer : Prop := uniformly_for_all_pairs fun D E j e C => ∀ μ R V Z, growth_param_conditions R → C.r 3 ^ j ≤ R → μ + D.n < j → vector_weight_support D (C.θ 3) V →
  matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X (theta_specialization (reindexed_product_function e (C.θ 3))) Z → (∀ q : Fin j → vec_2 D.n ℝ, (∀ i, q i ∈ V) → reindex_family_via_equiv_structure_transfer_via_reindexing e q ∈ Z) →
  (∀ W ⊆ Z, vector_weight_support E (reindexed_product_function e (C.θ 3)) W → good_dim E (reindexed_product_function e (C.θ 3)) W ≤ μ + j * good_dim D (C.θ 3) V) →
  bounded_multiplicity_condition_fast_growing_bounds_algebraic E (reindexed_product_function e (C.θ 3)) Set.univ R Z → nonvanishing_polynomial_condition_subvariety_transcendence_framework D (C.θ 3) (A 1 R) V
def iterate_covering_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) b f, growth_param_conditions b → C.r 3 ≤ b → parametric_algebraic_dependence (C.θ 3) (good_dim D (C.θ 3) D.X) b D.X → Monotone f →
  (∀ x, A 1 x ≤ f x) → degree_bound_function_property D (C.θ 3) f → ∀ δ V, definable_set_via_polynomials D.X (C.θ 3) Set.univ δ V →
    bounded_multiplicity_condition_fast_growing_bounds_algebraic D (C.θ 3) Set.univ (f^[3 * b + 9] (δ + b) : ℕ) V
def refined_iterate_covering : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) b (c : ℕ → ℕ), growth_param_conditions b → D.n ≤ b → C.r 3 ≤ b → (∃ k ≤ b, galois_descent_framework.cartan_matrix_condition 3 k (C.θ 3)) → Monotone c →
  (∀ δ V, definable_set_via_polynomials D.X (C.θ 3) Set.univ δ V → bounded_multiplicity_condition_fast_growing_bounds_algebraic D (C.θ 3) Set.univ (c δ) V) → ∀ J ∈ special_mu_set D.L, D.y₀ ∈ affine_set D.L J →
  ∀ Γ, witt_eval2_map_commute D.L J Γ b → bounded_finiteness_of_irreducible_components D.L J Γ fun δ => A 1 (c (A 1 (δ + b)) + b)
def divisibility_height_existence : Prop := main_subgroup_property → ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility), ∃ f, Monotone f ∧ (∀ x, A 1 x ≤ f x) ∧ degree_bound_function_property D (C.θ 3) f
def main_implication_chain_main_growth_implication_chain : Prop := matrix_transform_vanishing → transfer_structural_properties → auxiliary_system_transfer → degree_growth_transfer → divisibility_height_existence
def axiom_main_conclusion : Prop := divisibility_height_existence → iterate_covering_property → refined_iterate_covering → main_subgroup_property → existence_of_some_bound
def bounded_growth_from_structure_main_growth_implication_chain : Prop := ∀ F S, base_change_data F S → ∀ D R, bounded_integral_element_bounded_integrality D R → degree_bound_function_property D ((S.C D).θ 3) fun d => iterate_99 F (d + R)
def full_implication_to_growth_bound : Prop := matrix_transform_vanishing → transfer_structural_properties → auxiliary_system_transfer → degree_growth_transfer → trivial_spectrum → main_estimate_fast_growing_bounds_algebraic → bounded_growth_from_structure_main_growth_implication_chain
def goal_g : Prop := bounded_growth_from_structure_main_growth_implication_chain → iterate_covering_property → refined_iterate_covering → ∀ F S, base_change_data F S → uniform_bounded_finiteness

end fast_growing_bounds_algebraic.U
