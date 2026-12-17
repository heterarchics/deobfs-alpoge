import Proofs.homogeneous_variety_dim
import Proofs.subspace_codim_action
import Proofs.minimal_variety_hull

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure
open matrix_quadratic_form_bounds.F (theta_specialization presentation_data_descent_data_frobenius_lifting)

abbrev ultraproduct_valuation_hierarchy {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (Z W : Set A) : Prop := Maximal (fun Y => matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y ∧ Y ⊆ Z) W
def cocycle_vanishing : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_toric_image_set sp bound_predicate ζ, presentation_data_descent_data_frobenius_lifting X θ 𝒯 →
  matrix_quadratic_form_bounds.F.Spec X θ is_toric_image_set sp bound_predicate ζ → (∀ δ, ∃ c, ∀ V, involutive_structure X θ δ V → bounded_separated_set_def θ c {p ∈ V | ¬ matrix_quadratic_form_bounds.F.level_relation X θ sp V p}) →
    ∀ δ, ∃ N, ∀ V, involutive_structure X θ δ V → ∀ W, matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X (theta_specialization θ) is_toric_image_set V W → ∃ Z, involutive_structure X θ N Z ∧ ultraproduct_valuation_hierarchy X (theta_specialization θ) Z W
def cocycle_vanishing_hypotheses : Prop := p_adic_data_structure → cocycle_vanishing
def group_action_zero_set_transfer : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (is_toric_image_set nullstellensatz_hyp : Set A → Prop), automorphic_forms.complex_factorization.group_action_separation_structure a Λ X 𝓕 𝓕' → matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 X 𝓕 → (∀ S, is_toric_image_set S → ∀ γ, is_toric_image_set (a γ '' S)) →
  (∀ S', nullstellensatz_hyp S' ↔ ∃ S, is_toric_image_set S ∧ S' = matrix_quadratic_form_bounds.F.theta_image_set a ⊤ S) → matrix_quadratic_form_bounds.F.least_witness_exists X 𝓕 is_toric_image_set →
    (∀ V W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕' V → matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕' nullstellensatz_hyp V W → ∃ Y, matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕 is_toric_image_set V Y ∧ matrix_quadratic_form_bounds.F.theta_image_set a ⊤ Y = W) ∧
    (∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 V ∧ (∀ γ, a γ '' V ∈ 𝒦) ∧ ∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) → ∀ V ∈ 𝒦, ∀ W,
      matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕 is_toric_image_set V W → ∃ V' ∈ 𝒦, matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕' nullstellensatz_hyp (matrix_quadratic_form_bounds.F.theta_image_set a ⊤ V') (matrix_quadratic_form_bounds.F.theta_image_set a ⊤ W)) ∧
    (∀ Z W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕' Z → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → ultraproduct_valuation_hierarchy X 𝓕' Z (matrix_quadratic_form_bounds.F.theta_image_set a ⊤ W) → ultraproduct_valuation_hierarchy X 𝓕 Z W) ∧
    ∀ Z W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 Z → ultraproduct_valuation_hierarchy X 𝓕 Z W →
      ∃ s : Set (G ⧸ Λ), ultraproduct_valuation_hierarchy X 𝓕' (matrix_quadratic_form_bounds.F.theta_image_set a ⊤ (Z ∩ ⋂ q ∈ s, a q.out '' Z)) (matrix_quadratic_form_bounds.F.theta_image_set a ⊤ W)
def height_submodule_implies_group_action_transfer : Prop := matrix_quadratic_form_bounds.F.height_bound_implications → group_action_zero_set_transfer
def bounded_intersection_zero_set : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) 𝒯, galois_scheme_definitions D.L D.y₀ Γ → D.Base 3 θ 𝒯 →
  ∀ (N : ℕ) (ι : Type) [Finite ι] (γ : ι → Γ) (s : Set ι), ∃ C, ∀ Z, involutive_structure D.X θ N Z →
    bounded_degree_cut D.L D.y₀ Γ C (jet_universe_contains_special_set Γ (Z ∩ ⋂ q ∈ s, multiplicative_action_instance (γ q).1 '' Z))
def good_structure_implies_bounded_intersection_zero_set : Prop := p_adic_data_structure → submodule_correspondence_property → bounded_intersection_zero_set

end almost_complex_lattice_automorphic.derivation_basis_structure
