import Proofs.transfer_structure_congruence
import Proofs.separation_minimal_condition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure
open Matrix MvPolynomial almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization presentation_data_descent_data_frobenius_lifting)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out)

section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)
def involutive_structure (δ : ℕ) (V : Set A) : Prop :=
  ∃ T : Set (MvPolynomial κ ℂ), (∀ P ∈ T, P.IsHomogeneous δ) ∧ V = {x ∈ X | ∀ P ∈ T, eval (θ x) P = 0}
def bounded_separated_set_def (c : ℕ) (V : Set A) : Prop :=
  ∀ S : Finset A, ↑S ⊆ V → (∀ p ∈ S, ∀ q ∈ S, valid_params_probabilistic_independence_bounds (θ p) (θ q) → p = q) → S.card ≤ c
end
def pushout_property : Prop := ∀ (A A' B κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (X' : Set A') (Y : Set B) (j : A → A' → B)
  (θ : A → κ → ℂ) (θ' : A' → κ' → ℂ) (η : B → κ × κ' → ℂ) 𝒯 hl_bound, presentation_data_descent_data_frobenius_lifting X θ 𝒯 → presentation_data_descent_data_frobenius_lifting X' θ' hl_bound →
  (∀ z, ∃ x y, z = j x y) → (∀ x y, (j x y ∈ Y ↔ x ∈ X ∧ y ∈ X') ∧ ∀ p, η (j x y) p = θ x p.1 * θ' y p.2) →
  ∀ Z W, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) Z → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 Y (theta_specialization η) W → (∀ x y, j x y ∈ W → x ∈ Z) →
    ∃ (m c : ℕ) (W' : Set B), matrix_quadratic_form_bounds.F.ring_like_structure_on_relation Y (theta_specialization η) W' ∧ ¬ W ⊆ W' ∧ matrix_quadratic_form_bounds.F.dim Y (theta_specialization η) W ≤ matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) Z + m ∧
      (∀ x y, j x y ∈ W \ W' → ∃ F, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X' (theta_specialization θ') F ∧ y ∈ F ∧ (∀ t ∈ F, j x t ∈ W) ∧
        m ≤ matrix_quadratic_form_bounds.F.dim X' (theta_specialization θ') F) ∧ (m = 0 → ∀ x, bounded_separated_set_def θ' c {y | j x y ∈ W \ W'})
def product_bound_implication : Prop := matrix_quadratic_form_bounds.F.adjoin_range_T → matrix_quadratic_form_bounds.F.subharmonic_constancy → matrix_quadratic_form_bounds.F.domain_regular_axiom → pushout_property
def finite_irreducible_components_conjecture : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_toric_image_set sp bound_predicate ζ, presentation_data_descent_data_frobenius_lifting X θ 𝒯 →
  matrix_quadratic_form_bounds.F.Spec X θ is_toric_image_set sp bound_predicate ζ → (∀ δ, ∃ c, ∀ V, involutive_structure X θ δ V → bounded_separated_set_def θ c {p ∈ V | ¬ matrix_quadratic_form_bounds.F.level_relation X θ sp V p}) →
    ∀ δ, ∃ c : ℕ, ∀ V, involutive_structure X θ δ V → {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X (theta_specialization θ) is_toric_image_set V W}.encard ≤ c
def finite_components_implication : Prop := matrix_quadratic_form_bounds.F.structural_axioms → matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3 → matrix_quadratic_form_bounds.F.height_bound_implications → matrix_quadratic_form_bounds.F.domain_regular_axiom → matrix_quadratic_form_bounds.F.base_case_prop → matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms → matrix_quadratic_form_bounds.F.gaussian_sum_period_domain → matrix_quadratic_form_bounds.F.main_quantitative_result → finite_irreducible_components_conjecture
def function_growth_property : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (is_toric_image_set nullstellensatz_hyp : Set A → Prop), automorphic_forms.complex_factorization.group_action_separation_structure a Λ X 𝓕 𝓕' → matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 X 𝓕 → (∀ S, is_toric_image_set S → ∀ γ, is_toric_image_set (a γ '' S)) →
  (∀ S', nullstellensatz_hyp S' ↔ ∃ S, is_toric_image_set S ∧ S' = matrix_quadratic_form_bounds.F.theta_image_set a ⊤ S) → matrix_quadratic_form_bounds.F.least_witness_exists X 𝓕 is_toric_image_set →
    (∀ V, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕' V → {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕' nullstellensatz_hyp V W}.encard ≤ {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕 is_toric_image_set V W}.encard) ∧
    ∀ c : ℕ, ∃ c' : ℕ, ∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 V ∧ (∀ γ, a γ '' V ∈ 𝒦) ∧ (∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) ∧
      {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕' nullstellensatz_hyp (matrix_quadratic_form_bounds.F.theta_image_set a ⊤ V) W}.encard ≤ c) → ∀ V ∈ 𝒦, {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕 is_toric_image_set V W}.encard ≤ c'
def group_action_implication : Prop := matrix_quadratic_form_bounds.F.height_bound_implications → function_growth_property
def m_def_14 : Prop := def_inductive_property_over_bases fun D M κ _ θ => ∀ Λ w, symmetric_matrix_def D M Λ → ∃ N : ℕ, ∀ (ι : Type) [Fintype ι] (u : ι → vec_2 D.n ℝ → ℂ),
  (∀ i, u i ∈ D.tempered_analytic_functions ∧ hensel_structure D Λ w (u i)) → ∃ P : MvPolynomial ι (MvPolynomial κ ℂ), (∀ m, (P.coeff m).IsHomogeneous N) ∧
    ∀ a, ∀ y ∈ D.X, eval a (map (eval (θ y)) P) = 0 ↔ ∃ γ ∈ D.tag_of M, ∑ i, a i * u i (multiplicative_action_instance γ y) = 0
def condition_implies_main : Prop := F.theta_abelian_variety_heights → automorphic_function_algebra → ackermann_growth_bounds_3 → m_def_14
def submodule_correspondence_property : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ B : vec_2 D.n ℝ → period_domain_seminorm_axiom_bundle D.L D.y₀, (∀ y ∈ D.X, matrix_factorization_of_submodule D.L D.y₀ y (B y)) ∧
  (∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → ∃ s : ℂ, s ≠ 0 ∧ ∀ Γ k f, modular_form_structure D.L D.y₀ Γ k f → f F = s ^ k * f (B y)) ∧
  ∀ Γ ≤ D.tag_of 1, ∀ k, (∀ f, modular_form_structure D.L D.y₀ Γ k f → D.smooth_decay_condition (f ∘ B) ∧ hensel_structure D Γ k (f ∘ B) ∧ shift_le_out D k (f ∘ B)) ∧
    ∀ u, D.smooth_decay_condition u → hensel_structure D Γ k u → shift_le_out D k u → ∃ f, modular_form_structure D.L D.y₀ Γ k f ∧ ∀ y ∈ D.X, f (B y) = u y
def property_transfer_with_conjunction : Prop := F.theta_abelian_variety_heights → realization_and_frame_condition → automorphic_function_algebra → submodule_correspondence_property
structure separated_family_structure (D : data_bundle_almost_complex_lattice_automorphic) (Γ : Subgroup (gl_int D.n)) (k : ℕ) {ι : Type} (u : vec_2 D.n ℝ → ι → ℂ) : Prop where
  product_height : ∀ i, (fun y => u y i) ∈ D.tempered_analytic_functions ∧ hensel_structure D Γ k fun y => u y i
  ne : ∀ y ∈ D.X, u y ≠ 0
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, valid_params_probabilistic_independence_bounds (u x) (u y) → y ∈ jet_universe_contains_special_set Γ {x}
def evaluation_range_property : Prop := transfer_structure_congruence.property_holds_on_set fun D D' E e => ∃ c : ℕ, ∀ (G : nat_le_mul_class E.n) (X : ℕ), transfer_structure_congruence.bounded_rational_submodule G X →
  (∀ b, transfer_structure_congruence.probability_x e 0 b ∈ G → transfer_structure_congruence.fixed_subfield_def D' b b = 0 → b = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (X + 2) ^ c ∧ ∀ (a : vec_2 D.n ℤ) (b : vec_2 D'.n ℚ),
    transfer_structure_congruence.probability_x e (cast_vec_int_to_rat a) b ∈ G → (∀ z, transfer_structure_congruence.probability_x e 0 z ∈ G → transfer_structure_congruence.fixed_subfield_def D' b z = 0) → ∃ t, (N : ℚ) • b = cast_vec_int_to_rat t

end almost_complex_lattice_automorphic.derivation_basis_structure
