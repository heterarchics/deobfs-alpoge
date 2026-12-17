import Proofs.sato_tate_height_bound
import Proofs.specialization_degree_framework

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open Matrix Complex almost_complex_lattice_automorphic Filter Topology Metric MvPolynomial augmented_filter_structure
open matrix_quadratic_form_bounds (triplet_structure valid_params_probabilistic_independence_bounds is_algebraically_dependent matrix_eq_entrywise)
open matrix_quadratic_form_bounds.F (theta_specialization homogeneous_poly_eval_set_irreducible_component_dimension_3 algebraic_closure_Q_in_C)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace augmented_filter_structure
variable {g r : ℕ} {B : augmented_filter_structure g}
def map_submodule_by_linear (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)) (δ : gl_int B.D.n) (x : B.P r) : B.P r := (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 x.1, multiplicative_action_instance δ x.2)
def to_lex_ordering (x : B.P r) : theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n → ℂ := Sum.elim (theta_series_lie_algebra.eval_grid_pair x.1) (B.D.co B.D.y₀ x.2)
def tangent_space_def (W : Set (B.P r)) (x : B.P r) : Submodule ℂ (theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n → ℂ) := Submodule.span ℂ
  {Δ | ∃ β : ℂ → B.P r, β 0 = x ∧ (∀ᶠ t in 𝓝 0, β t ∈ W) ∧ HasDerivAt (fun t => to_lex_ordering (β t)) Δ 0}
def approximable_by_witness (P : gl_int B.E.n) (a : B.D.cone_data_approximation_admissibility) (c : ℝ) (x : B.P r) : Prop := theta_series_lie_algebra.bounded_element_condition c x.1 ∧ x.2 ∈ a.set ∧ B.E.approximable_by_witness P c (B.shifted_value x)
def up (B : augmented_filter_structure g) {E' : data_bundle_almost_complex_lattice_automorphic} {e' : Fin B.transfer_structure_transfer_structure_and_integral_closure.n ⊕ Fin B.E.n ≃ Fin E'.n} (h : transfer_structure_congruence.is_product_embedding e') : augmented_filter_structure g := ⟨B.E, B.transfer_structure_transfer_structure_and_integral_closure, E', B.ρ, B.π, e', B.pi_single_one_degree_bound, h⟩
def bounded_by_s_class (l : B.L r) (h_lie_subalgebra : matrix_quadratic_form_bounds.Lie (g + r)) (t : vec_2 B.E.n ℤ) (x : B.P r) (x' : triplet_structure (g + r) × vec_2 B.E.n ℝ) : Prop :=
  compatible_tau_lie l x ∧ x'.1 ∈ theta_series_lie_algebra.shifted_set l.1 x.1 ∧ theta_series_lie_algebra.good_sequence_properties h_lie_subalgebra x'.1 ∧ x'.2 ∈ B.E.shifted_set l.2 (B.shifted_value x) ∧ transfer_structure_congruence.root_data_structure B.E l.2 t x'.2
end augmented_filter_structure
def main_conclusion_scheme (Q : ∀ (g _r : ℕ), augmented_filter_structure g → Prop) : Prop := ∀ g r B, Q g r B

def existence_of_structure_for_D : Prop := ∀ g (D : data_bundle_almost_complex_lattice_automorphic), ∃ B : augmented_filter_structure g, B.D = D
def submodule_correspondence_property : Prop := transfer_structure_congruence.uniform_existence fun g D ρ π => (∀ U, D.Sub U → ∃ 𝔥 : matrix_quadratic_form_bounds.Lie g, matrix_quadratic_form_bounds.anti_commuting_with_J 𝔥 ∧ U = 𝔥.toSubmodule.comap ρ) ∧
  ∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g, D.minimal_sub_object (π τ) = (matrix_quadratic_form_bounds.minimal_sub_object τ).toSubmodule.comap ρ ∧ ∀ 𝔥 : matrix_quadratic_form_bounds.Lie g, matrix_quadratic_form_bounds.anti_commuting_with_J 𝔥 →
    (matrix_quadratic_form_bounds.compatible_tau_lie 𝔥 τ ↔ D.compatible_tau_lie (𝔥.toSubmodule.comap ρ) (π τ)) ∧ π '' matrix_quadratic_form_bounds.shifted_set 𝔥 τ = D.shifted_set (𝔥.toSubmodule.comap ρ) (π τ) ∧
      matrix_quadratic_form_bounds.product_height 𝔥 τ = D.product_height (𝔥.toSubmodule.comap ρ) (π τ)
def local_contractibility : Prop := main_conclusion_scheme fun g r B => (∀ γ, theta_series_lie_algebra.fixes_low_vectors γ → ∀ δ ∈ B.D.tag_of 3, ∃ η, almost_complex_lattice_automorphic.preserves_structure B.E.L B.E.y₀ η ∧
    (matrix_quadratic_form_bounds.approx_mod_integer 3 (theta_series_lie_algebra.submatrix_top_left_sum_type γ.1) 1 ∨ matrix_quadratic_form_bounds.approx_mod_integer 3 (theta_series_lie_algebra.submatrix_top_left_sum_type γ.1) (-1) → η ∈ B.E.tag_of 3) ∧
    (∀ x ∈ B.X r, map_submodule_by_linear γ δ x ∈ B.X r ∧ B.shifted_value (map_submodule_by_linear γ δ x) = multiplicative_action_instance η (B.shifted_value x)) ∧ ∀ l : B.L r, ∃ l' : B.L r, matrix_quadratic_form_bounds.compatible_data (matrix_quadratic_form_bounds.omega_is_good γ.1) l.1 l'.1 ∧
      l'.2 = l.2.map (int_vec_to_rat η).mulVecLin ∧ (∀ N, spectral_gap_data l N → spectral_gap_data l' N) ∧ ∀ x, compatible_tau_lie l x → compatible_tau_lie l' (map_submodule_by_linear γ δ x) ∧
        (good_sequence_properties l x → good_sequence_properties l' (map_submodule_by_linear γ δ x)) ∧ map_submodule_by_linear γ δ '' shifted_set l x = shifted_set l' (map_submodule_by_linear γ δ x) ∧ product_height l' (map_submodule_by_linear γ δ x) = product_height l x ∧
        ∀ 𝔲, l = combined_lie_algebra 𝔲 x → l' = combined_lie_algebra 𝔲 (map_submodule_by_linear γ δ x)) ∧
  ∀ η ∈ B.E.tag_of 3, ∃ γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r), theta_series_lie_algebra.fixes_low_vectors γ ∧ ∃ δ ∈ B.D.tag_of 3, ∀ x ∈ B.X r, B.shifted_value (map_submodule_by_linear γ δ x) = multiplicative_action_instance η (B.shifted_value x)
def finite_covering_property_automorphic_transfer_framework : Prop := main_conclusion_scheme fun _ r B => ∃ (c : ℝ) (F : Set (gl_int B.E.n × B.D.cone_data_approximation_admissibility)), 0 < c ∧ F.Finite ∧
  ∀ x ∈ B.X r, ∃ γ, theta_series_lie_algebra.fixes_low_vectors γ ∧ ∃ δ ∈ B.D.tag_of 3, ∃ p ∈ F, approximable_by_witness p.1 p.2 c (map_submodule_by_linear γ δ x)
def def_zariski_dense_subset : Prop := inductive_property_with_base_transfer fun _ r _ _ B _ _ θ => ∀ W, transfer_structure_congruence.compatible_subring_structure B.E 3 W → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (theta_specialization θ) {x ∈ B.X r | B.shifted_value x ∈ W}
def algebraic_point_property (S : zeta_measure_structure) : Prop := inductive_hypothesis_for_structure S fun _ r _ _ B _ _ θ => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ x ∈ B.X r,
  (∃ x', matrix_quadratic_form_bounds.F.filtered_module_data (B.X r) θ σ x x') ∧ ∀ x', matrix_quadratic_form_bounds.F.filtered_module_data (B.X r) θ σ x x' → ∃ u, (S.C B.E).is_Galois_equivariant_pair σ (B.shifted_value x) (B.shifted_value x') u

def dimension_and_lattice_properties : Prop := main_conclusion_scheme fun g r B => (∀ 𝔲, theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → ∀ x ∈ B.X r, good_sequence_properties (combined_lie_algebra 𝔲 x) x ∧ compatible_tau_lie (theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) x ∧
    product_height (theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) x = Module.finrank ℚ 𝔲 ∧ product_height (combined_lie_algebra 𝔲 x) x + matrix_quadratic_form_bounds.sd (theta_series_lie_algebra.delta_i x.1) = theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra 𝔲 x.1) x.1 + B.E.sd (B.shifted_value x)) ∧
  ∀ (l : B.L r) x, (good_sequence_properties l x → compatible_tau_lie l x ∧ ∀ z, z ∈ shifted_set l x ↔ good_sequence_properties l z) ∧ (compatible_tau_lie l x → x ∈ shifted_set l x ∧ shifted_set l x ⊆ B.X r ∧
    (∀ z ∈ shifted_set l x, compatible_tau_lie l z ∧ shifted_set l z = shifted_set l x ∧ product_height l z = product_height l x ∧ ∀ 𝔲, theta_series_lie_algebra.pair_well_formed g 𝔲 ≤ l.1 →
      product_height (combined_lie_algebra 𝔲 z) z + product_height (l ⊓ combined_lie_algebra 𝔲 x) x ≤ product_height (combined_lie_algebra 𝔲 x) x + product_height l x) ∧
    ∀ k, compatible_tau_lie k x → compatible_tau_lie (l ⊓ k) x ∧ shifted_set (l ⊓ k) x = shifted_set l x ∩ shifted_set k x ∧ product_height (l ⊓ k) x ≤ product_height l x ∧
      (shifted_set l x ⊆ shifted_set k x ↔ product_height l x ≤ product_height (l ⊓ k) x))
def analytic_parametrization_property_automorphic_transfer_framework : Prop := main_conclusion_scheme fun g r B => ∀ (l : B.L r) x, compatible_tau_lie l x → (∃ (Ω : Set (Fin (product_height l x) → ℂ)) (Φ : (Fin (product_height l x) → ℂ) → B.P r),
    IsOpen Ω ∧ Convex ℝ Ω ∧ 0 ∈ Ω ∧ Φ 0 = x ∧ Φ '' Ω = shifted_set l x ∧ AnalyticOnNhd ℂ (fun w => to_lex_ordering (Φ w)) Ω ∧
    (∀ w ∈ Ω, Function.Injective (fderiv ℂ (fun w => to_lex_ordering (Φ w)) w)) ∧
    ∃ (Ξ : Fin (product_height l x) → triplet_structure (g + r)) (b : Fin (product_height l x) → vec_2 B.D.n ℂ), ∀ w, ∀ z ∈ B.X r, (w ∈ Ω ∧ Φ w = z) ↔
      (∃ k : triplet_structure (g + r), k.det ≠ 0 ∧ matrix_quadratic_form_bounds.extract_row_from_torus z.1 * k = theta_series_lie_algebra.lifted_char_poly_eval x.1 * fromRows 1 (∑ i, w i • Ξ i)) ∧ B.D.co x.2 z.2 = ∑ i, w i • b i) ∧
  Module.finrank ℂ (tangent_space_def (shifted_set l x) x) = product_height l x ∧ (∀ k, compatible_tau_lie k x → tangent_space_def (shifted_set (l ⊓ k) x) x = tangent_space_def (shifted_set l x) x ⊓ tangent_space_def (shifted_set k x) x) ∧
  ∃ 𝒬 : Set (MvPolynomial (theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n) ℂ), (∀ P ∈ 𝒬, ∀ z ∈ shifted_set l x, eval (to_lex_ordering z) P = 0) ∧
    ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => eval (to_lex_ordering x + t • Δ) P) 0 = 0) → Δ ∈ tangent_space_def (shifted_set l x) x
def analytic_continuation_property_automorphic_transfer_framework_2 : Prop := main_conclusion_scheme fun _ r B => ∀ (κ : Type) [Fintype κ] (Ω : Set (κ → ℂ)) (β : (κ → ℂ) → B.P r) (𝒳 : Set (Set (B.P r))),
  IsOpen Ω → IsConnected Ω → AnalyticOnNhd ℂ (fun w => to_lex_ordering (β w)) Ω → β '' Ω ⊆ B.X r → 𝒳.Countable →
  (∀ Z ∈ 𝒳, ∃ l x, compatible_tau_lie l x ∧ Z = shifted_set l x) → (∃ w ∈ Ω, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) → ∃ Z ∈ 𝒳, β '' Ω ⊆ Z
def bounded_lattice_enumeration : Prop := main_conclusion_scheme fun g r B => (∀ (l : B.L r) x, compatible_tau_lie l x → ∃ N, spectral_gap_data l N) ∧ ∀ P a (c : ℝ) N, 0 < c → ∃ 𝒩 : Set (B.L r),
  𝒩.Finite ∧ ∀ l x, approximable_by_witness P a c x → spectral_gap_data l N → (good_sequence_properties l x → l ∈ 𝒩) ∧ (compatible_tau_lie l x → ∃ l' ∈ 𝒩, l'.1 ≤ l.1 ∧ l'.2 = l.2 ∧ compatible_tau_lie l' x ∧
    theta_series_lie_algebra.shifted_set l'.1 x.1 = theta_series_lie_algebra.shifted_set l.1 x.1 ∧ ∀ 𝔲, theta_series_lie_algebra.pair_well_formed g 𝔲 ≤ l.1 → theta_series_lie_algebra.pair_well_formed g 𝔲 ≤ l'.1)
def extension_compatibility_property : Prop := main_conclusion_scheme fun g r B => ∀ (E' : data_bundle_almost_complex_lattice_automorphic) e' (h : transfer_structure_congruence.is_product_embedding (E := E') e') (l : B.L r) 𝔮 h_lie_subalgebra 𝔲 theta_series_sub t (x : B.P r) (x' : (B.up h).P r),
  theta_series_lie_algebra.lie_algebra_extension_property 𝔮 l.1 h_lie_subalgebra theta_series_sub → theta_series_lie_algebra.pair_well_formed g 𝔲 ≤ l.1 → theta_series_lie_algebra.good_sequence_properties 𝔮 x.1 → bounded_by_s_class l h_lie_subalgebra t x x' →
    product_height (combined_lie_algebra theta_series_sub x') x' + product_height (l ⊓ combined_lie_algebra 𝔲 x) x = product_height (combined_lie_algebra 𝔲 x) x + Module.finrank ℚ theta_series_sub ∧
    B.E.sd x'.2 + B.E.product_height (l.2 ⊓ B.E.minimal_sub_object (B.shifted_value x)) (B.shifted_value x) = B.E.sd (B.shifted_value x) ∧ ∀ x'', bounded_by_s_class l h_lie_subalgebra t x x'' → x''.2 = x'.2
def sublattice_dimension_bound : Prop := main_conclusion_scheme fun _ r B => ∀ (l : B.L r) x (k : nat_le_mul_class B.D.n), compatible_tau_lie l x → (∀ a, a ∈ k ↔ transfer_structure_congruence.probability_x B.e 0 a ∈ l.2) →
  B.D.compatible_tau_lie k x.2 ∧ product_height l x ≤ theta_series_lie_algebra.product_height l.1 x.1 + B.D.product_height k x.2

def analytic_extension_criterion : Prop := inductive_property_with_base_transfer fun g r M 𝔲 B _ _ θ => ∀ V (Z : theta_series_lie_algebra.poly_degree_bound_structure g r M 𝔲) (x : ℂ → B.P r), matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (theta_specialization θ) V → is_good_embedding_p_adic_galois_framework x →
  (x 0).1 ∈ Z.main_hypotheses_bundle_automorphic_transfer_framework_2 → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) →
  (∀ l, compatible_tau_lie l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ shifted_set l (x 0)) → is_algebraically_dependent (1 + product_height (l ⊓ combined_lie_algebra 𝔲 (x 0)) (x 0)) fun t => to_lex_ordering (x t)) →
    matrix_quadratic_form_bounds.F.level_relation (B.X r) θ (closure_transfer_across_spans M 𝔲) V (x 0)
def fiberwise_zariski_density_condition : Prop := inductive_property_with_base_transfer fun _ r M 𝔲 B _ _ θ => ∀ V, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (theta_specialization θ) V → ∀ p ∈ V,
  ¬ matrix_quadratic_form_bounds.F.level_relation (B.X r) θ (closure_transfer_across_spans M 𝔲) V p → theta_series_lie_algebra.height_bounds_and_theta_series_approximation.local_section_membership_in_twisted 𝔲 {T | (T, p.2) ∈ V} p.1
def main_counting_bound_statement_automorphic_transfer_framework : Prop := main_conclusion_scheme fun g r B => ∀ (M δ : ℕ) (κ β : Type) [Fintype κ] [Fintype β] (θ : vec_2 B.D.n ℝ → κ → ℂ) 𝒯 P a (c ε : ℝ),
  0 < M → 3 ∣ M → B.D.Base M θ 𝒯 → 0 < c → 0 < ε → ∃ C : ℝ, ∀ (N : ℕ) (F : Finset (B.P r)) (l : B.P r → B.L r)
    (f : β → MvPolynomial (theta_series_lie_algebra.coefficient_sum_type g r M × κ) ℂ), 1 ≤ N → (∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e) →
    (∀ p ∈ F, approximable_by_witness P a c p ∧ good_sequence_properties (l p) p ∧ spectral_gap_data (l p) N ∧ ∀ k, eval (slice_by_index (theta_series_lie_algebra.co M) θ p) (f k) = 0) → C * (N : ℝ) ^ ε < F.card →
    ∃ p ∈ F, ∃ p' ∈ F, p ∈ shifted_set (l p') p' ∧ ∃ x : ℂ → B.P r, is_good_embedding_p_adic_galois_framework x ∧ x 0 = p ∧
      (∀ t ∈ ball (0 : ℂ) 1, ∀ k, eval (slice_by_index (theta_series_lie_algebra.co M) θ (x t)) (f k) = 0) ∧
      ∀ k, compatible_tau_lie k p → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ shifted_set k p) → is_algebraically_dependent (1 + product_height (k ⊓ l p') p) fun t => to_lex_ordering (x t)

def base_property_quantifier (Q : ∀ (g r M : ℕ) (𝔲 : theta_series_lie_algebra.Sub r) (_ : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) (B : augmented_filter_structure g) (κ : Type) [Fintype κ], (vec_2 B.D.n ℝ → κ → ℂ) → Prop) : Prop :=
  theta_series_lie_algebra.set_indicator_representation fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : augmented_filter_structure g) (κ : Type) [Fintype κ] (θ : vec_2 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → Q g r M 𝔲 𝒟 B κ θ
def finite_set_linear_traversal : Prop := ∀ (A A' κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (X' : Set A') (θ : A → κ → ℂ) (θ' : A' → κ' → ℂ) 𝒯 hl_bound,
  matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X θ 𝒯 → matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X' θ' hl_bound → (∃ h_product_exists, matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting (X ×ˢ X') (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) h_product_exists) ∧
    ∀ (K : Subfield ℂ) (W : Set (A × A')), W ⊆ X ×ˢ X' → (matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (X ×ˢ X') (homogeneous_poly_eval_set_irreducible_component_dimension_3 (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) K) W ↔
      ∃ 𝓡 : Set (MvPolynomial (κ ⊕ κ') ℂ), (∀ f ∈ 𝓡, theta_series_lie_algebra.Over K f) ∧ ∀ p ∈ X, ∀ p' ∈ X', ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
        ((∀ f ∈ 𝓡, eval (Sum.elim (a • θ p) (b • θ' p')) f = 0) ↔ (p, p') ∈ W))
def rank_comparison_and_fiber_condition : Prop := base_property_quantifier fun g r M 𝔲 𝒟 B _ _ θ => (∃ 𝒯, matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting (B.X r) (slice_by_index (theta_series_lie_algebra.co M) θ) 𝒯) ∧
  (∀ K : Subfield ℂ, (∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (homogeneous_poly_eval_set_irreducible_component_dimension_3 (slice_by_index 𝒟.θ θ) K) W ↔
      matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (homogeneous_poly_eval_set_irreducible_component_dimension_3 (slice_by_index (theta_series_lie_algebra.co M) θ) K) W ∧ ∀ x ∈ W, shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) x ⊆ W) ∧
    ∀ x ∈ B.X r, theta_series_lie_algebra.rank_in_subset K (slice_by_index 𝒟.θ θ x) ≤ theta_series_lie_algebra.rank_in_subset K (slice_by_index (theta_series_lie_algebra.co M) θ x) ∧
      theta_series_lie_algebra.rank_in_subset K (slice_by_index (theta_series_lie_algebra.co M) θ x) ≤ theta_series_lie_algebra.rank_in_subset K (slice_by_index 𝒟.θ θ x) + Module.finrank ℚ 𝔲 ∧
      (shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) x ⊆ matrix_quadratic_form_bounds.F.unit_avoidance_subset (B.X r) (slice_by_index (theta_series_lie_algebra.co M) θ) K x →
        theta_series_lie_algebra.rank_in_subset K (slice_by_index (theta_series_lie_algebra.co M) θ x) = theta_series_lie_algebra.rank_in_subset K (slice_by_index 𝒟.θ θ x) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, theta_series_lie_algebra.fixes_low_vectors γ → ∀ δ ∈ B.D.tag_of 3, matrix_quadratic_form_bounds.F.relation_structure (B.X r) (theta_specialization (slice_by_index 𝒟.θ θ)) fun x z => x ∈ B.X r ∧ z = map_submodule_by_linear γ δ x
def lie_algebra_zariski_closure : Prop := ∀ g, matrix_quadratic_form_bounds.chain_threshold_structure fun M => ∀ r (𝔩 : matrix_quadratic_form_bounds.Lie (g + r)) T, theta_series_lie_algebra.compatible_tau_lie 𝔩 T →
  matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (theta_series_lie_algebra.extended_siegel_domain g r) (theta_specialization (theta_series_lie_algebra.co M)) (matrix_quadratic_form_bounds.jet_universe_contains_special_set (theta_series_lie_algebra.star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set 𝔩 T))
def compact_intersection_finiteness : Prop := main_conclusion_scheme fun _ r B => ∀ M (l : B.L r) x, 0 < M → compatible_tau_lie l x → ∀ K ⊆ B.X r, IsCompact K →
  {Z | (∃ γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket _ r M, ∃ δ ∈ B.D.tag_of M, Z = map_submodule_by_linear γ δ '' shifted_set l x) ∧ (Z ∩ K).Nonempty}.Finite ∧ IsClosed (shifted_set l x ∩ K)
def countable_subfield_rank_bound : Prop := base_property_quantifier fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, compatible_tau_lie l x → ∃ K : Subfield ℂ, Countable K ∧
  ∀ z ∈ shifted_set l x, theta_series_lie_algebra.rank_in_subset K (slice_by_index (theta_series_lie_algebra.co M) θ z) ≤ product_height l x
def def_main_implication_chain : Prop := local_contractibility → dimension_and_lattice_properties → analytic_parametrization_property_automorphic_transfer_framework → rank_comparison_and_fiber_condition → compact_intersection_finiteness → countable_subfield_rank_bound → property_dimension_bound
def density_of_rational_ratio_points : Prop := main_conclusion_scheme fun g r B => ∀ M c 𝒯, theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c 𝒯 → ∀ (l : B.L r) x, good_sequence_properties l x →
  x ∈ closure {z ∈ shifted_set l x | (∀ c₀ k, theta_series_lie_algebra.co M z.1 k / theta_series_lie_algebra.co M z.1 c₀ ∈ algebraic_closure_Q_in_C) ∧ B.D.matrix_entrywise_bounded_analytic z.2}
def bounded_entry_prop : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) M y, 0 < M → 3 ∣ M → D.matrix_entrywise_bounded_analytic y → ∀ i j, C.θ M y i / C.θ M y j ∈ algebraic_closure_Q_in_C
def main_implication_chain_automorphic_transfer_framework : Prop := lie_lattice_transfer_property_matrix_quadratic_form_bounds → local_contractibility → finite_covering_property_automorphic_transfer_framework → dimension_and_lattice_properties → analytic_parametrization_property_automorphic_transfer_framework → analytic_continuation_property_automorphic_transfer_framework_2 → bounded_lattice_enumeration → property_existence_and_separation → rank_comparison_and_fiber_condition → property_dimension_bound → density_of_rational_ratio_points → bounded_entry_prop → ∀ S, algebraic_point_property S → def_spec_with_algebraic_point S

def paired_relation_structure {g r : ℕ} (B B' : augmented_filter_structure g) {E₂ : data_bundle_almost_complex_lattice_automorphic} (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (𝔥 : matrix_quadratic_form_bounds.Lie ((g + g) + (r + r))) (G : nat_le_mul_class E₂.n)
    (x : B.P r) (x' : B'.P r) : Prop := theta_series_lie_algebra.good_sequence_properties 𝔥 (theta_series_lie_algebra.combine_integrals x.1 x'.1) ∧ E₂.good_sequence_properties G (transfer_structure_congruence.probability_x e₂ (B.shifted_value x) (B'.shifted_value x'))
def polynomial_step_bound : Prop := ∀ g r (B B' : augmented_filter_structure g) (B₂ : augmented_filter_structure (g + g)) e (E₂ : data_bundle_almost_complex_lattice_automorphic) e₂, transfer_structure_congruence.is_product_embedding (E := B₂.D) e → transfer_structure_congruence.is_product_embedding (E := E₂) e₂ →
  (∀ x ∈ B.X r, ∀ (k : B'.L r) x', compatible_tau_lie k x' → ∃ k₂ : B₂.L (r + r), let j := fun z : B'.P r => (theta_series_lie_algebra.combine_integrals x.1 z.1, transfer_structure_congruence.probability_x e x.2 z.2)
    compatible_tau_lie k₂ (j x') ∧ shifted_set k₂ (j x') = j '' shifted_set k x' ∧ product_height k₂ (j x') = product_height k x') ∧ ∃ c : ℕ,
  ∀ G : nat_le_mul_class E₂.n, ∃ U : nat_le_mul_class B₂.E.n, (∀ N y, E₂.compatible_tau_lie G y → E₂.valuation_divisibility_property_bounded_integer_matrix_constructions G N → ∃ N' ≤ (N + 2) ^ c, B₂.E.valuation_divisibility_property_bounded_integer_matrix_constructions U N') ∧
    ∀ 𝔥 (x : B.P r) (x' : B'.P r), good_sequence_properties (B := B₂) (𝔥, U) (theta_series_lie_algebra.combine_integrals x.1 x'.1, transfer_structure_congruence.probability_x e x.2 x'.2) ↔ paired_relation_structure B B' e₂ 𝔥 G x x'
def product_zariski_membership : Prop := ∀ g, matrix_quadratic_form_bounds.chain_threshold_structure fun M => 3 ∣ M → ∀ r 𝔲 h_sub (𝒟 : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) (h_base_changed_data : theta_series_lie_algebra.cell_lifting_data g r M h_sub) (B B' : augmented_filter_structure g) (E₂ : data_bundle_almost_complex_lattice_automorphic) e₂ 𝔥 G
  (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : vec_2 B.D.n ℝ → κ → ℂ) (θ' : vec_2 B'.D.n ℝ → κ' → ℂ) 𝒯 hl_bound (K : Subfield ℂ),
  transfer_structure_congruence.is_product_embedding (E := E₂) e₂ → B.D.Base M θ 𝒯 → B'.D.Base M θ' hl_bound → algebraic_closure_Q_in_C ≤ K → (∀ y, B.D.matrix_entrywise_bounded_analytic y → ∀ i j, θ y i / θ y j ∈ K) →
  (∀ y, B'.D.matrix_entrywise_bounded_analytic y → ∀ i j, θ' y i / θ' y j ∈ K) → (∀ Y, theta_series_lie_algebra.good_sequence_properties 𝔥 Y → ∃ T T', Y = theta_series_lie_algebra.combine_integrals T T' ∧
    ∀ Z ∈ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) T, ∀ Z' ∈ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g h_sub) T', theta_series_lie_algebra.good_sequence_properties 𝔥 (theta_series_lie_algebra.combine_integrals Z Z')) →
  matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r ×ˢ B'.X r) (homogeneous_poly_eval_set_irreducible_component_dimension_3 (fun x (i : _ × _) => slice_by_index 𝒟.θ θ x.1 i.1 * slice_by_index h_base_changed_data.θ θ' x.2 i.2) K)
    {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ jet_universe_contains_special_set M {p.1}, ∃ z' ∈ jet_universe_contains_special_set M {p.2}, paired_relation_structure B B' e₂ 𝔥 G z z'}
def final_conclusion_conjunction : Prop := existence_of_structure_for_D → local_contractibility → finite_covering_property_automorphic_transfer_framework → dimension_and_lattice_properties → analytic_continuation_property_automorphic_transfer_framework_2 → property_existence_and_separation → rank_comparison_and_fiber_condition → property_dimension_bound → polynomial_step_bound → analytic_extension_criterion → main_counting_bound_statement_automorphic_transfer_framework → property_cardinality_bound ∧ property_spread

structure separating_model_data (g M : ℕ) where
  r : ℕ
  𝔲 : theta_series_lie_algebra.Sub r
  𝒟 : theta_series_lie_algebra.cell_lifting_data g r M 𝔲
  B : augmented_filter_structure g
section
variable (S : zeta_measure_structure) {g M : ℕ} (a : separating_model_data g M)
abbrev separating_model_data.θ := slice_by_index a.𝒟.θ ((S.C a.B.D).θ M)
def separating_model_data.structure_idempotent_commutation (c : ℕ) (p : a.B.P a.r) : Prop := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.exists_nontrivial_section_with_bound a.𝔲 c p.1 ∨ H.choice_admissibility a.B.D p.2 c
structure pair_nb_condition where
  𝒯 : Finset (Finset (Fin a.𝒟.n × Fin ((S.C a.B.D).r M)))
  ζ : ℂ
  model : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting (a.B.X a.r) (a.θ S) 𝒯
  spec : matrix_quadratic_form_bounds.F.Spec (a.B.X a.r) (a.θ S) (is_toric_image_set M a.𝔲) (closure_transfer_across_spans M a.𝔲) (bound_predicate M) ζ
  alg : IsAlgebraic ℚ ζ
  orbit : matrix_quadratic_form_bounds.F.orbit_height_growth (a.B.X a.r) (a.θ S) (closure_transfer_across_spans M a.𝔲) (bound_predicate M)
  arith : ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (a.B.X a.r) (homogeneous_poly_eval_set_irreducible_component_dimension_3 (a.θ S) K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V,
    matrix_quadratic_form_bounds.F.bounded_field_degree K d (a.θ S p) → ¬ matrix_quadratic_form_bounds.F.level_relation (a.B.X a.r) (a.θ S) (closure_transfer_across_spans M a.𝔲) V p → bound_predicate M (closure_transfer_across_spans M a.𝔲 p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : _), (∀ t ∈ K, σ t = t) ∧ matrix_quadratic_form_bounds.F.filtered_module_data (a.B.X a.r) (a.θ S) σ p p' ∧ a.structure_idempotent_commutation c p'
variable {S a}
def pair_nb_condition.closure_transfer_across_spans (f : pair_nb_condition S a) : diophantine_approximation_structure_automorphic_transfer_framework := ⟨_, _, _, _, _, _, _, _, _, a.structure_idempotent_commutation, f.model, f.spec, f.alg, f.orbit, f.arith⟩
end
def configuration_property_quantifier (Q : ∀ (S : zeta_measure_structure) (g M : ℕ), (∀ a : separating_model_data g M, pair_nb_condition S a) → separating_model_data g M → Prop) : Prop :=
  ∀ (S : zeta_measure_structure) g, matrix_quadratic_form_bounds.chain_threshold_structure fun M => 3 ∣ M → ∀ f a, Q S g M f a
def main_approximation_claim : Prop := configuration_property_quantifier fun _ g M f a => ∀ (l : a.B.L a.r) x₀, compatible_tau_lie l x₀ → theta_series_lie_algebra.pair_well_formed g a.𝔲 ≤ l.1 →
  ∃ 𝔮 h_lie_subalgebra theta_series_sub h_cell_lifting t, ∃ (E' : data_bundle_almost_complex_lattice_automorphic), ∃ e', ∃ h : transfer_structure_congruence.is_product_embedding (E := E') e', theta_series_lie_algebra.lie_algebra_extension_property 𝔮 l.1 h_lie_subalgebra theta_series_sub ∧
    (∀ x, compatible_tau_lie l x → theta_series_lie_algebra.good_sequence_properties 𝔮 x.1 ∧ product_height l x = product_height l x₀ ∧ ∃ x', bounded_by_s_class l h_lie_subalgebra t x x') ∧
    ∃ R : (f a).closure_transfer_across_spans.projection_pair_data (f ⟨a.r, theta_series_sub, h_cell_lifting, a.B.up h⟩).closure_transfer_across_spans, R.lam + Module.finrank ℚ a.𝔲 = product_height l x₀ ∧ ∀ p ∈ a.B.X a.r, ∀ p' ∈ (a.B.up h).X a.r,
      R.R p p' ↔ ∃ x ∈ jet_universe_contains_special_set M {p}, ∃ x' ∈ jet_universe_contains_special_set (B := a.B.up h) M {p'}, bounded_by_s_class l h_lie_subalgebra t x x'
def claim_automorphic_transfer_framework_2 : Prop := configuration_property_quantifier fun _ _ _ f a => separation_implies_finiteness (fun a => (f a).closure_transfer_across_spans) a
def claim_automorphic_transfer_framework_3 : Prop := configuration_property_quantifier fun _ _ _ f a => height_bounds_and_theta_series_approximation (fun a => (f a).closure_transfer_across_spans) a
def claim_automorphic_transfer_framework_4 : Prop := configuration_property_quantifier fun _ _ _ f a => matrix_entry_bounded_approximation (fun a => (f a).closure_transfer_across_spans) a
def countable_cover_property : Prop := inductive_property_with_base_transfer fun _ r M 𝔲 B _ _ θ => matrix_quadratic_form_bounds.F.least_witness_exists (B.X r) (theta_specialization θ) (exists_bounded_solution_with_divisibility M 𝔲) ∧ ∀ W (𝒞 : Set (Set (B.P r))),
  matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (theta_specialization θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
def theorem_main_1_statement : Prop := local_contractibility → dimension_and_lattice_properties → extension_compatibility_property → property_dimension_bound → countable_cover_property → property_minimal_cover → main_approximation_claim → claim_automorphic_transfer_framework_2
def theorem_main_2_statement : Prop := lie_lattice_transfer_property_matrix_quadratic_form_bounds → local_contractibility → finite_covering_property_automorphic_transfer_framework → dimension_and_lattice_properties → bounded_lattice_enumeration → extension_compatibility_property → property_dimension_bound → (∀ S, algebraic_point_property S) → main_approximation_claim → claim_automorphic_transfer_framework_3
def theorem_main_3_statement : Prop := dimension_and_lattice_properties → finite_set_linear_traversal → rank_comparison_and_fiber_condition → property_dimension_bound → claim_automorphic_transfer_framework_4
def theorem_main_4_statement : Prop := reduction_and_galois_descent → main_transfer → claim_automorphic_transfer_framework_2 → claim_automorphic_transfer_framework_3 → claim_automorphic_transfer_framework_4 → main_theorem_automorphic_transfer_framework
end automorphic_transfer_framework
