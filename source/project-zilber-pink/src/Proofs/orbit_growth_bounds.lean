import Proofs.relation_preservation_diophantine
import Proofs.quadratic_form_bounded_approx

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure
open fast_growing_bounds_algebraic (growth_param_conditions A fast_growing_structure fast_growing_extends_ackermann coefficients_bounded_by_fast_growing_bounds_algebraic)
open approximation_growth_bounds (definable_set_via_polynomials)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds triplet_structure)
open matrix_quadratic_form_bounds.F (theta_specialization)

section
variable {n : ℕ} (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ) (Γ : Subgroup (gl_int n)) {P κ : Type} (X : Set P) (Θ : P → κ → ℂ) (is_toric_image_set : Set P → Prop) (σ : vec_2 n ℂ → P)
def theta_image_set (W : Set (vec_2 n ℂ)) : Set P := {p ∈ X | ∃ μ ∈ W, valid_params_probabilistic_independence_bounds (Θ (σ μ)) (Θ p)}
structure compatible_embedding_structure : Prop where
  mem : Set.MapsTo σ (affine_set D μ₀) X
  sep : ∀ μ ∈ affine_set D μ₀, ∀ μ' ∈ affine_set D μ₀, valid_params_probabilistic_independence_bounds (Θ (σ μ)) (Θ (σ μ')) ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ
  main_existence_with_rank : (∀ S, automorphic_transfer_framework.schneider_transcendence_height D.bot_2 μ₀ Γ S → is_toric_image_set (theta_image_set X Θ σ S)) ∧
    ∀ Z ⊆ theta_image_set X Θ σ (affine_set D μ₀), is_toric_image_set Z → ∃ S, automorphic_transfer_framework.schneider_transcendence_height D.bot_2 μ₀ Γ S ∧ Z = theta_image_set X Θ σ S
def is_clearable_by_scaling (c : ℕ → ℕ) : Prop := ∀ δ V, involutive_structure D.bot_2 μ₀ Γ δ V → definable_set_via_polynomials X Θ Set.univ (c δ) (theta_image_set X Θ σ V)
def p_adic_field_data (c : ℕ → ℕ) : Prop := ∀ δ Z, definable_set_via_polynomials X Θ Set.univ δ Z → involutive_structure D.bot_2 μ₀ Γ (c δ) {μ ∈ affine_set D μ₀ | σ μ ∈ Z}
def nondegeneracy_condition_diophantine_approximation_bounds_8 : Prop := ∀ x ∈ to_onnf_abbrev D.L D.w ℚ 0, (∀ v ∈ to_onnf_abbrev D.L D.w ℚ 1 ∪ to_onnf_abbrev D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0
end
def main_growth_bound_statement_diophantine_approximation_bounds_8 : Prop := uniform_property_wrapper fun _ D μ₀ => ∀ Γ (P κ : Type) [Fintype κ] X (Θ : P → κ → ℂ) 𝒯 is_toric_image_set σ b (c c' : ℕ → ℕ), automorphic_transfer_framework.galois_scheme_definitions D μ₀ Γ →
  matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X Θ 𝒯 → matrix_quadratic_form_bounds.F.least_witness_exists X (theta_specialization Θ) is_toric_image_set → compatible_embedding_structure D μ₀ Γ X Θ is_toric_image_set σ → growth_param_conditions b → Fintype.card κ ≤ b → Monotone c → (∀ x, x ≤ c x) →
  is_clearable_by_scaling D μ₀ Γ X Θ σ c → p_adic_field_data D μ₀ Γ X Θ σ c → fiber_bound_from_delta X Θ is_toric_image_set c' → bounded_finiteness_of_irreducible_components D.bot_2 μ₀ Γ fun δ => c (A 1 (c' (c δ) + b))
def period_map_analyticity : Prop := parametric_scheme fun _ D μ₀ _ r B _ e M _ _ Θ Γ => matrix_quadratic_form_bounds.F.least_witness_exists (B.X r) (theta_specialization Θ) (is_toric_image_set M ⊥) ∧ compatible_embedding_structure D μ₀ Γ (B.X r) Θ (is_toric_image_set M ⊥) e.σ ∧
  ∀ c, pair_correlation_complexity e Θ M Γ c → is_clearable_by_scaling D μ₀ Γ (B.X r) Θ e.σ c ∧ p_adic_field_data D μ₀ Γ (B.X r) Θ e.σ c
def main_conclusion_chain_diophantine_approximation_bounds_8 : Prop := divisibility_base_property → embedding_existence_automorphic_transfer_framework → ring_structure_axiom → good_params_divisible_by_three_diophantine_approximation_bounds_8 → main_growth_bound_statement_diophantine_approximation_bounds_8 → period_map_analyticity → localization_property → refined_iterate_covering → simple_monotone_existence → ∀ S, monotone_bound_existence_diophantine_approximation_bounds_8_2 S → existence_of_some_bound
def shifted_bound_property (F : ℕ → ℕ) (S : zeta_measure_structure) : Prop := ∀ g r M R (B : augmented_filter_structure g), good_triples_height.OpSubgroupStructure 9 g M → good_triples_height.size_bound_condition_good_triples_height g r M R → basis_good_condition B R →
  fiber_bound_from_delta (B.X r) (slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M)) (is_toric_image_set M ⊥) fun δ => F (δ + R)
def iterated_bound_conclusion : Prop := good_params_for_seven_diophantine_approximation_bounds_8 → main_growth_bound_statement_diophantine_approximation_bounds_8 → period_map_analyticity → localization_property → refined_iterate_covering → ∀ F S, fast_growing_extends_ackermann F → (∀ R, growth_param_conditions R → F R ≤ ack 23 R) → fast_growing_bounds_algebraic.uniform_filtration_lift_structure F S →
  decomposition_existence_statement F → factorial_divisibility_condition F → bounded_growth_condition_diophantine_approximation_bounds_8 F S → shifted_bound_property F S → uniform_bounded_finiteness

section
variable {n g r g' : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) (τ : vec_2 B.D.n ℝ → triplet_structure g')
def reindexed_product_function (μ : vec_2 n ℂ) : triplet_structure ((g + g') + (r + 0)) := theta_series_lie_algebra.combine_integrals (e.σ μ).1 (show triplet_structure (g' + 0) from τ (e.σ μ).2)
def good_structure_bundle (M : ℕ) (Γ : Subgroup (gl_int n)) : Prop := automorphic_transfer_framework.galois_scheme_definitions D μ₀ Γ ∧ ∀ γ ∈ Γ, ∃ β ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M, ∃ δ, ∃ δ' ∈ matrix_quadratic_form_bounds.lift_matrix_invariance g' M, fast_growing_bounds_algebraic.B.gamma_delta_compatibility τ δ δ' ∧
  e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧ ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * matrix_quadratic_form_bounds.omega_is_good β.1 = matrix_quadratic_form_bounds.omega_is_good β.1 * e.ρ x
end
variable (F : ℕ → ℕ)
def uniform_bound_with_transfer (Q : ∀ (n : ℕ) (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ) (g r : ℕ) (B : augmented_filter_structure g) (𝔲 : theta_series_lie_algebra.Sub r) (_ : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) (g' : ℕ),
    (vec_2 B.D.n ℝ → triplet_structure g') → ℕ → ℕ → Prop) : Prop :=
  universal_tuple_predicate fun n D μ₀ g r B 𝔲 e => ∀ g' m (c : automorphic_forms_lie_algebra.group_action_separation_structure B.D.L B.D.y₀ g' m) τ q M R, good_parameters_condition e R → coefficients_bounded_by_fast_growing_bounds_algebraic c R → fast_growing_bounds_algebraic.B.morphism_data_spectral_diophantine_framework c τ → 0 < q → q ≤ R →
    fast_growing_bounds_algebraic.B.lattice_matching_encoding c q → good_triples_height.OpSubgroupStructure 9 (g + g') M → Q n D μ₀ g r B 𝔲 e g' τ M R
def function_growth_property : Prop := universal_tuple_predicate fun _ D _ g _ B _ e => nondegeneracy_condition_diophantine_approximation_bounds_8 D → ∀ R, good_parameters_condition e R → ∃ (m : ℕ) (c : automorphic_forms_lie_algebra.group_action_separation_structure B.D.L B.D.y₀ g m), coefficients_bounded_by_fast_growing_bounds_algebraic c (F R)
def trace_inequality_bound_good_uniformization_hypotheses : Prop := uniform_bound_with_transfer fun _ D μ₀ g r _ _ e g' τ M R => (F R).factorial ∣ M → ∃ Γ, good_structure_bundle e τ M Γ ∧ witt_eval2_map_commute D μ₀ Γ (F (R + M)) ∧
  compatible_embedding_structure D μ₀ Γ (theta_series_lie_algebra.extended_siegel_domain (g + g') (r + 0)) (theta_series_lie_algebra.co M) (theta_series_lie_algebra.lie_ideal_dimension_bounds.diophantine_approximation_structure_automorphic_transfer_framework M) (reindexed_product_function e τ)
def backward_bound_from_compatible_group : Prop := uniform_bound_with_transfer fun _ D μ₀ g r _ _ e g' τ M R => ∀ Γ, good_structure_bundle e τ M Γ →
  p_adic_field_data D μ₀ Γ (theta_series_lie_algebra.extended_siegel_domain (g + g') (r + 0)) (theta_series_lie_algebra.co M) (reindexed_product_function e τ) fun δ => F (δ + R + M)
def forward_bound_from_compatible_group : Prop := uniform_bound_with_transfer fun _ D μ₀ g r _ _ e g' τ M R => ∀ Γ, good_structure_bundle e τ M Γ → compatible_embedding_structure D μ₀ Γ (theta_series_lie_algebra.extended_siegel_domain (g + g') (r + 0)) (theta_series_lie_algebra.co M) (theta_series_lie_algebra.lie_ideal_dimension_bounds.diophantine_approximation_structure_automorphic_transfer_framework M) (reindexed_product_function e τ) →
  is_clearable_by_scaling D μ₀ Γ (theta_series_lie_algebra.extended_siegel_domain (g + g') (r + 0)) (theta_series_lie_algebra.co M) (reindexed_product_function e τ) fun δ => F (δ + R + M)
def bounded_height_prop_diophantine_approximation_bounds_8_2 : Prop := main_growth_bound_statement_diophantine_approximation_bounds_8 → localization_property → refined_iterate_covering → fast_growing_bounds_algebraic.B.bounded_approximation_scheme → theta_series_lie_algebra.lie_ideal_dimension_bounds.level9_witness_bound → ∀ F, fast_growing_structure F → (∀ R, growth_param_conditions R → F R ≤ ack 11 R) →
  decomposition_existence_statement F → function_growth_property F → trace_inequality_bound_good_uniformization_hypotheses F → backward_bound_from_compatible_group F → forward_bound_from_compatible_group F → ackermann_bound_with_non_degeneracy_diophantine_approximation_bounds_8
end diophantine_approximation_bounds_7
