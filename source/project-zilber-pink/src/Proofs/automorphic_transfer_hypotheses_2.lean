import Proofs.automorphic_transfer_sets

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open Matrix almost_complex_lattice_automorphic augmented_filter_structure
section
variable {n : ℕ} (D : theta_structure_torus_fourier_theta_series n) (μ₀ a : vec_2 n ℂ) (G : Submodule ℚ (Fin n ⊕ Fin n → ℚ))
def structure_main_conditions : Prop := (∀ x ∈ G, ∀ y ∈ G, Sum.elim (ad D.L ℚ (x ∘ .inl) *ᵥ y ∘ .inl) (ad D.L ℚ (x ∘ .inr) *ᵥ y ∘ .inr) ∈ G) ∧
  ∀ s ∈ D.u, Sum.elim s (fun _ => 0) ∈ G ∧ Sum.elim (fun _ => 0) s ∈ G
def box_sum_over_finite_set : Set (vec_2 n ℂ) := {μ ∈ affine_set D μ₀ | Sum.elim a μ ∈ theta_series_lie_algebra.span_rational_set ℂ (G : Set (Fin n ⊕ Fin n → ℚ))}
end
def truncation_cone_approximation {g r : ℕ} (𝔲 : theta_series_lie_algebra.Sub r) (𝔥 : matrix_quadratic_form_bounds.Lie ((g + g) + (r + r))) : Prop := ∀ T T', theta_series_lie_algebra.good_sequence_properties 𝔥 (theta_series_lie_algebra.combine_integrals T T') →
  ∀ Z ∈ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) T, ∀ Z' ∈ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) T', theta_series_lie_algebra.good_sequence_properties 𝔥 (theta_series_lie_algebra.combine_integrals Z Z')
def transfer_existence_property : Prop := main_conclusion_scheme fun _ r B => ∀ 𝔲 (E₂ : data_bundle_almost_complex_lattice_automorphic) e₂ 𝔥 (G : nat_le_mul_class E₂.n) γ, ∀ δ ∈ B.D.tag_of 3, transfer_structure_congruence.is_product_embedding (E := E₂) e₂ → theta_series_lie_algebra.fixes_low_vectors γ → truncation_cone_approximation 𝔲 𝔥 →
  ∃ witness_lie G', truncation_cone_approximation 𝔲 witness_lie ∧ ∀ a, ∀ z ∈ B.X r, paired_relation_structure B B e₂ 𝔥 G a z ↔ paired_relation_structure B B e₂ witness_lie G' a (map_submodule_by_linear γ δ z)
def bijection_correspondence_property : Prop := universal_tuple_predicate fun _ D μ₀ _ _ B 𝔲 e => ∀ a ∈ affine_set D μ₀, ∀ (E₂ : data_bundle_almost_complex_lattice_automorphic) e₂, transfer_structure_congruence.is_product_embedding (E := E₂) e₂ →
  (∀ G, structure_main_conditions D G → (box_sum_over_finite_set D μ₀ a G).Nonempty → ∃ 𝔥 G₂, truncation_cone_approximation 𝔲 𝔥 ∧ {z | paired_relation_structure B B e₂ 𝔥 G₂ (e.σ a) z} = e.σ '' box_sum_over_finite_set D μ₀ a G) ∧
  ∀ 𝔥 G₂, truncation_cone_approximation 𝔲 𝔥 → ∀ μ ∈ affine_set D μ₀, paired_relation_structure B B e₂ 𝔥 G₂ (e.σ a) (e.σ μ) →
    ∃ G, structure_main_conditions D G ∧ box_sum_over_finite_set D μ₀ a G = {μ' ∈ affine_set D μ₀ | paired_relation_structure B B e₂ 𝔥 G₂ (e.σ a) (e.σ μ')}
def main_theorem_hypothesis_chain_prop : Prop := local_contractibility → dimension_and_lattice_properties → countable_cover_property → embedding_existence_automorphic_transfer_framework → weight_inclusion → structural_axioms → separation_and_eigenvalue_conditions → ring_structure_axiom → theta_function_space_inclusion → gamma_function_space_inclusion → transfer_existence_property → bijection_correspondence_property → closure_under_relation → pointwise_special_and_singleton → property_existence_and_separation → property_dimension_bound →
  (∃ S, is_good_set_automorphic_transfer_framework S) → def_main_conjecture
end automorphic_transfer_framework
