import Proofs.bounded_fibration

set_option autoImplicit false
noncomputable section
namespace good_triples_height
open matrix_quadratic_form_bounds theta_series_lie_algebra MvPolynomial

def congruence_subgroup_finiteness_bound : Prop := ∀ g r M, 0 < M → tag_of g ∣ M → ∀ Γ : Subgroup (multiplicative_submultiplicative (g + r)), (∀ γ ∈ Γ, fixes_low_vectors γ) →
  (∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, ring_like_structure_on_relation (extended_siegel_domain g r) (forms_eq_reference Γ) V →
    ∀ (δ : ℕ) (𝒢 : Set (MvPolynomial (coefficient_sum_type g r M) ℂ)), (∀ P ∈ 𝒢, ∃ k ≤ δ, P.IsHomogeneous k) →
      V = {T ∈ extended_siegel_domain g r | ∀ P ∈ 𝒢, eval (evaluated_family_in_kernel M T) P = 0} →
      {W | is_maximal_irreducible_in (extended_siegel_domain g r) (forms_eq_reference Γ) (is_congruent_subgroup_image Γ) V W}.Finite ∧
      {W | is_maximal_irreducible_in (extended_siegel_domain g r) (forms_eq_reference Γ) (is_congruent_subgroup_image Γ) V W}.ncard ≤ ack 8 (δ + M + r) ∧
      ∀ W, is_maximal_irreducible_in (extended_siegel_domain g r) (forms_eq_reference Γ) (is_congruent_subgroup_image Γ) V W →
        filtered_ring_structure_witt_verschiebung_filtration M (dim (extended_siegel_domain g r) (forms_eq_reference Γ) W) (ack 8 (δ + M + r)) W
def congruence_subgroup_finiteness_bound_variant : Prop := ∀ g n M, 0 < M → tag_of g ∣ M → ∀ Γ : Subgroup (multiplicative_submultiplicative g),
  (∀ γ : multiplicative_submultiplicative g, (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, ring_like_structure_on_relation (convex_set_univ g n) (jacobi_forms_set Γ n) V →
    ∀ (δ : ℕ) (𝒢 : Set (MvPolynomial (coefficient_sum_type g (n + 1) M) ℂ)), (∀ P ∈ 𝒢, ∃ k ≤ δ, P.IsHomogeneous k) →
      (∀ p ∈ convex_set_univ g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, eval (co M (block_matrix_embedding_good_triples_height p t)) P = 0) →
      {W | is_maximal_irreducible_in (convex_set_univ g n) (jacobi_forms_set Γ n) (shioda_mori_condition Γ) V W}.Finite ∧
      {W | is_maximal_irreducible_in (convex_set_univ g n) (jacobi_forms_set Γ n) (shioda_mori_condition Γ) V W}.ncard ≤ ack 8 (δ + M + 2 * n + 2) ∧
      ∀ W, is_maximal_irreducible_in (convex_set_univ g n) (jacobi_forms_set Γ n) (shioda_mori_condition Γ) V W →
        low_degree_vanishing_condition_good_triples_height M (dim (convex_set_univ g n) (jacobi_forms_set Γ n) W) (ack 8 (δ + M + 2 * n + 2)) W
end good_triples_height
