import Proofs.diophantine_join_analytic_bounds
import Proofs.block_matrix_decomposition_3

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure MvPolynomial
open fast_growing_bounds_algebraic (bounded_integral_element_bounded_integrality)
open automorphic_transfer_framework.J (pair_element)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def pair_reduction_property {g : ℕ} (r : ℕ) (B B' : augmented_filter_structure g) (B₂ : augmented_filter_structure (g + g)) (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n) {E₂ : data_bundle_almost_complex_lattice_automorphic}
    (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (c : ℕ) : Prop := ∀ G : nat_le_mul_class E₂.n, ∃ U : nat_le_mul_class B₂.E.n,
  (∀ N y, E₂.compatible_tau_lie G y → E₂.valuation_divisibility_property_bounded_integer_matrix_constructions G N → ∃ N' ≤ (N + 2) ^ c, B₂.E.valuation_divisibility_property_bounded_integer_matrix_constructions U N') ∧
    ∀ 𝔥 (x : B.P r) (x' : B'.P r), good_sequence_properties (B := B₂) (𝔥, U) (theta_series_lie_algebra.combine_integrals x.1 x'.1, transfer_structure_congruence.probability_x e x.2 x'.2) ↔ paired_relation_structure B B' e₂ 𝔥 G x x'
def uniform_pair_reduction : Prop := ∀ g r (B B' : augmented_filter_structure g) (B₂ : augmented_filter_structure (g + g)) e (E₂ : data_bundle_almost_complex_lattice_automorphic) e₂ R, transfer_structure_congruence.is_product_embedding (E := B₂.D) e → transfer_structure_congruence.is_product_embedding (E := E₂) e₂ → g ≤ R →
  basis_good_condition B R → basis_good_condition B' R → basis_good_condition B₂ R → bounded_integral_element_bounded_integrality E₂ R → pair_reduction_property r B B' B₂ e e₂ (F R)
def complex_traversal_chain : Prop := ∀ F S, sc_extended_class F S → uniform_pair_reduction (fast_growing_bounds_algebraic.iterate_99 F)
def main_conclusion_prop_diophantine_approximation_bounds_8 : Prop := is_pull_family S 6 fun g M a _ R => ∀ (B₂ : augmented_filter_structure (g + g)) (e₂ : Fin a.B.D.n ⊕ Fin a.B.D.n ≃ Fin B₂.D.n) (s : a.B.P a.r), transfer_structure_congruence.is_product_embedding e₂ →
  basis_good_condition B₂ R → good_triples_height.is_bounded_matrix s.1 → fast_growing_bounds_algebraic.divisibility_structure a.B.D R s.2 → ∀ (e : ℕ) (β : Type) (N : ℕ) (T : Finset (a.B.P a.r)) (l : a.B.P a.r → B₂.L (a.r + a.r))
  (f : β → MvPolynomial (theta_series_lie_algebra.coefficient_sum_type g a.r M × Fin ((S.C a.B.D).r M)) ℂ), 0 < e → e ≤ R → 1 ≤ N → (∀ k, approximation_growth_bounds.complex_structure_matrix Set.univ R (f k)) →
  (∀ p ∈ T, good_triples_height.is_bounded_matrix p.1 ∧ fast_growing_bounds_algebraic.divisibility_structure a.B.D R p.2 ∧ good_sequence_properties (l p) (pair_element e₂ s p) ∧ spectral_gap_data (l p) N ∧
    ∀ k, eval (slice_by_index (theta_series_lie_algebra.co M) ((S.C a.B.D).θ M) p) (f k) = 0) →
  F R * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ x : ℂ → a.B.P a.r, is_good_embedding_p_adic_galois_framework x ∧ x 0 = p ∧ pair_element e₂ s p ∈ shifted_set (l p') (pair_element e₂ s p') ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, ∀ k, eval (slice_by_index (theta_series_lie_algebra.co M) ((S.C a.B.D).θ M) (x t)) (f k) = 0) ∧
    ∀ k, compatible_tau_lie k (pair_element e₂ s p) → (∀ t ∈ Metric.ball (0 : ℂ) 1, pair_element e₂ s (x t) ∈ shifted_set k (pair_element e₂ s p)) →
      matrix_quadratic_form_bounds.is_algebraically_dependent (1 + product_height (k ⊓ l p') (pair_element e₂ s p)) fun t => to_lex_ordering (x t)
def combined_hypothesis_prop : Prop := large_k_property_instances (fun F S => pairing_property F ∧ uniform_pair_reduction F ∧ analytic_continuation_at_level_six F S ∧ main_conclusion_prop_diophantine_approximation_bounds_8 F S) dimensional_cardinality_bound
end diophantine_approximation_bounds_7
