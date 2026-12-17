import Proofs.diophantine_join_analytic_bounds

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def path_existence_in_finite_set : Prop := is_pull_family S 6 fun _ M a _ R => ∀ (l : a.B.L a.r) V (T : Finset (a.B.P a.r)),
  approximation_growth_bounds.definable_set_via_polynomials (a.B.X a.r) (slice_by_index (theta_series_lie_algebra.co M) ((S.C a.B.D).θ M)) Set.univ R V →
  (∀ p ∈ T, good_triples_height.is_bounded_matrix p.1 ∧ fast_growing_bounds_algebraic.divisibility_structure a.B.D R p.2 ∧ good_sequence_properties l p ∧ p ∈ V) → F R < T.card →
    ∃ x : ℂ → a.B.P a.r, is_good_embedding_p_adic_galois_framework x ∧ x 0 ∈ T ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ V ∧ good_sequence_properties l (x t)
def valuation_bound_prop : Prop := ∀ g r (B : augmented_filter_structure g) R, g ≤ R → basis_good_condition B R → ∀ x : B.P r, good_triples_height.is_bounded_matrix x.1 → fast_growing_bounds_algebraic.divisibility_structure B.D R x.2 → fast_growing_bounds_algebraic.divisibility_structure B.E (approximation_growth_bounds.E 9 R) (B.shifted_value x)
def combined_path_valuation_and_finite_dim_prop : Prop := large_k_property_instances path_existence_in_finite_set main_statement_finite_dimensional
end diophantine_approximation_bounds_7
