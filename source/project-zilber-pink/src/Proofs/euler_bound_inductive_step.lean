import Proofs.euler_bound_theta
import Proofs.theta_series_lie_property
import Proofs.finite_covering_property
import Proofs.branch_cover_properties
import Proofs.lie_subalgebra_bounded_degree

set_option autoImplicit false

noncomputable section
namespace good_triples_height.G
open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.N approximation_growth_bounds approximation_growth_bounds.G

theorem good_pair_existence_euler_bound_properties {g M b : ℕ} (h : OpSubgroupStructure 2 g M) (h_mu_property : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M b) : theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M (1 / truncated_composition_in_kernel g) (all_valid_partitions_finset g M) := by
  have hg : g ≤ g + 65536 := Nat.le_add_right _ _
  have r1 := eight_times_le_E1 (OpSubgroupStructure.tower_one_lower_bound g) hg
  have w_of_EE_identity := (euler_function_upper_bounds (D := truncated_composition_in_kernel g) ((OpSubgroupStructure.tower_one_lower_bound g).E 1) (le_R_implies_le_E 1 hg) (by omega)).1
  rw [E_add_cancel] at w_of_EE_identity
  exact ⟨h_mu_property.compatible_structure_canonical_family, ⟨one_div_pos.2 (Nat.cast_pos.2 (positivity_siegel_theta_bound_2 g)), fun τ hτ => (h_mu_property.red.1 τ hτ).imp fun γ h => h_mu_property.red.2.1 _ h⟩,
    h_mu_property.base, ⟨_, Nat.cast_pos.2 (Nat.succ_pos _), number_field_height_bounds.main_siegel_lemma (positivity_siegel_theta_bound_2 g) (w_of_EE_identity.trans h.le) le_rfl⟩, h_mu_property.p_adic_main_theorem⟩

theorem property_for_k_ge_5 (h : euler_bound_universal_statement) {k : ℕ} (hk : 5 ≤ k) : theta_series_lie_algebra.existence_of_cover k := fun g M l =>
  ⟨_, _, good_pair_existence_euler_bound_properties (l.mono (by omega) le_rfl) (h g M (l.mono hk le_rfl))⟩

theorem lw_property_from_characterization (h : euler_bound_universal_statement) (hq : ∀ g M, 0 < M → ∀ T, T ∈ all_valid_partitions_finset g M ↔ number_theoretic_transfer.covering_set_property T) {g M : ℕ} (l : OpSubgroupStructure 6 g M)
    (lc : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.bounded_degree_property_height_bounds_and_theta_series_approximation (g + g) M) : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.Lw g M := by
  have k : ∀ G, OpSubgroupStructure 5 G M → ∃ c 𝒯, theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ number_theoretic_transfer.covering_set_property U := fun G l =>
    ⟨_, _, good_pair_existence_euler_bound_properties (l.mono (by norm_num) le_rfl) (h G M l), hq G M l.1⟩
  refine ⟨(h g M (l.mono (by norm_num) le_rfl)).dvd, ?_, lc⟩
  rintro G (rfl | rfl)
  exacts [k _ (l.mono (by norm_num) le_rfl), k _ l.doubling]

structure correlation_vanishing_condition (k : ℕ) : Prop where
  good : theta_series_lie_algebra.existence_of_cover k
  simultaneous_vanishing_point : theta_series_lie_algebra.existence_of_symmetric_decomposition_theta_series_lie_algebra k
  alg : theta_series_lie_algebra.spectral_and_dimension_conditions k
  pair : theta_series_lie_algebra.condition_multivariate_polynomial_vanishing k
  as : theta_series_lie_algebra.condition_analytic_nonvanishing_bound k
  partial_sum_mul_element : theta_series_lie_algebra.condition_lie_ideal_decomposition k
  iterated_99_composition : theta_series_lie_algebra.condition_derivative_vanishing_criterion k
  cons_vector_def : theta_series_lie_algebra.condition_group_action_invariance k
  irreducible_not_divides_linear_form : theta_series_lie_algebra.condition_constant_order_vanishing k
  valuation_root_prop : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.condition_valuation_and_root_space_property k

theorem G_property_n_plus_one (h : euler_bound_universal_statement) (c : good_uniformization_hypotheses.Core) (m : good_uniformization_hypotheses.presentation_data_descent_data_frobenius_lifting) (G : theta_series_lie_algebra.composite_prop_bundle) (l : theta_series_lie_algebra.symplectic_orbit_axioms_bundle) (k : theta_series_lie_algebra.transcendence_rank_axioms_bundle) (b : theta_series_lie_algebra.frobenius_lift_theta_axioms_bundle) {n : ℕ}
    (hn : 5 ≤ n) : correlation_vanishing_condition (n + 1) :=
  have go := property_for_k_ge_5 h (hn.trans n.le_succ)
  have al := theta_series_lie_algebra.C.main_property_symmetric_algebra_coefficients G l b.hB1 go b.ps_val_galois b.sigma_invariance b.galois_equivariance b.density_of_good_elements b.orbit_separation b.transc_rank_props
  have fa := theta_series_lie_algebra.good_uniformization_hypotheses.combined_conclusions_from_main_hypothesis theta_series_lie_algebra.good_uniformization_hypotheses.row_at_label (theta_series_lie_algebra.good_uniformization_hypotheses.automorphism_property_from_embedding_extension c m G l k b) go
  have ju := theta_series_lie_algebra.main_construction_step_theta_series_lie_algebra G l k b (theta_series_lie_algebra.good_uniformization_hypotheses.and_for_large_k c m G l k b).1 go al fa.1
  have cons_vector_def := theta_series_lie_algebra.property_theta_series_lie_algebra_3 G l b go al
  ⟨go, theta_series_lie_algebra.C.property_symmetric_algebra_coefficients G l b.hB1 go b.ps_val_galois b.orbit_separation, al, theta_series_lie_algebra.C.successor_property G l b.hB1 (property_for_k_ge_5 h hn) b.ps_val_galois b.galois_equivariance b.orbit_separation, fa.1, fa.2,
    ju, cons_vector_def, theta_series_lie_algebra.property_transfer_theta_series_lie_algebra G l b go ju cons_vector_def, theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K.base_case_property_valuation_height_approximation _⟩

end good_triples_height.G
