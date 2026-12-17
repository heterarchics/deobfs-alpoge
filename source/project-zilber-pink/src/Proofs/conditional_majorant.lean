import Proofs.witt_vector_basis_decomp

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace membership_of_shifted_vectors
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem eq_G (ok : base_change_data p (indicator_nnreal_module_map_teichmuller U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m) k) = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) k (theta_specialization ι (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m)) := by
  rw [S.fg_case_simplifies (is_fg_module_map_teichmuller_3 _ k), S.constructed_object_at_coordinate_equals_G ok.pf single_finsupp_is_initial_value hk]

theorem in_set (ok : base_change_data p (indicator_nnreal_module_map_teichmuller U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι i} (S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m) k)) := by
  rw [eq_G S ok ι i hk]
  exact ((S.G_satisfies_property ok.pf hk).eqv.span_implies teichmuller_nat_is_unit).indep_implies_determined (dep_on_indexed_element (Finset.mem_singleton_self _))

end membership_of_shifted_vectors

theorem instance_witt_vector_advanced_properties_3 : membership_of_shifted_vectors := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨membership_of_shifted_vectors.in_set S ok ι i hk, ?_⟩
  rw [closure_transfer_across_spans, ← succ_eq_span_singleton_module_map_teichmuller_3]
  exact membership_of_shifted_vectors.in_set S ok ι i le_rfl

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
