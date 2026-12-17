import Proofs.witt_vector_basis_decomp

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

private theorem dense_submodule_scalar_action_identity {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : base_change_data p (indicator_nnreal_module_map_teichmuller U) lam) (ι : ℕ ↪ ℕ) (h : exists_renaming_subgroup) {a : localization_at_prime_derivation_existence_localization p m} (ha : is_initial_value a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (height_inv_real_le_two a j) = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) j (loc_action h (theta_specialization ι a)) := by
  rw [S.fg_case_simplifies (is_fg_module_map_teichmuller_3 a j), S.constructed_object_at_coordinate_equals_G ok.pf ha hj, (S.G_satisfies_property ok.pf hj).eqv h _ (coordinate_of_element_is_polynomial ha)]

theorem trivial_consequence : equivariant_shift_consistency := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj boolean_component_weight
  rw [dense_submodule_scalar_action_identity S ok ι h ha hj, boolean_component_weight]
  exact ((one_smul _ _).symm.trans (dense_submodule_scalar_action_identity S ok ι 1 ha' hj)).symm

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
