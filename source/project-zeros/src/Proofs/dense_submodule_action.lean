module

public import Proofs.witt_vector_shift
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.teichmuller_rep_linear_map

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

private theorem dense_submodule_scalar_action_identity {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (ι : ℕ ↪ ℕ) (h : exists_renaming_subgroup) {a : finsupp_zmod_p_pow p m} (ha : is_initial_value a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.modular_filter_def (combined_subspace U) lam ι (span_scaled_element a j) = S.G (combined_subspace U) (m + 1) j (loc_action h (teichmuller_rep_eval ι a)) := by
  rw [S.fg_case_simplifies (is_fg_module_map_teichmuller_3 a j), S.constructed_object_at_coordinate_equals_G ok.pf ha hj, (S.G_satisfies_property ok.pf hj).eqv h _ (coordinate_of_element_is_polynomial ha)]

theorem trivial_consequence : equivariant_shift_consistency := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj boolean_component_weight
  rw [dense_submodule_scalar_action_identity S ok ι h ha hj, boolean_component_weight]
  exact ((one_smul _ _).symm.trans (dense_submodule_scalar_action_identity S ok ι 1 ha' hj)).symm

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
