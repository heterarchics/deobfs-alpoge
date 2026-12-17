import Proofs.witt_vector_basis_decomp

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

private theorem dense_submodule_scalar_action_identity {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_function_structure D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam) (ι : ℕ ↪ ℕ) (h : exists_renaming_subgroup) {a : finsupp_zmod_p_pow p m} (ha : is_initial_value a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element a j) = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) j (loc_rename h (teichmuller_rep_eval ι a)) := by
  rw [S.fg_s_implies_s_eq (component_is_fg a j), S.lift_of_component ok.pf ha hj, (S.S_G_is ok.pf hj).eqv h _ (single_eval_is_measurable ha)]

theorem trivial_consequence : equivariant_shift_consistency := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj frame_derivative_formula
  rw [dense_submodule_scalar_action_identity S ok ι h ha hj, frame_derivative_formula]
  exact ((one_smul _ _).symm.trans (dense_submodule_scalar_action_identity S ok ι 1 ha' hj)).symm

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
