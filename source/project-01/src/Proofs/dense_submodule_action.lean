import Proofs.witt_vector_basis_decomp

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

private theorem dense_submodule_scalar_action_identity {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : graded_system D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : density_condition_good_points_density p (norm_tuple U) lam) (ι : ℕ ↪ ℕ) (h : exists_renaming_subgroup) {a : localization_at_prime_derivation_existence_localization p m} (ha : is_initial_value a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.shifted_embedding_minus (norm_tuple U) lam ι (linear_form_shift a j) = S.G (norm_tuple U) (m + 1) j (loc_rename h (G_composition ι a)) := by
  rw [S.fg_s_implies_s_eq (component_is_fg a j), S.lift_of_component ok.pf ha hj, (S.S_G_is ok.pf hj).eqv h _ (single_eval_is_measurable ha)]

theorem trivial_consequence_2 : equivariant_shift_consistency := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj ratio_le_sum_cross
  rw [dense_submodule_scalar_action_identity S ok ι h ha hj, ratio_le_sum_cross]
  exact ((one_smul _ _).symm.trans (dense_submodule_scalar_action_identity S ok ι 1 ha' hj)).symm

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
