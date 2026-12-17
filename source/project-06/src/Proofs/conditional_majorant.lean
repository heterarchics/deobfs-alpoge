import Proofs.witt_vector_basis_decomp

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace membership_of_shifted_vectors
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_function_structure D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem eq_G (ok : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m) k) = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) k (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) := by
  rw [S.fg_s_implies_s_eq (component_is_fg _ k), S.lift_of_component ok.pf holds_for_l hk]

theorem in_set (ok : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι i} (S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m) k)) := by
  rw [eq_G S ok ι i hk]
  exact ((S.S_G_is ok.pf hk).eqv.holds_operator_norm_indicator_properties zmod_nat_indep).atom_in_empty_support (depends_on_special_element (Finset.mem_singleton_self _))

end membership_of_shifted_vectors

theorem instance_witt_vector_advanced_properties_3 : membership_of_shifted_vectors := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨membership_of_shifted_vectors.in_set S ok ι i hk, ?_⟩
  rw [to_subspace_family, ← succ_eq_span_singleton_module_map_teichmuller_2]
  exact membership_of_shifted_vectors.in_set S ok ι i le_rfl

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
