module

public import Proofs.witt_vector_shift
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.zmod_gauss_sum_decomposition_2
public import Proofs.convex_cone_partial_sums
public import Proofs.finitely_generated_submodule

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace membership_of_shifted_vectors
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem eq_G (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.modular_filter_def (combined_subspace U) lam ι (span_scaled_element (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m) k) = S.G (combined_subspace U) (m + 1) k (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) := by
  rw [S.fg_case_simplifies (is_fg_module_map_teichmuller_3 _ k), S.constructed_object_at_coordinate_equals_G ok.pf elements_satisfy_condition hk]

theorem in_set (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι i} (S.modular_filter_def (combined_subspace U) lam ι (span_scaled_element (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m) k)) := by
  rw [eq_G S ok ι i hk]
  exact ((S.G_satisfies_property ok.pf hk).eqv.span_implies v_d_is_independent_set).indep_implies_determined (dep_on_indexed_element (Finset.mem_singleton_self _))

end membership_of_shifted_vectors

theorem instance_witt_vector_advanced_properties_3 : membership_of_shifted_vectors := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨membership_of_shifted_vectors.in_set S ok ι i hk, ?_⟩
  rw [q0_pow_2b_minus_1, ← span_scaled_succ_eq_span]
  exact membership_of_shifted_vectors.in_set S ok ι i le_rfl

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
