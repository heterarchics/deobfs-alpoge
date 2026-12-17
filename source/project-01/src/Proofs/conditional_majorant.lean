import Proofs.witt_vector_basis_decomp

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace membership_of_shifted_vectors
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : graded_system D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem eq_G (ok : density_condition_good_points_density p (norm_tuple U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.shifted_embedding_minus (norm_tuple U) lam ι (linear_form_shift (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m) k) = S.G (norm_tuple U) (m + 1) k (G_composition ι (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m)) := by
  rw [S.fg_s_implies_s_eq (component_is_fg _ k), S.lift_of_component ok.pf holds_for_l hk]

theorem in_set (ok : density_condition_good_points_density p (norm_tuple U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι i} (S.shifted_embedding_minus (norm_tuple U) lam ι (linear_form_shift (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m) k)) := by
  rw [eq_G S ok ι i hk]
  exact ((S.S_G_is ok.pf hk).eqv.holds_operator_norm_indicator_properties zmod_nat_indep).atom_in_empty_support (depends_on_special_element (Finset.mem_singleton_self _))

end membership_of_shifted_vectors

theorem instance_witt_vector_advanced_properties_3 : membership_of_shifted_vectors := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨membership_of_shifted_vectors.in_set S ok ι i hk, ?_⟩
  rw [card_product_bound_T, ← succ_eq_span_singleton_module_map_teichmuller_2]
  exact membership_of_shifted_vectors.in_set S ok ι i le_rfl

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
