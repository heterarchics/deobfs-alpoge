import Proofs.padic_height_step_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.compatible_shift_sequences
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting)

def card_ge_three_bound {A : adelic_structure} (q : Nat.Primes) (z x : A.M.F) : ℝ := (A.pl q).b z ((A.pl q).nonunit_iff_has_zero x) - inner_product_def x.shift_by_neg_mean z.shift_by_neg_mean

def equivariant_pair_congruence : Prop := ∀ (A : adelic_structure) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
  relation_path_of_length.truncated_log_weighted_sum A m φ (act_on_subgroup A g U) (act_on_subgroup A g U') = relation_path_of_length.truncated_log_weighted_sum A m φ U U'

def ideal_dimension_formula : Prop := ∀ (A : adelic_structure) (q : Nat.Primes) (x Θ T : A.M.F),
  (A.pl q).b T ((A.pl q).nonunit_iff_has_zero x) + inner_product_def T.shift_by_neg_mean Θ.shift_by_neg_mean - hermitian_norm T.shift_by_neg_mean * √(2 * card_ge_three_bound q Θ x) ≤ (A.pl q).b T ((A.pl q).nonunit_iff_has_zero (x ⊞₂ Θ))

def scaled_convexity_bound : Prop := ∀ (A : adelic_structure) (_ : entropy_structure A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.finite_step_range_condition w → A.finite_step_range_condition Θ →
  matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations w R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations Θ R → 0 < N →
  card_ge_three_bound q (m • Θ) (m • w) ≤ m * (A.mod_index q ((N : ℝ≥0) • w) Θ + m * hermitian_norm Θ.shift_by_neg_mean ^ 2 / (2 * N))

def eigenvalue_invariance_implies_subspace_containment_group_action_invariance_2 : Prop := main_rank_bound → pigeonhole_height_bound_height_comparison_framework
def implication_chain_to : Prop := zero_sum_existence → pigeonhole_height_bound_height_comparison_framework → existence_of_good_step

structure conclusion_hypotheses : Prop where
  main_result_104 : existence_of_good_step
  t1 : analytic_diophantine_approximation
  t2 : iterated_tower_bounds
  bound_on_bind_one_pow_height_bound_parameters : approximation_hypotheses_valuation_definitions
  symplectic_action_implies_matrix_en : diophantine_approximation_and_covering
  height_decrease_and_nor_bound_conclusion : polynomial_pairing
  relation_implies_algebraicity_lie_lattice_entry_bounds : polynomial_nor_bound
  t8 : equivariant_pair_congruence
  g1 : ideal_dimension_formula
  g2 : scaled_convexity_bound

theorem assemble_main_structure (c1 : zero_sum_existence) (c2 : main_rank_bound) (shifted_cl_index : eigenvalue_invariance_implies_subspace_containment_group_action_invariance_2) (main_result_104 : implication_chain_to) (t1 : analytic_diophantine_approximation) (t2 : iterated_tower_bounds) (bound_on_bind_one_pow_height_bound_parameters : approximation_hypotheses_valuation_definitions) (symplectic_action_implies_matrix_en : diophantine_approximation_and_covering) (height_decrease_and_nor_bound_conclusion : polynomial_pairing) (relation_implies_algebraicity_lie_lattice_entry_bounds : polynomial_nor_bound)
    (t8 : equivariant_pair_congruence) (g1 : ideal_dimension_formula) (g2 : scaled_convexity_bound) : conclusion_hypotheses :=
  ⟨main_result_104 c1 (shifted_cl_index c2), t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion, relation_implies_algebraicity_lie_lattice_entry_bounds, t8, g1, g2⟩

end bounded_height_framework_2.E.compatible_shift_sequences
