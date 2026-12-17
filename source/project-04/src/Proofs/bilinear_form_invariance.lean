import Proofs.padic_height_step_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.compatible_shift_sequences
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)

def to_lex_ordering {A : adelic_structure} (q : Nat.Primes) (z x : A.M.F) : ℝ := (A.pl q).b z ((A.pl q).scale_selection x) - inner_product_form x.shift_by_neg_mean z.shift_by_neg_mean

def equivariant_pair_congruence : Prop := ∀ (A : adelic_structure) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
  polynomial_conditions_structure.truncated_log_weighted_sum A m φ (witt_vector_main_existence A g U) (witt_vector_main_existence A g U') = polynomial_conditions_structure.truncated_log_weighted_sum A m φ U U'

def wronskian_valuation_bounds : Prop := ∀ (A : adelic_structure) (q : Nat.Primes) (x Θ T : A.M.F),
  (A.pl q).b T ((A.pl q).scale_selection x) + inner_product_form T.shift_by_neg_mean Θ.shift_by_neg_mean - norm_from_origin T.shift_by_neg_mean * √(2 * to_lex_ordering q Θ x) ≤ (A.pl q).b T ((A.pl q).scale_selection (x ⊞₂ Θ))

def scaled_convexity_bound : Prop := ∀ (A : adelic_structure) (_ : entropy_structure A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.finite_step_range_condition w → A.finite_step_range_condition Θ →
  matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations w R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations Θ R → 0 < N →
  to_lex_ordering q (m • Θ) (m • w) ≤ m * (A.mod_index q ((N : ℝ≥0) • w) Θ + m * norm_from_origin Θ.shift_by_neg_mean ^ 2 / (2 * N))

def eigenvalue_invariance_implies_subspace_containment_group_action_invariance_2 : Prop := galois_ring_of_integers → pigeonhole_height_bound_height_comparison_framework
def implication_chain_to : Prop := spectrum_map_composition → pigeonhole_height_bound_height_comparison_framework → existence_of_good_step

structure main_conjunction_structure : Prop where
  main_result_101 : existence_of_good_step
  t1 : analytic_diophantine_approximation
  t2 : iterated_tower_bounds
  bound_on_bind_one_pow_lie_lattice_entry_bounds : approximation_hypotheses_valuation_definitions
  symplectic_action_implies_matrix_en : diophantine_approximation_and_covering
  height_decrease_and_nor_bound_conclusion : polynomial_pairing
  relation_implies_algebraicity_lie_lattice_entry_bounds : valuation_power_ratio
  t8 : equivariant_pair_congruence
  g1 : wronskian_valuation_bounds
  g2 : scaled_convexity_bound

theorem assemble_main_structure (c1 : spectrum_map_composition) (c2 : galois_ring_of_integers) (shifted_cl_index : eigenvalue_invariance_implies_subspace_containment_group_action_invariance_2) (main_result_101 : implication_chain_to) (t1 : analytic_diophantine_approximation) (t2 : iterated_tower_bounds) (bound_on_bind_one_pow_lie_lattice_entry_bounds : approximation_hypotheses_valuation_definitions) (symplectic_action_implies_matrix_en : diophantine_approximation_and_covering) (height_decrease_and_nor_bound_conclusion : polynomial_pairing) (relation_implies_algebraicity_lie_lattice_entry_bounds : valuation_power_ratio)
    (t8 : equivariant_pair_congruence) (g1 : wronskian_valuation_bounds) (g2 : scaled_convexity_bound) : main_conjunction_structure :=
  ⟨main_result_101 c1 (shifted_cl_index c2), t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion, relation_implies_algebraicity_lie_lattice_entry_bounds, t8, g1, g2⟩

end bounded_height_framework.E.compatible_shift_sequences
