import Proofs.padic_height_step_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)

def to_lex_ordering {A : matroid_structure_entropy_decomposition_determinant_3} (q : Nat.Primes) (z x : A.M.F) : ℝ := (A.pl q).b z ((A.pl q).nonunit_iff_valuation_lt_one x) - fin_sum_inclusion x.is_rat_of z.is_rat_of

def equivariant_pair_congruence : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
  relation_path_of_length.truncated_log_weighted_sum A m φ (act_on_subgroup A g U) (act_on_subgroup A g U') = relation_path_of_length.truncated_log_weighted_sum A m φ U U'

def h_main_conjunction : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (q : Nat.Primes) (x Θ T : A.M.F),
  (A.pl q).b T ((A.pl q).nonunit_iff_valuation_lt_one x) + fin_sum_inclusion T.is_rat_of Θ.is_rat_of - p_adic_norm_formula T.is_rat_of * √(2 * to_lex_ordering q Θ x) ≤ (A.pl q).b T ((A.pl q).nonunit_iff_valuation_lt_one (x ⊞₂ Θ))

def scaled_convexity_bound : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (_ : entropy_structure A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.finite_step_range_condition w → A.finite_step_range_condition Θ →
  matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations w R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations Θ R → 0 < N →
  to_lex_ordering q (m • Θ) (m • w) ≤ m * (A.vec_single_of_vanishing q ((N : ℝ≥0) • w) Θ + m * p_adic_norm_formula Θ.is_rat_of ^ 2 / (2 * N))

def eigenvalue_invariance_implies_subspace_containment_group_action_invariance_2 : Prop := main_rank_bound → functor_preserves_fn
def implication_chain_to : Prop := zero_sum_existence → functor_preserves_fn → functor_preserves_tg

structure main_conjunction_structure : Prop where
  main_result_final : functor_preserves_tg
  t1 : analytic_diophantine_approximation
  t2 : iterated_tower_bounds
  sum_bounded_by_next_growth : irreducible_triple_structure
  opaque_implication_3 : diophantine_approximation_and_covering
  implies_four_properties : polynomial_pairing
  implies_conjunction_of_properties : polynomial_nor_bound
  t8 : equivariant_pair_congruence
  g1 : h_main_conjunction
  g2 : scaled_convexity_bound

theorem assemble_main_structure (c1 : zero_sum_existence) (c2 : main_rank_bound) (linear_bound_coefficient : eigenvalue_invariance_implies_subspace_containment_group_action_invariance_2) (main_result_final : implication_chain_to) (t1 : analytic_diophantine_approximation) (t2 : iterated_tower_bounds) (sum_bounded_by_next_growth : irreducible_triple_structure) (opaque_implication_3 : diophantine_approximation_and_covering) (implies_four_properties : polynomial_pairing) (implies_conjunction_of_properties : polynomial_nor_bound)
    (t8 : equivariant_pair_congruence) (g1 : h_main_conjunction) (g2 : scaled_convexity_bound) : main_conjunction_structure :=
  ⟨main_result_final c1 (linear_bound_coefficient c2), t1, t2, sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties, implies_conjunction_of_properties, t8, g1, g2⟩

end bounded_height_framework.E.global_zeta_properties
