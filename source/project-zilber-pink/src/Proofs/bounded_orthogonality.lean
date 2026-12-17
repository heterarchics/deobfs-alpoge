module
public import Proofs.field_structure_predicates
public import Proofs.lattice_eval_orthogonal
public import Proofs.finset_sum_pair_ops

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem top_is_bounded {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (B : partition_block) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top W) (B.neg_2 W) := by
  show B.top W ⊞₂ B.neg_2 W = 0
  rw [op_commutativity]
  exact modular_pair_constructions.add_top_eq_zero B

theorem bounded_set_closed_under_addition {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (B : partition_block) {y y' : W.M.F}
    (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top W) (B.neg_2 W) y) (hy' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top W) (B.neg_2 W) y') :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top W) (B.neg_2 W) (y ⊞₂ y') :=
  (top_is_bounded W B).between_add_closed hy hy'

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
