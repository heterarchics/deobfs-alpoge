module
public import Proofs.rat_integral_functional

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

theorem field_step_map_identity {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {q : K × K}
    (hq : q ≠ 0) (j : ℕ) :
    (D.mk_step_function_data.support_pair q).step ((D.total_rank_sum : ℝ) - j) = (D.full_convolution_bound (j + 1) (j + 1)).map (matrix_step_filtration_foundations.row_vector_from_pair q (j + 1)) := by
  have hidx : D.top_index ((D.total_rank_sum : ℝ) - j) = j + 1 := by
    unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.top_index
    have hc : ⌈((D.total_rank_sum : ℝ) - (j : ℝ))⌉ = (D.total_rank_sum : ℤ) - j := by
      rw [show ((D.total_rank_sum : ℝ) - (j : ℝ)) = (((D.total_rank_sum : ℤ) - j : ℤ) : ℝ) by push_cast; ring]
      exact Int.ceil_intCast _
    rw [hc]
    omega
  change (D.make_bound_element (D.top_index ((D.total_rank_sum : ℝ) - j))).support_pair q = _
  rw [D.div_pow_map_eq_map _ hq, hidx]

end additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay
