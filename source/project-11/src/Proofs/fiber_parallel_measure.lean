module

public import Proofs.approximation_extension_bound
public import Proofs.antitone_translation_bound
public import Proofs.compatible_subgroup
public import Proofs.weighted_sum_tendsto
import Proofs.three_point_approximation
import Proofs.fibre_parallel_approximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem separated_frobenius_compatible.exists_extension_of_finite_sub {L : OnePoint K → weight_support_and_adic_conditions M} (hL : separated_frobenius_compatible p L) (ha : vanishing_on_special_points p L) (j : ℕ) :
    ∃ S : sl2_compatible_structure M, (∀ y, triple_collinearity L y → ∀ a, S.filter_structure_shift_lift_convexity (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.one_point_to_flag (onepoint_embedding_zmodp_to_k p s)) (L (onepoint_embedding_zmodp_to_k p s)) ≤ 3 / 2 * √M.top_val / p ^ j :=
  fibre_parallel_approximation.exists_extension_of_finite_sub p hL ha j

private theorem exact_fibre_parallel_condition_on_galois_stable_set (S : sl2_compatible_structure M) : fibre_parallel_approximation.exact_fibre_parallel_condition p S.one_point_to_flag {y | ∀ a, S.filter_structure_shift_lift_convexity (y.step a)} :=
  ⟨S.wick_reindex_composition p, fun _ hy _ _ ne => have ne' := (onepoint_embedding_zmodp_to_k p).injective.ne ne
    (S.distinct_points_have_distinct_images ne').mirror_eq_alternate_char.1 fun a => S.distinct_points_separated (hy a) ne'⟩

private theorem measure_eq_under_conditions {L : OnePoint K → weight_support_and_adic_conditions M} (hL : separated_frobenius_compatible p L) (ha : vanishing_on_special_points p L) :
    fibre_parallel_approximation.exact_fibre_parallel_condition p L {y | triple_collinearity L y} := by
  refine .integral_convergence_criterion fun ε hε => ?_
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim := (tendsto_pow_atTop_atTop_of_one_lt one_lt).const_div_atTop (3 / 2 * √M.top_val)
  obtain ⟨j, hj⟩ := (lim.eventually_le_const hε).exists
  obtain ⟨S, upper_range_set_is_closed, of_target⟩ := hL.exists_extension_of_finite_sub p ha j
  exact (((exact_fibre_parallel_condition_on_galois_stable_set p S).mono upper_range_set_is_closed).exact_fibre_parallel_scale_inverse j).approx fun s => (of_target s).trans hj

private theorem measure_eq_under_single_condition (hM : M.top_val = 1) {L : OnePoint K → weight_support_and_adic_conditions M} (hL : separated_frobenius_compatible p L) :
    fibre_parallel_approximation.exact_fibre_parallel_condition p L {y | triple_collinearity L y} := by
  refine .integral_convergence_criterion fun ε hε => ?_
  obtain ⟨M', φ, hφ, L', hL', ha, of_target, eval_with_bound⟩ := hL.approximation_extension_with_distance_bound p hM hε
  have h_fibre_parallel_exact : fibre_parallel_approximation.exact_fibre_parallel_condition p L' (finite_strict_complete_distance.cone_maps_to_cone φ hφ '' {y | triple_collinearity L y}) :=
    (measure_eq_under_conditions p hL' ha).mono (Set.forall_mem_image.2 eval_with_bound)
  exact (h_fibre_parallel_exact.approx (L := fun v => finite_strict_complete_distance.cone_maps_to_cone φ hφ (L v)) of_target).approx_fibre_parallel_map

theorem measure_decomposition_over_finset (hM : M.top_val = 1) {L : OnePoint K → weight_support_and_adic_conditions M} (hL : separated_frobenius_compatible p L) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → weight_support_and_adic_conditions M) (hy : ∀ v ∈ C, triple_collinearity L (y (onepoint_embedding_zmodp_to_k p v))) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (onepoint_embedding_zmodp_to_k p v) = ω v) (s : OnePoint (ZMod p)) :
    limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => w v • L v ⊞₂ y v) (onepoint_embedding_zmodp_to_k p s) =
      limit_delta C ω • L (onepoint_embedding_zmodp_to_k p (stabilization_map_probabilistic_independence_bounds_2 C ω s)) ⊞₂ limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) y (onepoint_embedding_zmodp_to_k p s) :=
  (measure_eq_under_single_condition p hM hL).fibre C y hy ω w hw s
end entropy_decomposition_determinant.probabilistic_independence_bounds
