import Proofs.sieve_approximation_implications
import Proofs.degree_truncation_shift
import Proofs.height_tuple_existence
import Proofs.prime_log_partition_bounds

open scoped NNReal BigOperators
namespace bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.transcendence_height_bounds
open bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

theorem transfer : transcendence_height_bounds := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨successor_x, ly, dyadic_divisibility⟩ := hy
  obtain ⟨h_exists_5, h_triple_obtain, hy_third_component⟩ := hy'
  set B : Finset Nat.Primes := S.W.filter fun P => S.η < A.mod_index P y y' with hB
  have hsum := entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments.height_subadditivity_with_prime_correction d S.hA S.one_le successor_x h_exists_5 ly h_triple_obtain B
  have hD0 := d.depth_nonnegative (successor_x.box h_exists_5)
  have hη := S.h_eta_pos_3
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.mod_index P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := entropy_decomposition_determinant.measure_minkowski_constructions.prime_log_partition_bounds.log_prime_at_least_half_prime_log_partition_bounds_2 P.2
    nlinarith
  refine ⟨B, ?_, fun P hP theta_in_nonunits => ?_⟩
  · unfold chain_threshold_structure.sieve_constant
    rw [le_div_iff₀ hη]
    nlinarith
  · have hc : A.mod_index P y y' ≤ S.η := not_lt.1 fun h => theta_in_nonunits (Finset.mem_filter.2 ⟨hP, h⟩)
    have my := bounded_iff.2 ly
    have measurable_p_y := bounded_iff.2 h_triple_obtain
    obtain ⟨h1, h2⟩ := d.approximation_error_bound_height_and_prime_bounds one_pos successor_x h_exists_5 my measurable_p_y P
    have c0 := adelic_structure.nonneg_three_step_matrix_construction_2 P y y'
    have r_nonneg : (0 : ℝ) ≤ S.cubic_rational_function_identity := Nat.cast_nonneg _
    have h_eta_nonneg : 0 ≤ 8 * (S.cubic_rational_function_identity : ℝ) * S.η := by positivity
    have pred_trace : S.trace_and_rank_formula ^ 2 = 8 * (S.cubic_rational_function_identity : ℝ) * S.η := Real.sq_sqrt h_eta_nonneg
    have h_sqrt_nonneg_2 : 0 ≤ S.trace_and_rank_formula := Real.sqrt_nonneg _
    have key : 8 * (S.cubic_rational_function_identity : ℝ) * A.mod_index P y y' ≤ 8 * (S.cubic_rational_function_identity : ℝ) * S.η := by gcongr
    have h2' := h2
    simp only [normed_smul_metric_space.inner_product_form, adelic_structure.map_preserves_lattice_configuration_box_element_4] at h2'
    have d0 := dist_nonneg (x := A.res_functorial_map P y) (y := A.res_functorial_map P y')
    have d1 := dist_nonneg (x := y) (y := y')
    refine ⟨hc, ?_, ?_, ?_⟩
    · calc dist (A.res_functorial_map P (y ⊞₂ y')) (A.res_functorial_map P y ⊞₂ A.res_functorial_map P y')
          = √(dist (A.res_functorial_map P (y ⊞₂ y')) (A.res_functorial_map P y ⊞₂ A.res_functorial_map P y') ^ 2) := (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(8 * (S.cubic_rational_function_identity : ℝ) * S.η) := Real.sqrt_le_sqrt (h1.trans key)
        _ = S.trace_and_rank_formula := rfl
    · have hsq : dist y y' ^ 2 ≤ dist (A.res_functorial_map P y) (A.res_functorial_map P y') ^ 2 + S.trace_and_rank_formula ^ 2 := by nlinarith
      nlinarith [mul_nonneg d0 h_sqrt_nonneg_2]
    · nlinarith

theorem main_implication_result_transcendence_transfer_implications : prop_implication_4 := fun _ _ => transfer

end bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.transcendence_height_bounds
