import Proofs.sieve_approximation_implications
import Proofs.step_function_degree_bounds
import Proofs.height_control_approximation
import Proofs.prime_log_partition_bounds

open scoped NNReal BigOperators
namespace bounded_height_framework.E.structure_lt_m.polynomial_function_family.transcendence_height_bounds
open bounded_height_framework.E bounded_height_framework.E.structure_lt_m entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

theorem transfer : transcendence_height_bounds := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨successor_x, ly, dyadic_divisibility⟩ := hy
  obtain ⟨h_exists_3, h_triple_obtain, hy_third_component⟩ := hy'
  set B : Finset Nat.Primes := S.W.filter fun P => S.η < A.vec_single_of_vanishing P y y' with hB
  have hsum := entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments.subadditivity_with_prime_correction d S.hA S.one_le successor_x h_exists_3 ly h_triple_obtain B
  have hD0 := d.D_nonneg_witness_weighted_valuation (successor_x.box h_exists_3)
  have hη := S.h_eta_pos_3
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.vec_single_of_vanishing P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := entropy_decomposition_determinant.measure_minkowski_constructions.small_primes_log_sum_bound.log_lower_bound_theta_series_quadratic_forms P.2
    nlinarith
  refine ⟨B, ?_, fun P hP theta_in_nonunits => ?_⟩
  · unfold chain_threshold_structure.sieve_constant
    rw [le_div_iff₀ hη]
    nlinarith
  · have hc : A.vec_single_of_vanishing P y y' ≤ S.η := not_lt.1 fun h => theta_in_nonunits (Finset.mem_filter.2 ⟨hP, h⟩)
    have my := bounded_at_one_iff.2 ly
    have measurable_p_y := bounded_at_one_iff.2 h_triple_obtain
    obtain ⟨h1, h2⟩ := d.projection_distance_and_join_bound one_pos successor_x h_exists_3 my measurable_p_y P
    have c0 := matroid_structure_entropy_decomposition_determinant_3.nonneg_three_step_matrix_construction_2 P y y'
    have r_nonneg : (0 : ℝ) ≤ S.cubic_rational_function_identity := Nat.cast_nonneg _
    have h_eta_nonneg : 0 ≤ 8 * (S.cubic_rational_function_identity : ℝ) * S.η := by positivity
    have pred_trace : S.transpose_2 ^ 2 = 8 * (S.cubic_rational_function_identity : ℝ) * S.η := Real.sq_sqrt h_eta_nonneg
    have h_sqrt_nonneg_4 : 0 ≤ S.transpose_2 := Real.sqrt_nonneg _
    have key : 8 * (S.cubic_rational_function_identity : ℝ) * A.vec_single_of_vanishing P y y' ≤ 8 * (S.cubic_rational_function_identity : ℝ) * S.η := by gcongr
    have h2' := h2
    simp only [normed_smul_metric_space.fin_sum_inclusion, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4] at h2'
    have d0 := dist_nonneg (x := A.field_map P y) (y := A.field_map P y')
    have d1 := dist_nonneg (x := y) (y := y')
    refine ⟨hc, ?_, ?_, ?_⟩
    · calc dist (A.field_map P (y ⊞₂ y')) (A.field_map P y ⊞₂ A.field_map P y')
          = √(dist (A.field_map P (y ⊞₂ y')) (A.field_map P y ⊞₂ A.field_map P y') ^ 2) := (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(8 * (S.cubic_rational_function_identity : ℝ) * S.η) := Real.sqrt_le_sqrt (h1.trans key)
        _ = S.transpose_2 := rfl
    · have hsq : dist y y' ^ 2 ≤ dist (A.field_map P y) (A.field_map P y') ^ 2 + S.transpose_2 ^ 2 := by nlinarith
      nlinarith [mul_nonneg d0 h_sqrt_nonneg_4]
    · nlinarith

theorem main_implication_result_transcendence_transfer_implications : prop_implication_4 := fun _ _ => transfer

end bounded_height_framework.E.structure_lt_m.polynomial_function_family.transcendence_height_bounds
