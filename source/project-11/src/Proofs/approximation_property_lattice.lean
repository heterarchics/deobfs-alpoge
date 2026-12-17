import Proofs.siegel_lattice_approximation
import Proofs.degree_truncation_shift
import Proofs.height_tuple_existence
import Proofs.prime_log_partition_bounds

namespace multivariate_polynomial_homogeneous.lattice_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

def approximation_property_lattice_approximation : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (y y' : A.M.F), S.is_meet_generated y → S.is_meet_generated y' →
    S.def_finite_exception_set S.alpha_real_definition fun P => A.Sub_scaled P y y' ≤ S.η ∧
      dist (A.res_functorial_map P (y ⊞₂ y')) (A.res_functorial_map P y ⊞₂ A.res_functorial_map P y') ≤ S.beta_real_definition ∧
      dist y y' ≤ dist (A.res_functorial_map P y) (A.res_functorial_map P y') + S.beta_real_definition ∧
      inner_product_form (A.res_functorial_map P y) (A.res_functorial_map P y') ≤ inner_product_form y y' + S.beta_real_definition ^ 2 / 2

theorem approximation_property_proof : approximation_property_lattice_approximation := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨successor_x, ly, h_d_eq_eval⟩ := hy
  obtain ⟨h_exists_3, h_triple_obtain, h_dual_alg_eq⟩ := hy'
  set B : Finset Nat.Primes := S.prime_count_in_range.filter fun P => S.η < A.Sub_scaled P y y'
  have hsum := growth_sequence_moments.height_subadditivity_with_prime_correction d S.height_basic_properties_hold S.sum_abs_ge_one successor_x h_exists_3 ly h_triple_obtain B
  have hD0 := d.depth_nonnegative (successor_x.box h_exists_3)
  have hη := S.h_eta_pos_3
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.Sub_scaled P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := def_finite_exception_set.log_prime_at_least_half_prime_log_partition_bounds_2 P.2
    nlinarith
  refine ⟨B, ?_, fun P hP theta_in_nonunits => ?_⟩
  · unfold siegel_lemma_data_multivariate_polynomial_homogeneous.alpha_real_definition
    rw [le_div_iff₀ hη]
    nlinarith
  have hc : A.Sub_scaled P y y' ≤ S.η := not_lt.1 fun h => theta_in_nonunits (Finset.mem_filter.2 ⟨hP, h⟩)
  obtain ⟨h1, h2⟩ := d.approximation_error_bound_height_and_prime_bounds one_pos successor_x h_exists_3 (bounded_iff.2 ly) (bounded_iff.2 h_triple_obtain) P
  have c0 := adelic_structure.nonneg_three_step_matrix_construction_2 P y y'
  have h_eta_nonneg : 0 ≤ 8 * (S.sum_abs_finset : ℝ) * S.η := by positivity
  have pred_trace : S.beta_real_definition ^ 2 = 8 * (S.sum_abs_finset : ℝ) * S.η := Real.sq_sqrt h_eta_nonneg
  have h_sqrt_nonneg_2 : 0 ≤ S.beta_real_definition := Real.sqrt_nonneg _
  have key : 8 * (S.sum_abs_finset : ℝ) * A.Sub_scaled P y y' ≤ 8 * (S.sum_abs_finset : ℝ) * S.η := by gcongr
  simp only [normed_smul_metric_space.inner_product_form, adelic_structure.map_preserves_lattice_configuration_box_element_4] at h2
  have d0 := dist_nonneg (x := A.res_functorial_map P y) (y := A.res_functorial_map P y')
  refine ⟨hc, Real.le_sqrt_of_sq_le (h1.trans key), ?_, ?_⟩
  · have hsq : dist y y' ^ 2 ≤ dist (A.res_functorial_map P y) (A.res_functorial_map P y') ^ 2 + S.beta_real_definition ^ 2 :=
      by nlinarith
    nlinarith [mul_nonneg d0 h_sqrt_nonneg_2]
  · simp only [normed_smul_metric_space.inner_product_form, adelic_structure.map_preserves_lattice_configuration_box_element_4]
    nlinarith

end multivariate_polynomial_homogeneous.lattice_approximation
