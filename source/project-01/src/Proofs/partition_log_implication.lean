import Proofs.weighted_approximation_bounds_3
import Proofs.lintegral_smooth_bounds
set_option autoImplicit false

open Metric Filter Topology bounded_height_framework_2.main_multivariable_approximation

namespace ideal_saturation_main_theorems

theorem lintegral_bounds_and_smooth_approximation.partition_log_bound (z : full_assumptions_bundle_extended) {n : ℕ} (m : ℕ) {Z : abelian_variety_data n} {W : complex_vector_main_multivariable_approximation n × ℂ → ℝ} (h : good_sequence_properties Z W) {ε : ℝ} (hε : 0 < ε) :
    Z.admissible_weight_bounded_integrable fun q => m * Real.log (max (W q) ε) := fun U t s => by
  have c := lintegral_bounds_and_smooth_approximation.continuous_scaled_log_max (h.2.2.1 U t s) m hε
  have wt : usc_locally_bounded_below U fun ξ => m * Real.log (max (W (ξ, t ξ)) ε) := ⟨c.upperSemicontinuousOn, fun y hy =>
    ⟨_, (c.continuousAt (s.1.mem_nhds hy)).eventually (le_mem_nhds (sub_one_lt _))⟩⟩
  have p := h.2.2.2 ε hε U t s
  refine ⟨wt, (z.equiv_solution_concepts n U _ s.1 wt).2 ⟨wt, fun y v ratio_le_sum_cross => ?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (((z.equiv_solution_concepts n U _ s.1 p.1).1 p.2).2 y v ratio_le_sum_cross) m.cast_nonneg).trans_eq
    (Real.circleAverage_fun_smul (a := (m : ℝ))).symm

theorem opaque_four_prop_implication_chain : full_assumptions_bundle_extended → local_approximation_bound → compactness_subsequence_limit → weighted_log_integral_bound := fun z T M n m Z W h => by
  obtain ⟨q, hq, pos⟩ := h.2.1
  obtain ⟨a₀, ha₀⟩ := (z.analytic_solution_set n 0 0 Z Fin.elim0).2.2.exists
  obtain ⟨-, -, t, sh, e, -⟩ := ha₀ q hq
  have hy : q.1 ∈ ball q.1 (Z.distance_p1X_2L a₀ q.1) := mem_ball_self (lintegral_bounds_and_smooth_approximation.eval_norm_ratio_positive_power a₀ hq.2)
  have pos' : 0 < W (q.1, t q.1) := by
    rw [e]
    exact pos
  obtain ⟨r, poly_f, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (lintegral_bounds_and_smooth_approximation.low (ρ := fun ξ => W (ξ, t ξ)) sh.1 (h.2.2.1 _ t sh) hy pos')
  obtain ⟨a, ha⟩ := T n Z
  obtain ⟨C, hC⟩ := ha _ t q.1 r sh fun ξ k => (hr k).1
  obtain ⟨g, g_at_base, g1, g2⟩ := lintegral_bounds_and_smooth_approximation.bump_function q.1 poly_f
  have real_inequality_convexity : 0 < r / 3 := by linarith
  refine ⟨a, lintegral_bounds_and_smooth_approximation.index_type_constructor (approx_condition_A := Z.valid_local_branch) (structure_differentiable_at_zero := Z.compatible_with_branches) (P := Z.matrix_factorization_consequence) (γ := Z.distance_p1X_2L a)
    (L := fun ξ => Real.log (1 + squared_norm_vector (ξ - q.1))) (L₀ := fun ξ => Real.log (1 + squared_norm_vector ξ))
    (D := fun ξ => squared_norm_vector fun j => complex_holomorphic_derivative g ξ (pigeonhole_large_coordinate j)) (g := g) (t := t) (w := fun ε q => m * Real.log (max (W q) ε))
    (c := m * Real.log (W (q.1, t q.1) / 2)) (b := Real.log (1 + (r / 3) ^ 2)) (r := r) (C := C)
    (fun U t s => ⟨s.1, fun ξ k => ⟨s.2.2 ξ k, lintegral_bounds_and_smooth_approximation.eval_norm_ratio_positive_power a (s.2.2 ξ k).2⟩, fun ε hε => lintegral_bounds_and_smooth_approximation.continuous_scaled_log_max (h.2.2.1 U t s) m hε,
      fun f hf => (hf U t s).continuousOn⟩)
    (lintegral_bounds_and_smooth_approximation.continuous_poly_norm_over_growth Z.field_sum_sq_bound a) (lintegral_bounds_and_smooth_approximation.continuous_log_one_plus_norm_sq q.1) lintegral_bounds_and_smooth_approximation.continuous_log_one_plus_norm_sq_at_origin (lintegral_bounds_and_smooth_approximation.continuous_complex_derivative_norm_sum g_at_base.1 pigeonhole_large_coordinate) sh hy
    (fun ε hε ε' k q => mul_le_mul_of_nonneg_left
      (Real.log_le_log (lt_max_of_lt_right hε) (max_le_max le_rfl k)) m.cast_nonneg)
    (fun ε ξ k => mul_le_mul_of_nonneg_left (Real.log_le_log (half_pos pos')
      (le_max_of_le_left (hr (ball_subset_closedBall k)).2)) m.cast_nonneg)
    (fun ξ => ⟨g1 ξ, fun k => image_eq_zero_of_notMem_tsupport fun u => k (g_at_base.2.2 u)⟩)
    (Eventually.mono (ball_mem_nhds q.1 real_inequality_convexity) fun ξ k => (g2 ξ k).1) (Real.log_pos (lt_add_of_pos_right 1 (pow_pos real_inequality_convexity 2)))
    (fun ξ => ?_) ?_ (lintegral_bounds_and_smooth_approximation.shift q.1) (fun ε hε l hl => hC _ l g (lintegral_bounds_and_smooth_approximation.partition_log_bound z m h hε) hl g_at_base) (M n Z)⟩
  · by_cases k : ξ ∈ ball q.1 (r / 3)
    · exact Or.inl (by simp [squared_norm_vector, complex_holomorphic_derivative, (g2 ξ k).2])
    · exact Or.inr (lintegral_bounds_and_smooth_approximation.tail_span real_inequality_convexity k)
  · simp [squared_norm_vector]

end ideal_saturation_main_theorems
