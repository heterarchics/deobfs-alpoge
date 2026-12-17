import Proofs.viscosity_solution_equiv
import Proofs.disk_automorphism_properties

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.maximum_principle_norm

theorem norm_bound_on_closed_ball (hL : second_derivative_axioms) (hG : circle_average_identities) (h_weight_bound_6 : weight_bound_properties) {N : ℕ} {X : ℂ → complex_vector_main_multivariable_approximation N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (h1 : ∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) = 1) : ∀ z ∈ closedBall (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) ≤ 1 := by
  have hpos : ∀ y : complex_vector_main_multivariable_approximation N, y ≠ 0 → 0 < squared_norm_sum_main_multivariable_approximation y := by
    intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have nonvanishing_log_representation : ∀ y : complex_vector_main_multivariable_approximation N, y ≠ 0 → ContDiffAt ℝ 2 (fun w : complex_vector_main_multivariable_approximation N => Real.log (squared_norm_sum_main_multivariable_approximation w)) y := by
    intro y hy
    have hn : ContDiff ℝ 2 (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := by
      unfold squared_norm_sum_main_multivariable_approximation
      exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    exact (Real.contDiffAt_log.mpr (hpos y hy).ne').comp y hn.contDiffAt
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (X t))) z := by
    intro z hz
    exact (nonvanishing_log_representation (X z) (h0 z hz)).comp z ((hX z hz).restrictScalars.contDiffAt)
  have h_main_hypothesis_2 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (X t))) z 1 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h := hL.2.1 ℂ (complex_vector_main_multivariable_approximation N) (fun w => Real.log (squared_norm_sum_main_multivariable_approximation w)) X z 1 (nonvanishing_log_representation (X z) (h0 z hz')) (hX z hz')
    rw [show (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (X t))) = (fun w => Real.log (squared_norm_sum_main_multivariable_approximation w)) ∘ X from rfl, h]
    have hg := ((h_weight_bound_6 N 0).2 (X z) (h0 z hz')).2 (fderiv ℂ X z 1)
    rw [hg.1]
    exact hg.2.1
  have hM : ∀ z ∈ sphere (0 : ℂ) 1, Real.log (squared_norm_sum_main_multivariable_approximation (X z)) ≤ 0 := by
    intro z hz
    rw [h1 z hz, Real.log_one]
  intro z hz
  have h := unit_disk_automorphism.maximum_principle_unit_disk hL hG hu h_main_hypothesis_2 hM z hz
  by_contra hc
  exact absurd h (not_le.mpr (Real.log_pos (not_le.mp hc)))

end bounded_height_framework.main_multivariable_approximation.maximum_principle_norm
