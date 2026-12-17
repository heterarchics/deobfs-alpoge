import Proofs.hahn_series_convergence
import Proofs.laurent_series_deriv
import Proofs.removable_singularities

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.differential_operator_structure.smooth_approximation_tools_2.valuation_hahn_evaluation.analytic_evaluation_properties

open bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.laurent_series_analysis hahn_series_convergence

theorem nonvanishing_near_zero_analytic_evaluation_properties {y : ℂ⸨X⸩} (hy : y ∈ convergent_hahn_series_subalgebra) (hy0 : y ≠ 0) :
    ∃ ε > 0, ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → ring_hom_from_pq y s ≠ 0 := by
  have hk : ∀ n < y.order, y.coeff n = 0 := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  have hT := laurent_series_differentiation.laurent_series_tendsto_coeff hy y.order hk
  have homogeneous_form_eval_diophantine_approximation_main_2 := hT.eventually_ne
    (HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hy0).symm)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at homogeneous_form_eval_diophantine_approximation_main_2
  obtain ⟨ε, hε, kernel_nonzero⟩ := homogeneous_form_eval_diophantine_approximation_main_2
  refine ⟨ε, hε, fun s hs h_second_component_3 h => ?_⟩
  have := kernel_nonzero (by rwa [dist_zero_right]) hs
  exact this (by rw [show (∑' n : ℤ, y.coeff n * s ^ n) = ring_hom_from_pq y s from rfl, h, zero_mul])

theorem identically_zero_implies_zero {y : ℂ⸨X⸩} (hy : y ∈ convergent_hahn_series_subalgebra) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → ring_hom_from_pq y s = 0) : y = 0 := by
  by_contra hy0
  obtain ⟨δ, hδ, kernel_nonzero⟩ := nonvanishing_near_zero_analytic_evaluation_properties hy hy0
  set t : ℝ := min ε δ / 2 with ht
  have height_of_finite_family_nonneg : 0 < t := by positivity
  have h_mem_ioo : t < ε := by have := min_le_left ε δ; linarith
  have h_delta_le_t_2 : t < δ := by have := min_le_right ε δ; linarith
  have height_one_spectrum_of_maximal : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg height_of_finite_family_nonneg.le]
  have hs0 : (t : ℂ) ≠ 0 := by exact_mod_cast height_of_finite_family_nonneg.ne'
  exact kernel_nonzero t hs0 (by rw [height_one_spectrum_of_maximal]; exact h_delta_le_t_2) (h t hs0 (by rw [height_one_spectrum_of_maximal]; exact h_mem_ioo))

theorem differentiable_on_punctured_ball {y : ℂ⸨X⸩} (hy : y ∈ convergent_hahn_series_subalgebra) :
    DifferentiableOn ℂ (ring_hom_from_pq y) (ball 0 1 \ {0}) := fun _ hs =>
  (laurent_series_differentiation.laurent_series_has_deriv_at hy hs.2
    (mem_ball_zero_iff.mp hs.1)).differentiableAt.differentiableWithinAt

theorem zero_set_countable_analytic_evaluation_properties {y : ℂ⸨X⸩} (hy : y ∈ convergent_hahn_series_subalgebra) (hy0 : y ≠ 0) :
    {s ∈ ball (0 : ℂ) 1 \ {0} | ring_hom_from_pq y s = 0}.Countable := by
  have hiso := removable_singularities_2.nonvanishing_near_origin one_pos (differentiable_on_punctured_ball hy)
    (nonvanishing_near_zero_analytic_evaluation_properties hy hy0)
  have hc := removable_singularities_2.isolated_points_in_ball_are_countable (r := 1) (S := {t | ring_hom_from_pq y t = 0})
    fun s hs => hiso s hs
  refine hc.mono ?_
  intro s hs
  exact ⟨hs.1.1, hs.2⟩

theorem differentiable_on_full_ball {y : ℂ⸨X⸩} (hy : y ∈ convergent_hahn_series_subalgebra)
    (h0 : ∀ n < 0, y.coeff n = 0) :
    DifferentiableOn ℂ (Function.update (ring_hom_from_pq y) 0 (y.coeff 0)) (ball 0 1) := by
  have hT : Tendsto (ring_hom_from_pq y) (𝓝[≠] 0) (𝓝 (y.coeff 0)) := by
    have := laurent_series_differentiation.laurent_series_tendsto_coeff hy 0 h0
    simp only [neg_zero, zpow_zero, mul_one] at this
    exact this
  have hS : ∀ s ∈ ball (0 : ℂ) 1, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ ({0} : Set ℂ) := by
    intro s _
    by_cases hs : s = 0
    · exact ⟨1, one_pos, fun t _ height_one_spectrum_of_maximal => by rw [hs] at height_one_spectrum_of_maximal; exact height_one_spectrum_of_maximal⟩
    · refine ⟨‖s‖, norm_pos_iff.mpr hs, fun t ht _ h_height_pair_u_one => ?_⟩
      rw [Set.mem_singleton_iff] at h_height_pair_u_one
      rw [h_height_pair_u_one, mem_ball, dist_zero_left] at ht
      exact lt_irrefl _ ht
  have hb : ∀ s ∈ ball (0 : ℂ) 1 ∩ {0}, ∃ ε > 0, ∃ C, ∀ t ∈ ball s ε, t ≠ s → ‖ring_hom_from_pq y t‖ ≤ C := by
    rintro s ⟨-, hs⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    have homogeneous_form_eval_diophantine_approximation_main_2 := hT.norm.eventually (gt_mem_nhds (lt_add_one ‖y.coeff 0‖))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at homogeneous_form_eval_diophantine_approximation_main_2
    obtain ⟨ε, hε, hle⟩ := homogeneous_form_eval_diophantine_approximation_main_2
    exact ⟨ε, hε, ‖y.coeff 0‖ + 1, fun t ht height_one_spectrum_of_maximal => (hle ht height_one_spectrum_of_maximal).le⟩
  obtain ⟨g, hg, hgf⟩ := removable_singularities_2.removable_singularities_extension_removable_singularities_2 hS
    (differentiable_on_punctured_ball hy) hb
  have hg0 : g 0 = y.coeff 0 := by
    have hc : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
      ((hg 0 (mem_ball_self one_pos)).continuousWithinAt.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).tendsto.mono_left nhdsWithin_le_nhds
    have heq : ring_hom_from_pq y =ᶠ[𝓝[≠] 0] g := by
      filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin]
        with t ht h_height_pair_u_one
      exact (hgf t ⟨ht.2, h_height_pair_u_one⟩).symm
    exact tendsto_nhds_unique hc (hT.congr' heq)
  refine hg.congr fun s hs => ?_
  by_cases hs0 : s = 0
  · subst hs0
    rw [Function.update_self, hg0]
  · rw [Function.update_of_ne hs0]
    exact (hgf s ⟨hs, hs0⟩).symm

end bounded_height_framework.height_bound_conjectures_2.differential_operator_structure.smooth_approximation_tools_2.valuation_hahn_evaluation.analytic_evaluation_properties
