import Proofs.order_weight_cocycle_props

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order.smooth_bump_extension

private def cont_diff_bump_construction (b : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : ContDiffBump b :=
  ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩

theorem smooth_extension_away_from_singularities (S : Finset ℂ) (a : ℂ → ℂ →L[ℝ] ℝ) (r : ℂ → ℝ)
    (ha : ContDiffOn ℝ 1 a (↑S)ᶜ) (hr : ∀ b ∈ S, 0 < r b)
    (hdisj : ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → r b + r b' < ‖b' - b‖) :
    ∃ a' : ℂ → ℂ →L[ℝ] ℝ, ContDiff ℝ 1 a' ∧ ∀ t, (∀ b ∈ S, r b ≤ ‖t - b‖) → a' =ᶠ[𝓝 t] a := by
  set χ : ℂ → ℝ := fun t => ∑ b ∈ S.attach, cont_diff_bump_construction b.1 (hr b.1 b.2) t with hχ
  have hχs : ContDiff ℝ 1 χ := ContDiff.sum fun b _ => (cont_diff_bump_construction b.1 (hr b.1 b.2)).contDiff
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ (b : S) (w : ℂ), r b.1 / 2 ≤ dist w b.1 → cont_diff_bump_construction b.1 (hr b.1 b.2) w = 0 :=
    fun b w hw => (cont_diff_bump_construction b.1 (hr b.1 b.2)).zero_of_le_dist hw
  refine ⟨fun t => (1 - χ t) • a t, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ S
    ·
      have homogeneous_form_eval_diophantine_approximation_main_2 : (fun t => (1 - χ t) • a t) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [ball_mem_nhds t (by linarith [hr t ht] : (0 : ℝ) < r t / 4)] with w hw
        have h1 : χ w = 1 := by
          rw [hχ]
          simp only
          rw [Finset.sum_eq_single_of_mem (⟨t, ht⟩ : S) (Finset.mem_attach _ _)]
          · exact (cont_diff_bump_construction t (hr t ht)).one_of_mem_closedBall (ball_subset_closedBall hw)
          · intro b _ hb
            apply house_zero_eq_zero_house_function_and_theta_polynomials
            have kernel_nonzero : b.1 ≠ t := fun h => hb (Subtype.ext h)
            have h1 := hdisj t ht b.1 b.2 kernel_nonzero
            have h2 : ‖b.1 - t‖ ≤ dist w b.1 + dist w t := by
              rw [dist_eq_norm, dist_eq_norm]
              calc ‖b.1 - t‖ = ‖(w - t) - (w - b.1)‖ := by congr 1; ring
                _ ≤ _ := (norm_sub_le _ _).trans (by rw [add_comm])
            have h3 : dist w t < r t / 4 := hw
            linarith [hr t ht, hr b.1 b.2]
        simp [h1]
      exact contDiffAt_const.congr_of_eventuallyEq homogeneous_form_eval_diophantine_approximation_main_2
    · have hopen : IsOpen ((↑S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
      have hat : ContDiffAt ℝ 1 a t := ha.contDiffAt (hopen.mem_nhds ht)
      exact ((contDiffAt_const.sub hχs.contDiffAt)).smul hat
  · intro t ht
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w in 𝓝 t, ∀ b ∈ S.attach, r b.1 / 2 < dist w b.1 := by
      rw [Finset.eventually_all]
      intro b _
      exact (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
        (by show r b.1 / 2 < dist t b.1; rw [dist_eq_norm]; linarith [ht b.1 b.2, hr b.1 b.2])
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with w hw
    have h0 : χ w = 0 := Finset.sum_eq_zero fun b hb => house_zero_eq_zero_house_function_and_theta_polynomials b w (hw b hb).le
    simp [h0]

end bounded_height_framework.height_bound_conjectures_2.Order.smooth_bump_extension
