import Proofs.viscosity_solution_equiv
import Proofs.analytic_extension_lemma
import Proofs.contraction_annulus_norm
import Proofs.hermitian_factorization
import Proofs.analytic_unitary_factor
import Proofs.holomorphic_annulus_estimates
import Proofs.circle_fourier_approximation

open Metric Set Complex Real
open scoped Matrix ComplexOrder

namespace bounded_height_framework_2.main_multivariable_approximation

theorem main_result_112 : analytic_factorization_2 := by
  intro k H hH hpos
  obtain ⟨r, R, hr, hR, G, hG, hGH⟩ :=
    smooth_approximation_tools_2.analytic_factorization_2.analytic_extension.analytic_on_sphere_annulus_extension_analytic_extension_2 hH
  have norm_pos_2 : ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (G z)).PosDef := fun z hz => by
    rw [hGH hz]; exact hpos z hz
  obtain ⟨c, hc, R', hR', h_convergence_2, q, zero_character_bounded_denominator, hq, hcon⟩ :=
    smooth_approximation_tools_2.analytic_factorization_2.norm_expansion_contraction.contraction_on_annulus hr hR hG.continuousOn norm_pos_2
  set ρ : ℝ := (1 + R') / 2 with hρ
  have h_rho_ge_one : 1 < ρ := by rw [hρ]; linarith
  have h_rho_lt_r_prime : ρ < R' := by rw [hρ]; linarith
  have h_rho_bound_6 : ρ < R := lt_of_lt_of_le h_rho_lt_r_prime h_convergence_2
  have h_continuous_on_11 : ContinuousOn G (sphere 0 ρ) := hG.continuousOn.mono fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; linarith, by rw [hz]; exact h_rho_bound_6⟩
  have sphere_bound : ∀ z ∈ sphere (0 : ℂ) ρ, ∀ ξ : Fin k → ℂ,
      ∑ i, ‖ξ i - ∑ j, (c : ℂ) * G z i j * ξ j‖ ^ 2 ≤ q ^ 2 * ∑ i, ‖ξ i‖ ^ 2 := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact hcon z (by rw [hz]; linarith) (by rw [hz]; exact h_rho_lt_r_prime)
  have hcol : ∀ j : Fin k, ∃ R₁ : ℝ, 1 < R₁ ∧ ∃ v : ℂ → Fin k → ℂ, DifferentiableOn ℂ v (ball 0 R₁) ∧
      ∀ m : ℕ, (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ l, G z i l * v z l - (Pi.single j (1 : ℂ) : Fin k → ℂ) i)) = 0 := by
    intro j
    choose a ha using fun N => smooth_approximation_tools_2.analytic_factorization_2.circle_fourier_approximation.approximate_solution_existence_circle_fourier_approximation (by linarith) zero_character_bounded_denominator hq h_continuous_on_11 sphere_bound (Pi.single j 1) N
    exact smooth_approximation_tools_2.analytic_factorization_2.holomorphic_annulus_estimates.tendsto_bounded_family hr h_rho_ge_one h_rho_bound_6 hG _ a (fun N => (ha N).1) (fun N => (ha N).2)
  choose sign_order_encard_bounds h_transform_set_2 v ratio_le_sum_cross hvc using hcol
  obtain ⟨R₁, hR₁, h_r1_lower_bound⟩ : ∃ R₁ : ℝ, 1 < R₁ ∧ ∀ j, R₁ ≤ sign_order_encard_bounds j := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨2, by norm_num, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, -, sieve_bound⟩ := Finset.exists_min_image Finset.univ sign_order_encard_bounds Finset.univ_nonempty
      exact ⟨sign_order_encard_bounds j₀, h_transform_set_2 j₀, fun j => sieve_bound j (Finset.mem_univ j)⟩
  set V : ℂ → Fin k → Fin k → ℂ := fun z i j => v j z i with h_eval_3
  have deriv_norm_bound : DifferentiableOn ℂ V (ball 0 R₁) := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact differentiableOn_pi.1 ((ratio_le_sum_cross j).mono (ball_subset_ball (h_r1_lower_bound j))) i
  set A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < min R R₁} with hA
  have g_norm_bound : A ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := fun z hz => ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
  have mem_v_all : A ⊆ ball 0 R₁ := fun z hz => by
    rw [mem_ball_zero_iff]; exact hz.2.trans_le (min_le_right _ _)
  set W : ℂ → Fin k → Fin k → ℂ := fun z i j =>
    (c : ℂ) * ∑ l, G z i l * V z l j - (1 : Matrix (Fin k) (Fin k) ℂ) i j with h_span_2
  have zero_le_w_mul_d : DifferentiableOn ℂ W A := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    refine (DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun l _ => ?_) _).sub_const _
    exact (differentiableOn_pi.1 (differentiableOn_pi.1 (hG.mono g_norm_bound) i) l).mul
      (differentiableOn_pi.1 (differentiableOn_pi.1 (deriv_norm_bound.mono mem_v_all) l) j)
  have hsA : sphere (0 : ℂ) 1 ⊆ A := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; exact hr, by rw [hz]; exact lt_min hR hR₁⟩
  have kernel_nonzero : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := fun z hz h => by
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz; norm_num at hz
  have house_pow_le_pow_house : ∀ n : ℕ, ContinuousOn (fun z : ℂ => (z ^ (n + 1))⁻¹) (sphere 0 1) := fun n =>
    ((continuous_pow _).continuousOn).inv₀ fun z hz => pow_ne_zero _ (kernel_nonzero z hz)
  have h_surj_5 : ∀ n : ℕ, CircleIntegrable (fun z => (z ^ (n + 1))⁻¹ • W z) 0 1 := fun n =>
    ((house_pow_le_pow_house n).smul (zero_le_w_mul_d.continuousOn.mono hsA)).circleIntegrable zero_le_one
  have w_continuous_on : ∀ n : ℕ, (∮ z in C(0, 1), (z ^ (n + 1))⁻¹ • W z) = 0 := by
    intro n
    ext i j
    have congr_eval := congrFun (hvc j n) i
    have hL : ∀ (F : ℂ → Fin k → Fin k → ℂ), CircleIntegrable F 0 1 →
        (∮ z in C(0, 1), F z) i j = ∮ z in C(0, 1), F z i j := by
      intro F hF
      have := ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => Fin k → ℂ) i)).intervalIntegral_comp_comm
          hF.out
      simpa [circleIntegral] using this.symm
    have h_fderiv_dot : ∀ (F : ℂ → Fin k → ℂ), CircleIntegrable F 0 1 →
        (∮ z in C(0, 1), F z) i = ∮ z in C(0, 1), F z i := by
      intro F hF
      have := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).intervalIntegral_comp_comm
          hF.out
      simpa [circleIntegral] using this.symm
    have hci : CircleIntegrable (fun z => (z ^ (n + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ l, G z i l * v j z l - (Pi.single j (1 : ℂ) : Fin k → ℂ) i)) 0 1 := by
      refine ((house_pow_le_pow_house n).smul ?_).circleIntegrable zero_le_one
      have h_in_span : sphere (0 : ℂ) 1 ⊆ ball 0 (sign_order_encard_bounds j) := fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff, hz]; exact h_transform_set_2 j
      refine continuousOn_pi.2 fun i' => ?_
      refine (continuousOn_const.mul (continuousOn_finsetSum _ fun l _ => ?_)).sub continuousOn_const
      exact (continuousOn_pi.1 (continuousOn_pi.1 (hG.continuousOn.mono (hsA.trans g_norm_bound)) i') l).mul
        (continuousOn_pi.1 ((ratio_le_sum_cross j).continuousOn.mono h_in_span) l)
    rw [hL _ (h_surj_5 n), Pi.zero_apply, Pi.zero_apply]
    rw [h_fderiv_dot _ hci, Pi.zero_apply] at congr_eval
    rw [← congr_eval]
    congr 1
    funext z
    simp only [h_span_2, h_eval_3, Pi.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.single_apply]
  obtain ⟨R₂, hR₂, Y, hY, log_height_nonneg_5, hWY⟩ :=
    smooth_approximation_tools_2.analytic_factorization_2.hermitian_factorization_contour.hermitian_factorization_annulus (W := W) hr (lt_min hR hR₁) zero_le_w_mul_d w_continuous_on
  refine smooth_approximation_tools_2.analytic_factorization_2.analytic_factorization.analytic_unitary_factorization_on_disk (lt_min hR₁ hR₂) hc hpos
    (deriv_norm_bound.mono (ball_subset_ball (min_le_left _ _))) (hY.mono (ball_subset_ball (min_le_right _ _)))
    log_height_nonneg_5 fun z hz => ?_
  ext i j
  have h2 := congrFun (congrFun (hWY z hz) i) j
  simp only [Matrix.of_apply] at h2
  rw [Matrix.add_apply, ← h2]
  simp [h_span_2, Matrix.mul_apply, hGH hz, Finset.mul_sum, mul_comm, mul_left_comm]

end bounded_height_framework_2.main_multivariable_approximation
