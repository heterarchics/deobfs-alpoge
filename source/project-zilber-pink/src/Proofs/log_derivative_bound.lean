import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.local_logarithm_exists

namespace invariant_function_structure
namespace Core
namespace zero_factorization_log_deriv

open Complex Filter Topology Metric

theorem log_derivative_bound_zero_factorization_log_deriv (g : ℂ → ℂ) (c : ℂ) (R B : ℝ) (hR : 0 < R) (hB : 0 < B)
    (hg : DifferentiableOn ℂ g (ball c (4 * R))) (kernel_nonzero : ∀ z ∈ ball c (4 * R), g z ≠ 0)
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ z ∈ ball c (4 * R), Real.log ‖g z‖ - Real.log ‖g c‖ ≤ B) :
    ‖deriv (logDeriv g) c‖ ≤ 4 * B / R ^ 2 := by
  obtain ⟨h, hh, h0, exp_nilpotent_intertiner, homogeneous_poly_deriv_at_zero⟩ := local_log_exists g c (4 * R) (by positivity) hg kernel_nonzero
  have hc : c ∈ ball c (4 * R) := mem_ball_self (by positivity)
  have hasFDeriv_re_of_hasDerivAt : ∀ z ∈ ball c (4 * R), (h z).re ≤ B := by
    intro z hz
    have hn := congrArg (fun w : ℂ => ‖w‖) (exp_nilpotent_intertiner z hz)
    simp only [Complex.norm_exp, norm_div] at hn
    have nonvanishing_log_representation : (h z).re = Real.log (‖g z‖ / ‖g c‖) := by rw [← hn, Real.log_exp]
    rw [nonvanishing_log_representation, Real.log_div (norm_ne_zero_iff.mpr (kernel_nonzero z hz)) (norm_ne_zero_iff.mpr (kernel_nonzero c hc))]
    exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure z hz
  have hmaps : ∀ w ∈ ball (0 : ℂ) (4 * R), c + w ∈ ball c (4 * R) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact hw
  have hf : DifferentiableOn ℂ (fun w => h (c + w)) (ball (0 : ℂ) (4 * R)) := by
    refine hh.comp ?_ hmaps
    exact ((differentiable_const c).add differentiable_id).differentiableOn
  have hf₁ : Set.MapsTo (fun w => h (c + w)) (ball (0 : ℂ) (4 * R)) {z | z.re ≤ B} := by
    intro w hw
    exact hasFDeriv_re_of_hasDerivAt _ (hmaps w hw)
  have h_sphere_subset : ∀ z ∈ sphere c R, ‖h z‖ ≤ 2 * B := by
    intro z hz
    have h_z_eq_neg_sum : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
    have hw : z - c ∈ ball (0 : ℂ) (4 * R) := by
      rw [mem_ball_zero_iff, h_z_eq_neg_sum]; linarith
    have hbc := Complex.borelCaratheodory_zero (f := fun w => h (c + w)) hB hf hf₁
      (by positivity) hw (by simpa using h0)
    simp only [add_sub_cancel, h_z_eq_neg_sum] at hbc
    have h3 : 2 * B * R / (4 * R - R) = 2 * B / 3 := by
      field_simp; ring
    rw [h3] at hbc
    linarith
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : DiffContOnCl ℂ h (ball c R) :=
    hh.diffContOnCl_ball (closedBall_subset_ball (by linarith))
  have h_deriv_bound_7 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation h_sphere_subset
  have is_match_at : iteratedDeriv 2 h c = deriv (deriv h) c := by
    rw [iteratedDeriv_eq_iterate]; rfl
  have homogeneous_form_eval_diophantine_approximation_main_2 : deriv h =ᶠ[𝓝 c] logDeriv g :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hc) homogeneous_poly_deriv_at_zero
  rw [is_match_at, homogeneous_form_eval_diophantine_approximation_main_2.deriv_eq] at h_deriv_bound_7
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) * (2 * B) / R ^ 2 = 4 * B / R ^ 2 := by
    norm_num [Nat.factorial]; ring
  rw [hfac] at h_deriv_bound_7
  exact h_deriv_bound_7

end zero_factorization_log_deriv
end Core
end invariant_function_structure
