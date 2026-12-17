import Mathlib
import Proofs.analytic_germ_valuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.P.exponential_theta_surjectivity_bounds

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

theorem mobius_norm_lt_one {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) : ‖exp_decay_factor u‖ < 1 := by
  rw [q_param_norm_formula, ← Real.exp_zero]
  have h : 0 < u.im := hu
  exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])

theorem mobius_in_unit_ball {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) : exp_decay_factor u ∈ ball (0 : ℂ) 1 := by
  simpa [mem_ball, dist_zero_right] using mobius_norm_lt_one hu

theorem beta_imaginary_part_lower_bound {n : ℕ} (P : analytic_data_structure n) {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) (k : Fin n) :
    P.y0_in_domain_X ≤ (P.β u k).im := by
  have h1 := P.h_residual_bound_2 k (exp_decay_factor u) (mobius_in_unit_ball hu)
  have h2 : 0 ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hu)
  simp only [analytic_data_structure.β, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, add_zero]
  linarith

theorem beta_maps_upper_half_plane {n : ℕ} (P : analytic_data_structure n) {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) (k : Fin n) : P.β u k ∈ bounded_coefficient_condition_bounded_growth_radical :=
  lt_of_lt_of_le P.residual_pos (beta_imaginary_part_lower_bound P hu k)

theorem sl2z_action_compat_coe (γ : SL(2, ℤ)) (τ : ℍ) : gamma_order_equiv γ (τ : ℂ) = ((γ • τ : ℍ) : ℂ) := by
  rw [coe_specialLinearGroup_apply]
  simp [gamma_order_equiv]

theorem j_invariant_sl2z_slash (hJ1 : galois_sum_bound) (γ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ bounded_coefficient_condition_bounded_growth_radical) : upper_half_part (gamma_order_equiv γ w) = upper_half_part w := by
  let τ : ℍ := ⟨w, hw⟩
  have hτ : (τ : ℂ) = w := rfl
  have h := sl2z_action_compat_coe γ τ
  rw [hτ] at h
  rw [h, j_invariant_coeq, (hJ1.2.1 γ τ).1, ← j_invariant_coeq, hτ]

theorem product_j_invariant (hJ1 : galois_sum_bound) {n : ℕ} (γ : Fin n → SL(2, ℤ)) {z : Fin n → ℂ} (hz : ∀ k, z k ∈ bounded_coefficient_condition_bounded_growth_radical) :
    componentwise_lift (multiplicative_action_instance γ z) = componentwise_lift z := by
  funext k
  exact j_invariant_sl2z_slash hJ1 (γ k) (hz k)

end abc_analytic_foundation.P.exponential_theta_surjectivity_bounds
