module

public import Proofs.windowed_grid_function
public import Proofs.smoothed_integral_transform
public import Proofs.smooth_cutoff_integral
public import Proofs.interval_integral_bounds
public import Proofs.smoothed_bilinear_form

@[expose] public section

noncomputable section

open scoped BigOperators

namespace spectral_character_approximation

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem spectral_sum_inequality_spectral_character_approximation (sh : G → ℕ → ℝ) (h_approx_cond_14 : ∀ c p, 0 ≤ sh c p) (K₀ : ℕ) (C : ℝ)
    (hC : ∀ σ : G, ∀ ξ : ℝ, 1 ≤ ξ → |explicit_formula_smooth_sum sh K₀ σ ξ - ξ / Fintype.card G| ≤ C * ξ ^ (9 / 10 : ℝ))
    {η' l L Z : ℝ} {n J : ℕ} (hη : 0 < η') (hl : 0 ≤ l) (h_lift_mem_span : l < L) (one_point_weighted_sum_probabilistic_independence_bounds : Real.exp (2 * L) ≤ Z)
    (F P : G → ℝ → ℝ) (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n)
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (h_good_step_2 : ∀ τ, lift_extension_condition η' (F τ))
    (left_kernel_of_one_minus_eps : ∀ τ, step_function_discontinuity_count η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J)
    (hP0 : ∀ τ u, 0 ≤ P τ u) (h_find_spec : ∀ τ u, P τ u ≤ n) (hPs : ∀ τ u, u < L ∨ 2 * L ≤ u → P τ u = 0)
    (h_good_step : ∀ τ, lift_extension_condition η' (P τ)) :
    prime_expansion_integral sh K₀ l F + weighted_integral_sum_spectral_character_approximation l F * (∑ τ : G, ∫ u in L..2 * L, P τ u) / Fintype.card G -
        2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L * Real.exp (-(L - l) / 10) ≤
      smoothed_integral_transform sh K₀ Z (2 * L) (F + P) (F + P) := by
  have l_pos : 0 < L := lt_of_le_of_lt hl h_lift_mem_span
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_norm_bound_9 : ∀ τ u, |F τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hF0 τ u], hFn τ u⟩
  have hPb : ∀ τ u, |P τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hP0 τ u], h_find_spec τ u⟩
  rw [smoothed_integral_transform_2.bilinear_expansion_smoothed_integral_transform sh K₀ Z (2 * L) hη F P F P h_good_step_2 h_good_step h_good_step_2 h_good_step h_norm_bound_9 hPb h_norm_bound_9 hPb]
  have hZ' : Real.exp l ≤ Z := (Real.exp_le_exp.2 (by linarith)).trans one_point_weighted_sum_probabilistic_independence_bounds
  have h_le_hi := smoothed_integral_transform_2.smooth_cutoff_equality sh K₀ (U := 2 * L) hη hl (by linarith) hZ' F hF0 hFn hFs h_good_step_2
  have abs_fp_eq_fp := smoothed_integral_transform_2.lower_bound_sieve_main sh h_approx_cond_14 K₀ C hC hη hl h_lift_mem_span one_point_weighted_sum_probabilistic_independence_bounds F P hF0 hFn hFs h_good_step_2 left_kernel_of_one_minus_eps hP0 h_find_spec hPs
    h_good_step
  have h_intro_var_26 := smoothed_integral_transform_2.bilinear_form_vanishes_disjoint_support sh K₀ Z (2 * L) h_lift_mem_span.le P F
    (fun τ u hu => hPs τ u (Or.inl hu)) (fun τ u hu => hFs τ u (Or.inr hu))
  have h_closed_ball_prop := smoothed_integral_transform_2.bilinear_form_nonneg_self sh h_approx_cond_14 K₀ Z (2 * L) (by linarith) P hP0
  rw [h_le_hi, h_intro_var_26]
  linarith

theorem spectral_sum_expansion (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) (f : G → ℝ → ℝ) :
    smoothed_integral_transform sh K₀ Z U f f =
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, Real.log p * ∑ c : G, sh c p * prime_power_integral_sum p c Z U f := by
  simp only [smoothed_integral_transform, prime_power_integral_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

end spectral_character_approximation
