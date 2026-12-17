import Mathlib
import Proofs.abc_approximation_bounds
import Proofs.taylor_remainder_bound
import Proofs.pigeonhole_log_shift
import Proofs.zero_count_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Complex Metric

namespace abc_analytic_foundation.A.abc_sig_identities

theorem sig_times_power_eq_half (μ : ℕ) : sig μ * (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) = 1 / 2 := by
  unfold sig
  have : (0 : ℝ) < (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) := by positivity
  field_simp

end abc_analytic_foundation.A.abc_sig_identities

namespace abc_analytic_foundation.A

open abc_analytic_foundation.A.abc_sig_identities

theorem conditional_main_result_abc_approximation_bounds (h_taylor_error : truncated_taylor_error) (h2b : lattice_summable_cubes) : rational_or_closure_prop := by
  intro μ κ ρ f t s hρ rank_bound_inequality_2 hs h_bound_cond_2 hnz z hz
  have term_nobzdn := rank_bound_inequality_2
  obtain ⟨hκ, hdiff, integral_operator_analytic, h_last_bound_2, h_growth_bound_2, -⟩ := term_nobzdn
  set θ := root_element μ κ with h_theta_def
  have hθ : 0 < θ := positive_abc_approximation_bounds μ κ hκ
  have theta_kappa_eq_one : θ * (16 * κ * 8 ^ (μ + 1)) = 1 := mul_sixteen_kappa_pow_eight μ κ hκ
  have h_kappa_pow_bound := sixteen_le_sixteen_kappa_pow_eight μ κ hκ
  have h_theta_le : θ ≤ 1 / 16 := by nlinarith
  have z_sub_x_ne_zero : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  have kappa_theta_bound : κ * θ ≤ 1 / 16 := by nlinarith
  set L : ℝ := 4 * ((μ : ℝ) + 1) with hL
  have analytic_coord_subalg : 4 ≤ L := by rw [hL]; have : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ; linarith
  have complexification_tensor_lift_2 : 1 < L := by linarith
  have hσ : 0 < sig μ := by unfold sig; positivity
  obtain ⟨i, hi, cone_satisfaction_2⟩ := h2b Unit (fun _ => Fin (μ + 1)) (fun _ l => ‖complex_adjoint_map (l : ℕ) f t‖)
    (fun _ l => ((l : ℕ) : ℤ)) L ((μ + 1) ^ 2) (Real.log (sig μ * s)) (fun _ _ => norm_nonneg _)
    (fun _ a b h => Fin.ext (by simpa using h)) complexification_tensor_lift_2 (by simp)
  set s' : ℝ := sig μ * s * L ^ (3 * i) with hs'
  have exp_nilpotent_intertiner : Real.exp (Real.log (sig μ * s) + 3 * (i : ℝ) * Real.log L) = s' := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
    have : 3 * (i : ℝ) * Real.log L = ((3 * i : ℕ) : ℝ) * Real.log L := by push_cast; ring
    rw [this, Real.exp_nat_mul, Real.exp_log (by linarith)]
  obtain ⟨k, hk⟩ := cone_satisfaction_2 ()
  have h_exp_eq_spow : ∀ m : ℕ, Real.exp (((m : ℤ) : ℝ) * (Real.log (sig μ * s) + 3 * (i : ℝ) * Real.log L)) = s' ^ m := by
    intro m
    rw [Int.cast_natCast, Real.exp_nat_mul, exp_nilpotent_intertiner]
  have h_one_le_pow_10 : (1 : ℝ) ≤ L ^ (3 * i) := one_le_pow₀ complexification_tensor_lift_2.le
  have s_pos_2 : 0 < s' := by positivity
  have h_sig_mul_le : sig μ * s ≤ s' := by rw [hs']; nlinarith [mul_pos hσ hs]
  have s_prime_bound : s' ≤ s / 2 := by
    have h1 : L ^ (3 * i) ≤ L ^ (3 * (μ + 1) ^ 2) := pow_le_pow_right₀ complexification_tensor_lift_2.le (by omega)
    have h2 := sig_times_power_eq_half μ
    rw [← hL] at h2
    rw [hs']
    nlinarith [mul_pos hσ hs]
  simp only [h_exp_eq_spow] at hk
  set X := ‖complex_adjoint_map (k : ℕ) f t‖ * s' ^ (k : ℕ) with h_ratio_quantity_eq
  have hlt : ∀ l : Fin (μ + 1), l ≠ k → ‖complex_adjoint_map (l : ℕ) f t‖ * s' ^ (l : ℕ) ≤ X / L := by
    intro l hl
    rw [le_div_iff₀ (by linarith)]
    linarith [hk l hl]
  have cubic_diophantine_bound_for_helper_fn : ∀ l : Fin (μ + 1), ‖complex_adjoint_map (l : ℕ) f t‖ * s' ^ (l : ℕ) ≤ X := by
    intro l
    by_cases hl : l = k
    · rw [hl]
    · have h1 := hk l hl
      have h2 : 0 ≤ ‖complex_adjoint_map (l : ℕ) f t‖ * s' ^ (l : ℕ) := by positivity
      nlinarith
  have h_pos_x : 0 < X := by
    have h := cubic_diophantine_bound_for_helper_fn ⟨integral_operator_analytic, by omega⟩
    have : 0 < ‖complex_adjoint_map integral_operator_analytic f t‖ * s' ^ integral_operator_analytic := mul_pos (norm_pos_iff.mpr h_growth_bound_2) (pow_pos s_pos_2 _)
    simp only at h
    linarith
  have h_approx_bound_6 : ∀ y : ℂ, ‖y - t‖ ≤ s' → ‖f y - complex_adjoint_map (k : ℕ) f t * (y - t) ^ (k : ℕ)‖ ≤ 3 / 8 * X := by
    intro y hy
    have norm_yt_bound : ‖y - t‖ ≤ ρ / 2 := by nlinarith
    obtain ⟨l, hl, htail⟩ := h_taylor_error μ κ ρ f t hρ rank_bound_inequality_2 y norm_yt_bound
    have hsplit : f y - complex_adjoint_map (k : ℕ) f t * (y - t) ^ (k : ℕ) =
        (f y - ∑ j ∈ Finset.range (μ + 1), complex_adjoint_map j f t * (y - t) ^ j) +
          ∑ j ∈ Finset.univ.erase k, complex_adjoint_map (j : ℕ) f t * (y - t) ^ (j : ℕ) := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_range
        (fun j => complex_adjoint_map j f t * (y - t) ^ j)]
      ring
    have hsum : ‖∑ j ∈ Finset.univ.erase k, complex_adjoint_map (j : ℕ) f t * (y - t) ^ (j : ℕ)‖ ≤ X / 4 := by
      refine (norm_sum_le _ _).trans ?_
      have log_height_bound_2 : ∀ j ∈ Finset.univ.erase k, ‖complex_adjoint_map (j : ℕ) f t * (y - t) ^ (j : ℕ)‖ ≤ X / L := by
        intro j hj
        rw [norm_mul, norm_pow]
        have h_rxj_in_o : ‖y - t‖ ^ (j : ℕ) ≤ s' ^ (j : ℕ) := pow_le_pow_left₀ (norm_nonneg _) hy _
        have := hlt j (Finset.ne_of_mem_erase hj)
        have : ‖complex_adjoint_map (j : ℕ) f t‖ * ‖y - t‖ ^ (j : ℕ) ≤ ‖complex_adjoint_map (j : ℕ) f t‖ * s' ^ (j : ℕ) :=
          mul_le_mul_of_nonneg_left h_rxj_in_o (norm_nonneg _)
        linarith
      refine (Finset.sum_le_sum log_height_bound_2).trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.add_sub_cancel, mul_div_assoc',
        div_le_div_iff₀ (by linarith) (by norm_num)]
      rw [hL]
      nlinarith
    have error_term_bound : 2 * κ * (‖y - t‖ / ρ) * (‖complex_adjoint_map l f t‖ * ‖y - t‖ ^ l) ≤ 1 / 16 * X := by
      have hc : 2 * κ * (‖y - t‖ / ρ) ≤ 1 / 16 := by
        rw [mul_div_assoc', div_le_iff₀ hρ]
        nlinarith
      have hb : ‖complex_adjoint_map l f t‖ * ‖y - t‖ ^ l ≤ X := by
        have h := cubic_diophantine_bound_for_helper_fn ⟨l, by omega⟩
        simp only at h
        have : ‖complex_adjoint_map l f t‖ * ‖y - t‖ ^ l ≤ ‖complex_adjoint_map l f t‖ * s' ^ l :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _)
        linarith
      exact mul_le_mul hc hb (by positivity) (by norm_num)
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hft : complex_adjoint_map 0 f t = f t := by simp [complex_adjoint_map]
  rcases Nat.eq_zero_or_pos (k : ℕ) with transition_matrix_existence | transition_matrix_existence
  ·
    have hX : X = ‖f t‖ := by rw [h_ratio_quantity_eq, transition_matrix_existence, pow_zero, mul_one, hft]
    have hzt : ‖z - t‖ ≤ s' := by
      rw [mem_ball, dist_eq_norm] at hz
      linarith
    have h := h_approx_bound_6 z hzt
    rw [transition_matrix_existence, pow_zero, mul_one, hft] at h
    have h2 := norm_sub_norm_le (f z) (f t)
    rw [hX] at h
    linarith
  ·
    exfalso
    have h_f_ne_zero_2 : f t ≠ 0 := hnz t (mem_ball_self hs)
    have h_zero_ne_k : (⟨0, by omega⟩ : Fin (μ + 1)) ≠ k := by
      intro h
      rw [← h] at transition_matrix_existence
      simp at transition_matrix_existence
    have h_j_bound_4 := hlt ⟨0, by omega⟩ h_zero_ne_k
    simp only [pow_zero, mul_one, hft] at h_j_bound_4
    have f_t_bound : ‖f t‖ ≤ X / 4 := by
      refine h_j_bound_4.trans ?_
      exact div_le_div_of_nonneg_left h_pos_x.le (by norm_num) analytic_coord_subalg
    have hs's : s' < s := by linarith
    have hball : ball t s ⊆ ball t (2 * ρ) := ball_subset_ball (by nlinarith)
    have inv_differentiable : DifferentiableOn ℂ (fun y => (f y)⁻¹) (ball t s) :=
      (hdiff.mono hball).inv (fun y hy => hnz y hy)
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball t s') isBounded_ball
      (inv_differentiable.diffContOnCl_ball (closedBall_subset_ball hs's)) (C := (5 / 8 * X)⁻¹) (z := t) ?_
      (by rw [closure_ball _ s_pos_2.ne']; exact mem_closedBall_self s_pos_2.le)
    · rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr h_f_ne_zero_2) (by positivity)] at hmax
      linarith
    · rw [frontier_ball _ s_pos_2.ne']
      intro y hy
      rw [mem_sphere, dist_eq_norm] at hy
      have h := h_approx_bound_6 y hy.le
      have hak : ‖complex_adjoint_map (k : ℕ) f t * (y - t) ^ (k : ℕ)‖ = X := by
        rw [norm_mul, norm_pow, hy]
      have h2 := norm_sub_norm_le (complex_adjoint_map (k : ℕ) f t * (y - t) ^ (k : ℕ)) (f y)
      rw [norm_sub_rev, hak] at h2
      have hfy : 5 / 8 * X ≤ ‖f y‖ := by linarith
      rw [norm_inv]
      exact inv_anti₀ (by positivity) hfy

theorem main_module_assembly : rational_or_closure_prop := conditional_main_result_abc_approximation_bounds truncated_taylor_error_alias pigeonhole_log_shift_existence_holds

end abc_analytic_foundation.A
