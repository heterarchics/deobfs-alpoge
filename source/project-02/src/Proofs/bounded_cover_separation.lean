module
public import Proofs.bounded_cover_transfer
public import Proofs.finrank_covering_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open NumberField Module bounded_height_framework.V.algebraic_independence_bounding

theorem bounded_cover_from_separated_height_bound : implies_bounded_cover := by
  intro Γ Γ' left_kernel_of_one_minus_eps hL g k _ _ θ r ι ι' _ ρ hρ ω G homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h_condition_5 h_closed_bound K _ _ o ζ hgen σ hσ log_height_upper_bound_height_bounds_and_monotonicity F E _ _ _ _ _ _ _ _ N
  have hΓ : good_function_structure_probabilistic_independence_bounds Γ := left_kernel_of_one_minus_eps.1
  have hr : r + 1 ≤ g := h_condition_5.2.2.2.1
  set d := finrank ℚ F with d_finrank
  set is_clearable_by_scaling := (discr F).natAbs with disc_nat_abs
  have hd : d ≤ is_clearable_by_scaling := finrank_le_discriminant F
  have h_clearable_product : 1 ≤ is_clearable_by_scaling := le_trans (Module.finrank_pos (R := ℚ) (M := F)) hd
  obtain ⟨s, hs, hon, hmem⟩ := existence_of_bounded_covering_set hΓ G σ (a := Γ g) (hr.trans (hΓ.le_iterate_self 1 g)) F E
    (Γ g * d) (3 ^ (Γ g * N) * (3 * is_clearable_by_scaling) ^ Γ (g + d))
  refine ⟨s, hs.trans ?_, hon, fun z P hP h_stabilizer_comap hN => ?_⟩
  · set b := g + N + is_clearable_by_scaling
    have hg : g ≤ Γ^[0] b := by show g ≤ b; omega
    have h1 : Γ g ≤ Γ^[1] b := hΓ.iterate_bound_apply_g hg
    have eval_sum_result_2 : Γ^[9] (Γ g) ≤ Γ^[10] b := hΓ.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 9 h1
    have h3 : 3 ≤ Γ^[2] b := le_trans (by norm_num) (hΓ.thousand_le_double_iterate b)
    have hD : Γ g * d ≤ Γ^[2] b := hΓ.entropy_subadditive h1 (hΓ.up (show d ≤ Γ^[0] b by show d ≤ b; omega) (by norm_num))
    have h_g_le_n : Γ g * N ≤ Γ^[2] b := hΓ.entropy_subadditive h1 (hΓ.up (show N ≤ Γ^[0] b by show N ≤ b; omega) (by norm_num))
    have hp1 : 3 ^ (Γ g * N) ≤ Γ^[3] b := hΓ.two_pow_q_le_C h3 h_g_le_n
    have h3D : 3 * is_clearable_by_scaling ≤ Γ^[3] b := hΓ.entropy_subadditive h3 (hΓ.up (show is_clearable_by_scaling ≤ Γ^[0] b by show is_clearable_by_scaling ≤ b; omega) (by norm_num))
    have hgd : Γ (g + d) ≤ Γ^[1] b := hΓ.iterate_bound_apply_g (show g + d ≤ Γ^[0] b by show g + d ≤ b; omega)
    have hp2 : (3 * is_clearable_by_scaling) ^ Γ (g + d) ≤ Γ^[4] b := hΓ.two_pow_q_le_C h3D (hΓ.up hgd (by norm_num))
    have hB : 3 ^ (Γ g * N) * (3 * is_clearable_by_scaling) ^ Γ (g + d) ≤ Γ^[5] b := hΓ.entropy_subadditive (hΓ.up hp1 (by norm_num)) hp2
    have h_intro_var2 : Γ g * d + 3 ^ (Γ g * N) * (3 * is_clearable_by_scaling) ^ Γ (g + d) ≤ Γ^[6] b :=
      hΓ.c_plus_8_le_C (hΓ.up hD (by norm_num)) hB
    have hS := hΓ.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 9 h_intro_var2
    have house_pow_le_pow_house : Γ^[9] (Γ g * d + 3 ^ (Γ g * N) * (3 * is_clearable_by_scaling) ^ Γ (g + d)) ^ (r + 1) ≤ Γ^[16] b :=
      hΓ.two_pow_q_le_C hS (hΓ.up (show r + 1 ≤ Γ^[0] b by show r + 1 ≤ b; omega) (by norm_num))
    exact (left_kernel_of_one_minus_eps.lift (i := 0)).le (hΓ.entropy_subadditive (hΓ.up eval_sum_result_2 (by norm_num)) house_pow_le_pow_house) (by norm_num)
  · obtain ⟨H, Q, F', hF', y, hH, hQ, hPQ, h_parity_preserving, total_coeff_degree, h_approx_bound_16⟩ :=
      hL g k θ r ι ι' ρ hρ ω G homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h_condition_5 h_closed_bound K o ζ hgen σ hσ log_height_upper_bound_height_bounds_and_monotonicity F E z P hP h_stabilizer_comap
    refine ⟨(Q, H), hmem H Q F' hF' y hH hQ h_parity_preserving ?_ ?_, hPQ⟩
    · rw [← Module.finrank_mul_finrank ℚ F F', mul_comm]
      exact Nat.mul_le_mul_right _ total_coeff_degree
    · refine mulHeight_bound_from_logHeight y h_clearable_product (x := Γ g * ω.restricted_log_height_good_points_derivations z) ?_ ?_
      · have : (0 : ℝ) ≤ Γ g := Nat.cast_nonneg _
        push_cast
        exact mul_le_mul_of_nonneg_left hN this
      · have h2 : |(discr F : ℝ)| = (is_clearable_by_scaling : ℝ) := by
          rw [disc_nat_abs, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        simpa [shifted_bound_function_algebraic_independence_bounding, h2] using h_approx_bound_16

end valuation_height_bounds_3.derivation_height_main
