module
public import Proofs.squarefree_gap_density_2
public import Proofs.smooth_number_gaps

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

namespace squarefree_density_bound

theorem squarefree_density_bound_2 (hper : periodic_filter_card) (h_intro_var_2 : pred_periodic_factorial_sq)
    (hdiff : squarefree_count_approximation) {g j z N : ℕ} (hg : 1 ≤ g) (hz : z = 8 * (g + 1) * (j + 1) + 1)
    (hMN : 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g ≤ N) (h_rat_between : 8 * (j + 1) * z.factorial ^ 2 ≤ N) :
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ first_squarefree_gap m = g}.ncard : ℝ) / N -
        ({m : ℕ | m < z.factorial ^ 2 ∧ minimal_squarefree_gap z g m}.ncard : ℝ) / (z.factorial ^ 2 : ℕ)| ≤
      1 / (2 * ((j : ℝ) + 1)) := by
  have zero_character_bounded_denominator : 0 < z.factorial ^ 2 := by positivity
  have h_pos_n : (0 : ℝ) < N := by
    have : 0 < N := lt_of_lt_of_le (by positivity) h_rat_between
    exact_mod_cast this
  have h_common_denom_2 : 8 * ((j : ℝ) + 1) * ((z.factorial ^ 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast h_rat_between
  have h_coord : (z : ℝ) = 8 * ((g : ℝ) + 1) * ((j : ℝ) + 1) + 1 := by rw [hz]; push_cast; ring
  have hcb := z_smooth_run_2.analytic_bound_g_z_M_N (g := g) (z := z) (M := 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1)
    (N := N) (η := 1 / (4 * ((j : ℝ) + 1))) (by positivity)
    (by rw [h_coord]; field_simp; nlinarith)
    (by push_cast; field_simp; nlinarith) hMN
  have theorem_aux := hdiff z g N (by omega) hg
  have hpc := hper (minimal_squarefree_gap z g) _ zero_character_bounded_denominator (fun m => h_intro_var_2 z g m) N
  have q_ne_zero_x : (0 : ℝ) < ((z.factorial ^ 2 : ℕ) : ℝ) := by exact_mod_cast zero_character_bounded_denominator
  generalize ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ first_squarefree_gap m = g}.ncard : ℝ) = a at *
  generalize ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ minimal_squarefree_gap z g m}.ncard : ℝ) = b at *
  generalize ({m : ℕ | m < z.factorial ^ 2 ∧ minimal_squarefree_gap z g m}.ncard : ℝ) = c at *
  generalize ((z.factorial ^ 2 : ℕ) : ℝ) = q at *
  have h_two_q_le_exp : 2 * q ≤ 1 / (4 * ((j : ℝ) + 1)) * N := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; nlinarith
  have h_sum_bound_8 : |a - c / q * N| ≤ 1 / (2 * ((j : ℝ) + 1)) * N := by
    calc |a - c / q * N| ≤ |a - b| + |b - c / q * N| := abs_sub_le a b _
      _ ≤ 1 / (4 * ((j : ℝ) + 1)) * N + 1 / (4 * ((j : ℝ) + 1)) * N := by linarith
      _ = 1 / (2 * ((j : ℝ) + 1)) * N := by field_simp; ring
  have e : a / N - c / q = (a - c / q * N) / N := by field_simp
  rw [e, abs_div, abs_of_pos h_pos_n, div_le_iff₀ h_pos_n]
  exact h_sum_bound_8

end squarefree_density_bound

open squarefree_density_bound in
theorem main_implication_b_equal_sums_powers_main_3 : squarefree_density_bound := by
  intro hper h_intro_var_2 hdiff g hg j N N' hN hN'
  have hM : ∀ {N}, factorial_weighted_expression g j ≤ N → 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g ≤ N :=
    fun h => by unfold factorial_weighted_expression at h; omega
  have hq : ∀ {N}, factorial_weighted_expression g j ≤ N → 8 * (j + 1) * (8 * (g + 1) * (j + 1) + 1).factorial ^ 2 ≤ N :=
    fun h => by unfold factorial_weighted_expression at h; omega
  have h1 := squarefree_density_bound_2 hper h_intro_var_2 hdiff hg rfl (hM hN) (hq hN)
  have h2 := squarefree_density_bound_2 hper h_intro_var_2 hdiff hg rfl (hM hN') (hq hN')
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) := by
        rw [abs_sub_comm] at h2; exact add_le_add h1 h2
    _ = 1 / ((j : ℝ) + 1) := by field_simp; ring

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
