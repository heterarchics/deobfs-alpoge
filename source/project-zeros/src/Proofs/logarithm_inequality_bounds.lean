module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.grid_index_bounds.three_inequalities_from_log_bounds

theorem exponential_product_inequalities {β h_param_2 B C' x Y : ℝ} {n r G' eq eq₁ w : ℕ} (hβ : 0 < β) (h_last_arg_2 : 0 < h_param_2)
    (hPL : 3 * |B| + |C'| + h_param_2 + 300 / β + 30 ≤ Real.log x) (analytic_coord_subalg : 10 ^ 4 ≤ Real.log x)
    (hn : 1 ≤ n) (hrn : r ≤ n) (hw : (w : ℝ) ≤ 60 * n / β + 1) (hG : (G' : ℝ) ≤ |C'| * Real.log x)
    (heq : (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq) (h_ineq_3 : eq₁ ≤ eq) (h_diff_bound_2 : (eq : ℝ) - eq₁ ≤ h_param_2 * n)
    (hY : Real.log Y ≤ B * Real.log x) :
    3 * (n : ℝ) * Real.log Y + (h_param_2 + 20) * n + 4 * w ≤ eq * Real.log 2 ∧
      6 * n + (G' + 1) * r + 3 * n ≤ eq₁ - 3 * w - 9 * n ∧
      3 * (n : ℝ) * Real.log Y + n ≤ ((eq₁ - 3 * w - 9 * n : ℕ) : ℝ) * Real.log 2 := by
  set L := Real.log x
  have corollary_Q : 0 ≤ 300 / β := by positivity
  have h_sq_eq := abs_nonneg B
  have degree_upper_bound_2 := abs_nonneg C'
  have l_pos : (0 : ℝ) < L := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := by linarith
  have h_finrank_sum : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_min_spec : (0 : ℝ) ≤ G' := Nat.cast_nonneg G'
  have h_gamma_prop : (0 : ℝ) ≤ eq := Nat.cast_nonneg eq
  have hw' : (w : ℝ) ≤ n * L / 5 + n := by
    have h1 : 60 * (n : ℝ) / β = n * (300 / β) / 5 := by ring
    have h2 : (n : ℝ) * (300 / β) ≤ n * L := mul_le_mul_of_nonneg_left (by linarith) quadratic_form_real_part_nonnegativity
    linarith
  have e1 : (n : ℝ) * 10 ^ 4 ≤ n * L := mul_le_mul_of_nonneg_left analytic_coord_subalg quadratic_form_real_part_nonnegativity
  have e2 : (n : ℝ) * (L * 10 ^ 4) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left analytic_coord_subalg l_pos.le) quadratic_form_real_part_nonnegativity
  have eval_rename_sum_inr_eq_aeval_map : (n : ℝ) * (L * L * 10 ^ 4) ≤ n * (L * L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left analytic_coord_subalg (by positivity)) quadratic_form_real_part_nonnegativity
  have h_sep : (n : ℝ) * Real.log Y ≤ n * (|B| * L) := by
    apply mul_le_mul_of_nonneg_left _ quadratic_form_real_part_nonnegativity
    exact hY.trans (mul_le_mul_of_nonneg_right (le_abs_self B) l_pos.le)
  have hnB : (n : ℝ) * (L * (3 * |B|)) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) l_pos.le) quadratic_form_real_part_nonnegativity
  have h_real_part_bound : (n : ℝ) * h_param_2 ≤ n * L := mul_le_mul_of_nonneg_left (by linarith) quadratic_form_real_part_nonnegativity
  have h_locally_noetherian : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  have h_half_log_bound : (eq : ℝ) * (1 / 2) ≤ eq * Real.log 2 := mul_le_mul_of_nonneg_left h_locally_noetherian h_gamma_prop
  have ha : 3 * (n : ℝ) * Real.log Y + (h_param_2 + 20) * n + 4 * w ≤ eq * Real.log 2 := by
    linarith
  have h_extra_36 : ((G' : ℝ) + 1) * r ≤ (|C'| * L + 1) * n :=
    mul_le_mul (by linarith) h_finrank_sum hr0 (by positivity)
  have cost_bound_scaled : (n : ℝ) * (L * |C'|) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) l_pos.le) quadratic_form_real_part_nonnegativity
  have finrank_eq_2 : (6 * n + (G' + 1) * r + 3 * n + (3 * w + 9 * n) : ℝ) ≤ eq₁ := by
    linarith
  have logHeight_nat_bound : 6 * n + (G' + 1) * r + 3 * n + (3 * w + 9 * n) ≤ eq₁ := by exact_mod_cast finrank_eq_2
  have hle : 3 * w + 9 * n ≤ eq₁ := le_trans (Nat.le_add_left _ _) logHeight_nat_bound
  have hb : 6 * n + (G' + 1) * r + 3 * n ≤ eq₁ - 3 * w - 9 * n := by
    rw [Nat.sub_sub]
    exact Nat.le_sub_of_add_le logHeight_nat_bound
  have hcast : ((eq₁ - 3 * w - 9 * n : ℕ) : ℝ) = eq₁ - (3 * w + 9 * n) := by
    rw [Nat.sub_sub, Nat.cast_sub hle]
    push_cast
    ring
  have hle' : (3 * w + 9 * n : ℝ) ≤ eq₁ := by exact_mod_cast hle
  have hD0 : (0 : ℝ) ≤ eq₁ - (3 * w + 9 * n) := by linarith
  have hD : ((eq₁ : ℝ) - (3 * w + 9 * n)) * (1 / 2) ≤ (eq₁ - (3 * w + 9 * n)) * Real.log 2 :=
    mul_le_mul_of_nonneg_left h_locally_noetherian hD0
  refine ⟨ha, hb, ?_⟩
  rw [hcast]
  linarith

end spectral_character_approximation.main_sieve_estimate.grid_index_bounds.three_inequalities_from_log_bounds
