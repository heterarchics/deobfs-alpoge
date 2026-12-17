import Proofs.unimodular_tower_bounds
import Proofs.unimodular_matrix_height
import Proofs.poly_coeff_sum_bounds_2

noncomputable section
namespace bounded_height_framework.number_field_height
open NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework.V.algebraic_independence_bounding (has_small_degree_annihilator)
open diophantine_approximation_height_bounds (sub_fin_succ)

private theorem tower_le_two_pow (h x : ℕ) : x ≤ sub_fin_succ h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (Nat.lt_two_pow_self).le

private theorem height_bound_via_finite_places (E : ℕ → ℕ) (hQ : polynomial_height_and_nat_abs_sum E) {g n B : ℕ} (hn : n ≤ g) (h_g_dominates : g + 2 ≤ B)
    (hb_applied : E ((g + 2) ^ 2) ≤ B) (F : Type) [Field F] [NumberField F] (hT₀ : 0 ≤ height_error_bound (E ((g + 2) ^ 2)) F)
    (hB : 2 * Real.log (n + 1) + 2 * height_error_bound (E ((g + 2) ^ 2)) F ≤ height_error_bound B F) (x : Fin n → F) :
    has_small_degree_annihilator B x ∨ logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), height_bound_specialization.local_height_weight w) +
      finrank ℚ F * height_error_bound B F := by
  by_cases hz : ∃ k, theta_kernel_operator_norm.eval_sum_or_single x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, theta_kernel_operator_norm.mvpoly_linear_nonzero id, theta_kernel_operator_norm.sum_of_variables_height_bound (by omega) id, ?_⟩
      simpa [theta_kernel_operator_norm.eval_sum_or_single] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, theta_kernel_operator_norm.mvpoly_variable_satisfies (by omega) i, by simpa [theta_kernel_operator_norm.eval_sum_or_single] using hk⟩
  push Not at hz
  have hQ' := hQ ((g + 2) ^ 2) (Fin n) Empty (Option (Fin n)) (fun e => e.elim)
    (fun k => k.elim (1 + ∑ i, X (Sum.inl i)) fun i => X (Sum.inl i)) (fun _ => 1)
    (by simp; nlinarith) (fun e => e.elim)
    (fun k => by
      cases k with
      | none => exact ⟨theta_kernel_operator_norm.sum_of_variables_height_bound (by nlinarith) _, theta_kernel_operator_norm.one_has_property _⟩
      | some i => exact ⟨theta_kernel_operator_norm.mvpoly_variable_satisfies (by nlinarith) _, theta_kernel_operator_norm.one_has_property _⟩)
    F (Sum.elim x fun e => e.elim) (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim)
    (theta_kernel_operator_norm.eval_sum_or_single x) theta_kernel_operator_norm.kronecker_delta_shifted
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun k => by cases k <;> simp [theta_kernel_operator_norm.eval_sum_or_single])
    (fun s k => by
      cases k with
      | none => simp [theta_kernel_operator_norm.kronecker_delta_shifted, Fintype.sum_sum_type, pderiv_X, Pi.single_apply, Finset.filter_eq']
      | some i => simp [theta_kernel_operator_norm.kronecker_delta_shifted, pderiv_X, Pi.single_apply])
  rcases hQ' with hE | cubic_diophantine_bound_for_helper_fn
  · left
    obtain ⟨H, h_alg_indep_apply, h_second_component_11, h_remaining_11⟩ := hE
    exact ⟨H, h_alg_indep_apply, theta_kernel_operator_norm.integrality_degree_monotone_polynomial_homogenization_lift h_second_component_11 (by omega), h_remaining_11⟩
  right
  obtain ⟨a, b, ha, hb, ideal_restriction_norm_bound⟩ := theta_kernel_operator_norm.log_height_decomposition_bound_ackermann_bound_and_interpolation x hz
  have bound_monotone_exponent := cubic_diophantine_bound_for_helper_fn a b ha hb
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at bound_monotone_exponent
  set Y := logHeight (Fin.cons 1 x : Fin (n + 1) → F)
  set N := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), height_bound_specialization.local_height_weight w
  set d := finrank ℚ F
  set T₀ := height_error_bound (E ((g + 2) ^ 2)) F
  set T := height_error_bound B F
  have hY : 0 ≤ Y := logHeight_nonneg _
  have hN : 0 ≤ N := finsum_nonneg fun w => finsum_nonneg fun _ => theta_kernel_operator_norm.finite_place_value_nonneg w
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * Y := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => theta_kernel_operator_norm.log_height_one_le_cons_ackermann_bound_and_interpolation x i
  have hc := theta_kernel_operator_norm.log_height_cons_bound_ackermann_bound_and_interpolation x
  set α : ℝ := 1 / ((((g + 2) ^ 2 : ℕ) : ℝ) + 1) with h_alpha_def
  have hα0 : 0 ≤ α := one_div_nonneg.2 (by positivity)
  have alpha_n_bound : α * n ≤ 1 / (g + 2) := by
    have hng : (n : ℝ) * (g + 2) ≤ (((g + 2) ^ 2 : ℕ) : ℝ) + 1 := by
      have : n * (g + 2) ≤ (g + 2) ^ 2 + 1 := by nlinarith
      exact_mod_cast this
    rw [h_alpha_def, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have alpha_s_le : α * ∑ i, logHeight₁ (x i) ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right alpha_n_bound hY)
  have h_log_nonneg_16 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  set K : ℝ := d * Real.log (n + 1) + d * T₀ with h_k_def_2
  have hK0 : 0 ≤ K := by positivity
  have y_upper_bound : Y - 1 / (g + 2) * Y ≤ N + K := by
    have := hc
    linarith
  have h_bound_plus_kappa : Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + K) := by
    have fiber_product_construction : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [fiber_product_construction]
    exact mul_le_mul_of_nonneg_left y_upper_bound (by positivity)
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ d * T := by
    have hg1 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ = d * (2 * Real.log (n + 1) + 2 * T₀) := by rw [h_k_def_2]; ring
      _ ≤ d * T := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg d)
  nlinarith

theorem conjecture_f_complexity_bound : conjecture_F := by
  intro hS poly_unit_derivative hF g n hn F _ _ x
  beta_reduce
  have h_house_bound_2 := theta_kernel_operator_norm.four_times_f_cubic_plus_one_le_f_pow_thirty g
  have h_g_dominates : g + 2 ≤ sub_fin_succ 3 (10 ^ 26 * (g + 1) ^ 30) := by
    refine le_trans ?_ (tower_le_two_pow 3 _)
    calc g + 2 ≤ 1 * (g + 1) ^ 30 + 1 * (g + 1) ^ 30 := by
          have := Nat.le_self_pow (by norm_num : 30 ≠ 0) (g + 1); omega
      _ ≤ 10 ^ 26 * (g + 1) ^ 30 := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
  have hT₀ : 0 ≤ height_error_bound (sub_fin_succ 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) F := by
    obtain ⟨-, h⟩ := hS F
    obtain ⟨h1, h2, -⟩ := h (sub_fin_succ 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1)
    rw [h2]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact height_bound_via_finite_places (fun g => sub_fin_succ 3 (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1) (poly_unit_derivative hS _ hF) hn h_g_dominates
    (by omega) F hT₀ (theta_kernel_operator_norm.log_plus_two_v_le_v_of_le_g hS hn F) x

end bounded_height_framework.number_field_height
