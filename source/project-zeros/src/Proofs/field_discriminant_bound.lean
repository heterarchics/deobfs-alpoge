module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.cone_foldr_summability

theorem field_discriminant_bound {β T R₀ Ord : ℝ} {k q : ℕ} (hT : 100 ≤ T) (hβ : T ^ 200 ≤ β) (hk : T ^ 60 ≤ k)
    (hq : β / T ^ 10 ≤ q) (hq' : (q : ℝ) ≤ β / T ^ 10 + 1) (hR₀ : 0 ≤ R₀) (h_r0_upper_bound : R₀ ≤ 3 * β * T ^ 6)
    (witness_exists_2 : 0 ≤ Ord) (ord_upper_bound : Ord ≤ β ^ 2 * T ^ 40) :
    2 * (β / T ^ 9) + √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ β / T := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have hP : 0 < T ^ 10 := by positivity
  obtain ⟨B, b_def⟩ : ∃ B : ℝ, B = β / T ^ 10 := ⟨_, rfl⟩
  rw [← b_def] at hq hq'
  have beta_eq_sum : β = B * T ^ 10 := by rw [b_def, div_mul_cancel₀ _ hP.ne']
  clear b_def
  subst beta_eq_sum
  have pow_le_bound : T ^ 190 ≤ B := by
    have h : T ^ 190 * T ^ 10 ≤ B * T ^ 10 := by rw [← pow_add]; exact hβ
    exact le_of_mul_le_mul_right h hP
  have hB : 100 ≤ B := le_trans hT (le_trans (le_self_pow₀ analytic_approx (by norm_num)) pow_le_bound)
  have hB0 : 0 < B := by linarith
  have transition_matrix_existence : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have zero_character_bounded_denominator : (0 : ℝ) < q := by linarith
  have q_in_weight_submodule : (0 : ℝ) < q * k := mul_pos zero_character_bounded_denominator transition_matrix_existence
  have rationals_in_subring : Ord / (q * k) ≤ B := by
    rw [div_le_iff₀ q_in_weight_submodule]
    calc Ord ≤ (B * T ^ 10) ^ 2 * T ^ 40 := ord_upper_bound
      _ = B * (B * T ^ 60) := by ring
      _ ≤ B * (q * k) := mul_le_mul_of_nonneg_left (mul_le_mul hq hk (by positivity) zero_character_bounded_denominator.le) hB0.le
  have hR : R₀ ≤ 3 * (B * T ^ 16) := by
    calc R₀ ≤ 3 * (B * T ^ 10) * T ^ 6 := h_r0_upper_bound
      _ = 3 * (B * T ^ 16) := by ring
  have spectrum_map_comp : 1 ≤ B * T ^ 16 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ analytic_approx)
  have norm_inv_two_rat_le_one : (q : ℝ) ≤ 2 * B := by linarith
  have t1 : (q : ℝ) * R₀ ≤ (2 * B) * (3 * (B * T ^ 16)) := mul_le_mul norm_inv_two_rat_le_one hR hR₀ (by linarith)
  have t2 : (R₀ + 1) * Ord / (q * k) ≤ (4 * (B * T ^ 16)) * B := by
    rw [mul_div_assoc]
    exact mul_le_mul (by linarith) rationals_in_subring (div_nonneg witness_exists_2 q_in_weight_submodule.le) (by linarith)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : 20 * (R₀ + 1) ≤ B * (B * T ^ 16) := by
    have h80 := mul_le_mul_of_nonneg_right (show (80 : ℝ) ≤ B by linarith)
      (show 0 ≤ B * T ^ 16 by positivity)
    linarith
  have hsq : (17 * (B * T ^ 8)) ^ 2 = 289 * (B * (B * T ^ 16)) := by ring
  have h_lin_form_bound : 0 ≤ B * (B * T ^ 16) := by positivity
  have opaque_X_property_from_group_data : 4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1)) ≤ (17 * (B * T ^ 8)) ^ 2 := by
    have e1 : 8 * (q : ℝ) * R₀ = 8 * (q * R₀) := by ring
    have e2 : 4 * (R₀ + 1) * Ord / (q * k) = 4 * ((R₀ + 1) * Ord / (q * k)) := by ring
    have eval_rename_sum_inr_eq_aeval_map : (2 * B) * (3 * (B * T ^ 16)) = 6 * (B * (B * T ^ 16)) := by ring
    have bounded_rational_projection_from_linear_map : (4 * (B * T ^ 16)) * B = 4 * (B * (B * T ^ 16)) := by ring
    rw [hsq, e1, e2]
    linarith
  have hS : √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ 17 * (B * T ^ 8) :=
    (Real.sqrt_le_left (by positivity)).mpr opaque_X_property_from_group_data
  have hr : B * T ^ 10 / T = B * T ^ 9 := by
    rw [div_eq_iff valuation_subring_integral.ne']
    ring
  have power_simplify : B * T ^ 10 / T ^ 9 = B * T := by
    rw [div_eq_iff (pow_pos valuation_subring_integral 9).ne']
    ring
  have h1 : B * T ≤ B * T ^ 8 := by
    have : T ≤ T ^ 8 := le_self_pow₀ analytic_approx (by norm_num)
    exact mul_le_mul_of_nonneg_left this hB0.le
  have h_sub_ne_zero : 100 * (B * T ^ 8) ≤ B * T ^ 9 := by
    calc 100 * (B * T ^ 8) ≤ T * (B * T ^ 8) := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = B * T ^ 9 := by ring
  have z_sub_x_ne_zero : 0 ≤ B * T ^ 8 := by positivity
  rw [hr, power_simplify]
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.cone_foldr_summability
