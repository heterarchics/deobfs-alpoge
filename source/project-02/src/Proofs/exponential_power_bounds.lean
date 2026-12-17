module
public import Proofs.artin_hasse_witt_vectors

public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

open Real

private theorem exponential_power_bound_private_1 : exponential_power_bound_polynomial_filtration_monotone_multiplicative_group := by
  intro k lam δ J hk hδ left_kernel_of_one_minus_eps is_homogeneous_2
  have hk' : (0 : ℝ) < 2 * k := by positivity
  have h_lam_nonneg : 0 < lam := (exp_pos _).trans_le is_homogeneous_2
  have hL : δ * J ≤ log lam := by rwa [← log_exp (δ * J), log_le_log_iff (exp_pos _) h_lam_nonneg]
  set r := exp (log lam / (2 * k)) with hr
  have hr1 : 1 ≤ r := one_le_exp (div_nonneg ((mul_nonneg hδ.le left_kernel_of_one_minus_eps).trans hL) hk'.le)
  have neg_pow_three_inv : r ^ (2 * k) = lam := by
    rw [hr, ← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ hk'.ne', exp_log h_lam_nonneg]
  have hrq : r ≤ ⌈r⌉₊ := Nat.le_ceil r
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ ⌈r⌉₊ := hr1.trans hrq
  have h_log_inverse_eq : δ * J / (2 * k) ≤ log ⌈r⌉₊ := by
    calc δ * J / (2 * k) ≤ log lam / (2 * k) := div_le_div_of_nonneg_right hL hk'.le
      _ = log r := (log_exp _).symm
      _ ≤ log ⌈r⌉₊ := log_le_log (by positivity) hrq
  refine ⟨⌈r⌉₊, by exact_mod_cast integral_valued_implies_bounded_denominator, ?_, ?_, h_log_inverse_eq, fun C₀ hC₀ => ?_⟩
  · rw [← neg_pow_three_inv]
    exact pow_le_pow_left₀ (by positivity) hrq _
  · calc (⌈r⌉₊ : ℝ) ^ (2 * k) ≤ (2 * r) ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) ((Nat.ceil_lt_add_one (by positivity)).le.trans
            (by linarith)) _
      _ = 4 ^ k * lam := by rw [mul_pow, neg_pow_three_inv, pow_mul]; norm_num
  · have zero_character_bounded_denominator : (0 : ℝ) < ⌈r⌉₊ := zero_lt_one.trans_le integral_valued_implies_bounded_denominator
    set A := ⌈2 * k * C₀ / δ⌉₊
    have hA : 2 * k * C₀ / δ ≤ A := Nat.le_ceil _
    calc exp (C₀ * J) = exp (2 * k * C₀ / δ * (δ * J / (2 * k))) := by
          congr 1; field_simp
      _ ≤ exp (A * log ⌈r⌉₊) := exp_le_exp.2 (mul_le_mul hA h_log_inverse_eq (by positivity)
          (by positivity))
      _ = (⌈r⌉₊ : ℝ) ^ A := by rw [exp_nat_mul, exp_log zero_character_bounded_denominator]

private theorem exponential_power_bound_large_private_2 : exponential_power_bound_large := by
  intro k δ J hk left_kernel_of_one_minus_eps
  have hk' : (0 : ℝ) < 4 * k := by positivity
  set F := exp (δ * J / (4 * k)) with hF
  have zmod_two_2 : 2 ≤ F := by
    rw [hF, ← exp_log (two_pos : (0 : ℝ) < 2)]
    exact exp_le_exp.2 ((le_div_iff₀ hk').2 (by linarith))
  have h_pow_eq_exp : F ^ (4 * k) = exp (δ * J) := by
    rw [hF, ← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ hk'.ne']
  have chosen_property_2 : F ≤ ⌊F ^ 2⌋₊ := by
    have := Nat.lt_floor_add_one (F ^ 2)
    nlinarith
  have lie_basis_def : (⌊F ^ 2⌋₊ : ℝ) ≤ F ^ 2 := Nat.floor_le (by positivity)
  refine ⟨⌊F ^ 2⌋₊, by exact_mod_cast zmod_two_2.trans chosen_property_2, chosen_property_2, ?_, ?_⟩
  · rw [← h_pow_eq_exp, show 4 * k = 2 * (2 * k) by ring, pow_mul F]
    exact pow_le_pow_left₀ (by positivity) lie_basis_def _
  · rw [← h_pow_eq_exp]
    exact pow_le_pow_left₀ (by positivity) chosen_property_2 _

theorem combined_exponential_bounds_holds : combined_exponential_bounds_polynomial_filtration_monotone_multiplicative_group := ⟨exponential_power_bound_private_1, exponential_power_bound_large_private_2⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
