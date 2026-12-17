module
public import Proofs.field_valuation_data
import Proofs.sieve_polynomial_bounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_bound_chains
open additive_combinatorics_sieve

theorem field_bound_chain {T β Λ : ℝ} {a cH aH c : ℕ} (h_sc_lower_bound : 100 ≤ T) (h_bound_122 : T ^ c ≤ β) (hΛ : (β * T) ^ c ≤ Λ)
    (hom_component_ne_zero : aH = a * cH) (ha : 1 ≤ a) (hc : 20 * (aH + 2 * a) ≤ c) (h_c_sq_bound : 4 * (a + 1) ≤ c) :
    T ≤ (β * T ^ a) ^ (cH + 1) ∧ (T ^ a)⁻¹ ≤ 1 / T ∧ β⁻¹ ≤ ((T ^ a)⁻¹ / T) ^ 4 ∧
      ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ^ 20 ≤ Λ ∧ (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
  have analytic_approx : 1 ≤ T := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have one_le_exp_beta : 1 ≤ β := (one_le_pow₀ analytic_approx).trans h_bound_122
  have beta_in_t : 1 ≤ β * T := by nlinarith
  have t_pow_le_truncation : ∀ m, m ≤ c → T ^ m ≤ β := fun m hm => (pow_le_pow_right₀ analytic_approx hm).trans h_bound_122
  have last_component_8 : T ≤ T ^ a := le_self_pow₀ analytic_approx (by omega)
  have h_pow : β * T ^ a ≤ (β * T) ^ a := field_bound_chains.power_bound_cs one_le_exp_beta valuation_subring_integral.le (by omega)
  have h_one_le_beta : 1 ≤ β * T ^ a := one_le_mul_of_one_le_of_one_le one_le_exp_beta (analytic_approx.trans last_component_8)
  have h_map_eq : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) := by gcongr
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, hom_component_ne_zero]; ring_nf
  have h_pow_ineq_8 : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + 2 * a) := by
    have h2 : T ^ a ≤ (β * T) ^ a := by
      gcongr; exact le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
    calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a := by gcongr
      _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; ring_nf
  refine ⟨(last_component_8.trans (le_mul_of_one_le_left (by positivity) one_le_exp_beta)).trans (le_self_pow₀ h_one_le_beta (by omega)),
    by rw [one_div]; exact inv_anti₀ valuation_subring_integral last_component_8, ?_, ?_, h_map_eq⟩
  · have h : ((T ^ a)⁻¹ / T) ^ 4 = (T ^ (4 * (a + 1)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (t_pow_le_truncation _ h_c_sq_bound)
  · rw [div_inv_eq_mul]
    calc ((β * T ^ a) ^ (cH + 1) * T ^ a) ^ 20 ≤ ((β * T) ^ (aH + 2 * a)) ^ 20 := by gcongr
      _ = (β * T) ^ (20 * (aH + 2 * a)) := by rw [← pow_mul]; ring_nf
      _ ≤ (β * T) ^ c := pow_le_pow_right₀ beta_in_t hc
      _ ≤ Λ := hΛ

theorem field_bound_with_max {T β Λ G e : ℝ} {integral_valuation_lift shifted_val_difference c : ℕ} (h_sc_lower_bound : 100 ≤ T) (h_bound_122 : T ^ c ≤ β)
    (hΛ : (β * T) ^ c ≤ Λ) (hG : T ≤ G) (he0 : 0 < e) (term_puulbx : (G / e) ^ 20 ≤ Λ) (hee : e ≤ (T ^ (20 * integral_valuation_lift))⁻¹)
    (iterated_deriv_eq : 20 ≤ shifted_val_difference) (hc : 20 * (shifted_val_difference + 20 * integral_valuation_lift) ≤ c) (h_c_sq_bound : 4 * (20 * integral_valuation_lift + 20) ≤ c) (h_divisibility_2 : 1 ≤ integral_valuation_lift) :
    T ^ 20 ≤ max G ((β * T) ^ shifted_val_difference) ∧ (T ^ (20 * integral_valuation_lift))⁻¹ ≤ 1 / T ^ 20 ∧
      β⁻¹ ≤ ((T ^ (20 * integral_valuation_lift))⁻¹ / T ^ 20) ^ 4 ∧ (max G ((β * T) ^ shifted_val_difference) / (T ^ (20 * integral_valuation_lift))⁻¹) ^ 20 ≤ Λ := by
  have analytic_approx : 1 ≤ T := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have one_le_exp_beta : 1 ≤ β := (one_le_pow₀ analytic_approx).trans h_bound_122
  have beta_in_t : 1 ≤ β * T := by nlinarith
  have h_t20_pos : 0 < T ^ 20 := by positivity
  have h_analyticity_2 : T ^ 20 ≤ T ^ (20 * integral_valuation_lift) := pow_le_pow_right₀ analytic_approx (by omega)
  refine ⟨?_, by rw [one_div]; exact inv_anti₀ h_t20_pos h_analyticity_2, ?_, ?_⟩
  · refine le_max_of_le_right ?_
    calc T ^ 20 ≤ (β * T) ^ 20 := by gcongr; exact le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
      _ ≤ (β * T) ^ shifted_val_difference := pow_le_pow_right₀ beta_in_t iterated_deriv_eq
  · have h : ((T ^ (20 * integral_valuation_lift))⁻¹ / T ^ 20) ^ 4 = (T ^ (4 * (20 * integral_valuation_lift + 20)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ analytic_approx h_c_sq_bound).trans h_bound_122)
  · rcases le_total G ((β * T) ^ shifted_val_difference) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have h2 : T ^ (20 * integral_valuation_lift) ≤ (β * T) ^ (20 * integral_valuation_lift) := by
        gcongr; exact le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
      calc ((β * T) ^ shifted_val_difference * T ^ (20 * integral_valuation_lift)) ^ 20 ≤ ((β * T) ^ shifted_val_difference * (β * T) ^ (20 * integral_valuation_lift)) ^ 20 := by gcongr
        _ = (β * T) ^ (20 * (shifted_val_difference + 20 * integral_valuation_lift)) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ beta_in_t hc
        _ ≤ Λ := hΛ
    · rw [max_eq_left h]
      refine le_trans ?_ term_puulbx
      have h_min_spec : 0 ≤ G := by linarith
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left h_min_spec he0 hee) 20

end additive_combinatorics_sieve.Field.field_galois_approximation.field_bound_chains
