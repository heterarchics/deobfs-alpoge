module
public import Proofs.field_valuation_data
import Proofs.sieve_polynomial_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_bound_chains
open additive_combinatorics_sieve

theorem field_bound_chain {T β Λ : ℝ} {a cH aH c : ℕ} (h_sc_lower_bound : 100 ≤ T) (h_bound_114 : T ^ c ≤ β) (hΛ : (β * T) ^ c ≤ Λ)
    (hom_component_ne_zero : aH = a * cH) (ha : 1 ≤ a) (hc : 20 * (aH + 2 * a) ≤ c) (h_c_sq_bound : 4 * (a + 1) ≤ c) :
    T ≤ (β * T ^ a) ^ (cH + 1) ∧ (T ^ a)⁻¹ ≤ 1 / T ∧ β⁻¹ ≤ ((T ^ a)⁻¹ / T) ^ 4 ∧
      ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ^ 20 ≤ Λ ∧ (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
  have analytic_approx_3 : 1 ≤ T := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have one_le_exp_beta : 1 ≤ β := (one_le_pow₀ analytic_approx_3).trans h_bound_114
  have beta_in_t : 1 ≤ β * T := by nlinarith
  have t_pow_le_truncation : ∀ m, m ≤ c → T ^ m ≤ β := fun m hm => (pow_le_pow_right₀ analytic_approx_3 hm).trans h_bound_114
  have last_component_6 : T ≤ T ^ a := le_self_pow₀ analytic_approx_3 (by omega)
  have h_pow : β * T ^ a ≤ (β * T) ^ a := field_bound_chains.power_bound_cs one_le_exp_beta valuation_subring_integral.le (by omega)
  have h_one_le_beta : 1 ≤ β * T ^ a := one_le_mul_of_one_le_of_one_le one_le_exp_beta (analytic_approx_3.trans last_component_6)
  have h_map_eq : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) := by gcongr
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, hom_component_ne_zero]; ring_nf
  have h_pow_ineq_3 : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + 2 * a) := by
    have h2 : T ^ a ≤ (β * T) ^ a := by
      gcongr; exact le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
    calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a := by gcongr
      _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; ring_nf
  refine ⟨(last_component_6.trans (le_mul_of_one_le_left (by positivity) one_le_exp_beta)).trans (le_self_pow₀ h_one_le_beta (by omega)),
    by rw [one_div]; exact inv_anti₀ valuation_subring_integral last_component_6, ?_, ?_, h_map_eq⟩
  · have h : ((T ^ a)⁻¹ / T) ^ 4 = (T ^ (4 * (a + 1)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (t_pow_le_truncation _ h_c_sq_bound)
  · rw [div_inv_eq_mul]
    calc ((β * T ^ a) ^ (cH + 1) * T ^ a) ^ 20 ≤ ((β * T) ^ (aH + 2 * a)) ^ 20 := by gcongr
      _ = (β * T) ^ (20 * (aH + 2 * a)) := by rw [← pow_mul]; ring_nf
      _ ≤ (β * T) ^ c := pow_le_pow_right₀ beta_in_t hc
      _ ≤ Λ := hΛ

theorem field_bound_with_max {T β Λ G e : ℝ} {centralizing_element indicator_vec c : ℕ} (h_sc_lower_bound : 100 ≤ T) (h_bound_114 : T ^ c ≤ β)
    (hΛ : (β * T) ^ c ≤ Λ) (hG : T ≤ G) (he0 : 0 < e) (term_ewgtxn : (G / e) ^ 20 ≤ Λ) (hee : e ≤ (T ^ (20 * centralizing_element))⁻¹)
    (iterated_deriv_eq : 20 ≤ indicator_vec) (hc : 20 * (indicator_vec + 20 * centralizing_element) ≤ c) (h_c_sq_bound : 4 * (20 * centralizing_element + 20) ≤ c) (h_divisibility_3 : 1 ≤ centralizing_element) :
    T ^ 20 ≤ max G ((β * T) ^ indicator_vec) ∧ (T ^ (20 * centralizing_element))⁻¹ ≤ 1 / T ^ 20 ∧
      β⁻¹ ≤ ((T ^ (20 * centralizing_element))⁻¹ / T ^ 20) ^ 4 ∧ (max G ((β * T) ^ indicator_vec) / (T ^ (20 * centralizing_element))⁻¹) ^ 20 ≤ Λ := by
  have analytic_approx_3 : 1 ≤ T := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have one_le_exp_beta : 1 ≤ β := (one_le_pow₀ analytic_approx_3).trans h_bound_114
  have beta_in_t : 1 ≤ β * T := by nlinarith
  have h_t20_pos : 0 < T ^ 20 := by positivity
  have h_analyticity_2 : T ^ 20 ≤ T ^ (20 * centralizing_element) := pow_le_pow_right₀ analytic_approx_3 (by omega)
  refine ⟨?_, by rw [one_div]; exact inv_anti₀ h_t20_pos h_analyticity_2, ?_, ?_⟩
  · refine le_max_of_le_right ?_
    calc T ^ 20 ≤ (β * T) ^ 20 := by gcongr; exact le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
      _ ≤ (β * T) ^ indicator_vec := pow_le_pow_right₀ beta_in_t iterated_deriv_eq
  · have h : ((T ^ (20 * centralizing_element))⁻¹ / T ^ 20) ^ 4 = (T ^ (4 * (20 * centralizing_element + 20)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ analytic_approx_3 h_c_sq_bound).trans h_bound_114)
  · rcases le_total G ((β * T) ^ indicator_vec) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have h2 : T ^ (20 * centralizing_element) ≤ (β * T) ^ (20 * centralizing_element) := by
        gcongr; exact le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
      calc ((β * T) ^ indicator_vec * T ^ (20 * centralizing_element)) ^ 20 ≤ ((β * T) ^ indicator_vec * (β * T) ^ (20 * centralizing_element)) ^ 20 := by gcongr
        _ = (β * T) ^ (20 * (indicator_vec + 20 * centralizing_element)) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ beta_in_t hc
        _ ≤ Λ := hΛ
    · rw [max_eq_left h]
      refine le_trans ?_ term_ewgtxn
      have h_min_spec : 0 ≤ G := by linarith
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left h_min_spec he0 hee) 20

end additive_combinatorics_sieve.Field.field_galois_approximation.field_bound_chains
