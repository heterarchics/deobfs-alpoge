import Proofs.degree_height_bounds
import Proofs.transcendental_derivation_data
import Proofs.auxiliary_height_bound_poly
import Proofs.degree_valuation_bounds
import Proofs.pushforward_root_multiplicity
import Proofs.over_multiplicity_unique
import Proofs.derivation_z_power_identities
import Proofs.house_gauss_norm_bounds
import Proofs.polynomial_inequality_division
import Proofs.valuation_ring_transcendence
import Proofs.height_inequality_bounds
import Proofs.valuation_exp_log_bounds
import Proofs.transcendental_val_approximation

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds
open bounded_height_framework bounded_height_framework.counting_degree_bounds
open NumberField height_bound_transcendence house_gauss_norm_bounds

theorem polynomial_factorization_height_bound : reduction_to_univariate :=
  main_existence_theorem_house_gauss_norm_bounds base_case_theorem_holds main_approximation_property_holds_house_gauss_norm_bounds
    (instance_house_gauss_norm_bounds valuation_finiteness_statement_house_gauss_norm_bounds valuation_derivative_bound_house_gauss_norm_bounds_3 (main_theorem_9 valuation_derivative_bound_house_gauss_norm_bounds_3) main_approximation_property_holds_house_gauss_norm_bounds scaled_exponent_map)
    main_result_3 secondary_index_pair multivariate_relation_bound_main

theorem half_module : integral_data := by
  intro d δ K _ _ i G H hd hG good_poly_bound hH P hP j
  obtain ⟨N, h_power_bound, G', α, β, lam, hD, hS, existence_special_eigenvector⟩ := polynomial_factorization_height_bound δ K i G H hG good_poly_bound hH
  rw [hd] at hS existence_special_eigenvector
  have hT := modified_gamma (28 * δ ^ 9) N d K hd G' α β lam hD
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have hδ : (2 : ℝ) ≤ δ := by exact_mod_cast hD.N2.trans h_power_bound
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have h_alg_indep_apply : 0 ≤ H := (normalized_log_height_nonneg_number_field_log_height_bounds _).trans (hH 0)
  have hL := log_abs_discriminant_nonneg_diophantine_height_bounds_6 K
  have h_delta_pow_le_bound : (δ : ℝ) ≤ δ * d := le_mul_of_one_le_right (by positivity) hdR
  have hX : (2 : ℝ) ≤ 15 * δ * d := by linarith
  have hc : ((δ : ℝ) * d + 2) ^ 200 ≤ (15 * δ * d : ℝ) ^ 200 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hc' : ((δ : ℝ) + 2) ^ 6 ≤ (15 * δ * d : ℝ) ^ 200 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsize : (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) ≤ (15 * δ * d : ℝ) ^ 10 := by
    have : 15 * (28 * δ ^ 9) * N * d ≤ (15 * δ * d) ^ 10 :=
      calc 15 * (28 * δ ^ 9) * N * d ≤ 15 * (28 * δ ^ 9) * δ * d := by gcongr
        _ = 420 * δ ^ 10 * d := by ring
        _ ≤ 15 ^ 10 * δ ^ 10 * d ^ 10 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.le_self_pow (by norm_num) d)
        _ = (15 * δ * d) ^ 10 := by ring
    exact_mod_cast this
  have he : 10 * (16 * 10 ^ 7 * d) + 2 * 200 + 2 ≤ 2 * 10 ^ 9 * d := by omega
  have hf : 10 * (31 * 10 ^ 14 * d) + 200 ≤ 4 * 10 ^ 16 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 9 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = f at hT hf
  generalize 4 * 10 ^ 16 * d = f' at hf ⊢
  have h_trace_mem : (0 : ℝ) ≤ 15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d := by positivity
  have hY := (pow_le_pow_left₀ h_trace_mem hsize e).trans_eq (pow_mul _ _ _).symm
  have hB := (pow_le_pow_left₀ h_trace_mem hsize f).trans_eq (pow_mul _ _ _).symm
  generalize ((δ : ℝ) * d + 2) ^ 200 = c at hc hS existence_special_eigenvector
  generalize ((δ : ℝ) + 2) ^ 6 = c' at hc' existence_special_eigenvector
  generalize (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) = Y at hT hY hB h_trace_mem
  generalize (15 * δ * d : ℝ) = X at hX hc hc' hY hB ⊢
  rcases existence_special_eigenvector P hP j with h | ⟨s, t, hst, h⟩
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega)))
      (by linarith) (by linarith) (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · exact transfer hX h_alg_indep_apply hL (pow_nonneg h_trace_mem e) hY hB he hf
      (hS.trans (mul_le_mul hc (by linarith) (by linarith) (by positivity)))
      ((hT s t hst).trans_eq (by ring))
      (h.trans (mul_le_mul hc' (by linarith) (by linarith [normalized_log_height_nonneg_number_field_log_height_bounds t]) (by positivity)))

end multivariate_polynomial_homogeneous.counting_degree_bounds
