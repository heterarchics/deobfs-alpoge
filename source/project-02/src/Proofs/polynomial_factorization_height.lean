import Proofs.diophantine_height_bounds_2
import Proofs.height_bound_transcendence_2

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds_4
open NumberField height_bound_transcendence

theorem polynomial_factorization_height_bound : factorization_bound_statement :=
  main_result_157 base_case_theorem_holds finite_place_uniformizer_existence
    (five_hypotheses_to_rational_and_integrality valuation_finiteness_result derivation_ratio_height_bound_holds (main_theorem_height_bound_transcendence derivation_ratio_height_bound_holds) finite_place_uniformizer_existence cramer_vector)
    main_result_37 mk_n_pair auxiliary_relation_transfer_height_bound_transcendence_3

theorem half_module : integral_data := by
  intro d δ K _ _ i G H hd hG good_poly_bound hH P hP j
  obtain ⟨N, h_power_bound_2, G', α, β, lam, hD, hS, existence_special_eigenvector⟩ := polynomial_factorization_height_bound δ K i G H hG good_poly_bound hH
  rw [hd] at hS existence_special_eigenvector
  have hT := diophantine_approximation_bound_main (28 * δ ^ 9) N d K hd G' α β lam hD
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have hδ : (2 : ℝ) ≤ δ := by exact_mod_cast hD.N2.trans h_power_bound_2
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have h_alg_indep_apply : 0 ≤ H := (ht_nonneg_height_degree_bounds_3 _).trans (hH 0)
  have hL := log_discriminant_nonneg_lift_growth_bounds K
  have h_delta_pow_le_bound : (δ : ℝ) ≤ δ * d := le_mul_of_one_le_right (by positivity) hdR
  have hX : (2 : ℝ) ≤ 15 * δ * d := by linarith
  have hc : ((δ : ℝ) * d + 2) ^ 200 ≤ (15 * δ * d : ℝ) ^ 200 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hc' : ((δ : ℝ) + 2) ^ 6 ≤ (15 * δ * d : ℝ) ^ 200 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsize : (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) ≤ (15 * δ * d : ℝ) ^ 10 := by
    have : 15 * (28 * δ ^ 9) * N * d ≤ (15 * δ * d) ^ 10 :=
      calc 15 * (28 * δ ^ 9) * N * d ≤ 15 * (28 * δ ^ 9) * δ * d := by gcongr
        _ = 420 * δ ^ 10 * d := by ring
        _ ≤ 15 ^ 10 * δ ^ 10 * d ^ 10 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.le_self_pow (by norm_num) d)
        _ = (15 * δ * d) ^ 10 := by ring
    exact_mod_cast this
  have he : 10 * (7 * 10 ^ 15 * d) + 2 * 200 + 2 ≤ 10 ^ 17 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 17 * d = e' at he ⊢
  have h_trace_mem : (0 : ℝ) ≤ 15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d := by positivity
  have hY := (pow_le_pow_left₀ h_trace_mem hsize e).trans_eq (pow_mul _ _ _).symm
  generalize ((δ : ℝ) * d + 2) ^ 200 = c at hc hS existence_special_eigenvector
  generalize ((δ : ℝ) + 2) ^ 6 = c' at hc' existence_special_eigenvector
  generalize (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) = Y at hT hY h_trace_mem
  generalize (15 * δ * d : ℝ) = X at hX hc hc' hY ⊢
  rcases existence_special_eigenvector P hP j with h | ⟨s, t, hst, h⟩
  · exact h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))
  · exact transfer hX h_alg_indep_apply hL (pow_nonneg h_trace_mem e) hY he
      (hS.trans (mul_le_mul hc (by linarith) (by linarith) (by positivity))) ((hT s t hst).trans_eq (by ring))
      (h.trans (mul_le_mul hc' (by linarith) (by linarith [ht_nonneg_height_degree_bounds_3 t]) (by positivity)))

end bounded_height_framework.diophantine_height_bounds_4
