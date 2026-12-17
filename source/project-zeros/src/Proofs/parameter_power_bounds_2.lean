module
public import Proofs.index_type_extension
public import Proofs.weight_sieve_construction

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.cardinality_transport_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core

open Classical

def sum_equiv_lambda_times_fin {m r : ℕ} {Λ : Type} (hr : r < m) : (constrained_pair_type m r Λ ⊕ restricted_index_subtype m r Λ) ⊕ Λ ≃ Λ × Fin (m + 1) where
  toFun := Sum.elim (Sum.elim (fun a => a.1) fun b => b.1) fun ℓ => (ℓ, 0)
  invFun α :=
    if h0 : (α.2 : ℕ) = 0 then Sum.inr α.1
    else if hk : m ≤ (α.2 : ℕ) + r then Sum.inl (Sum.inl ⟨α, hk⟩)
    else Sum.inl (Sum.inr ⟨α, Nat.one_le_iff_ne_zero.2 h0, by omega⟩)
  left_inv := by
    rintro ((⟨α, hk⟩ | ⟨α, h1, h2⟩) | ℓ)
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      simp [h0, hk]
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      have hk : ¬ m ≤ (α.2 : ℕ) + r := by omega
      simp [h0, hk]
    · simp
  right_inv := by
    rintro ⟨ℓ, s⟩
    by_cases h0 : (s : ℕ) = 0
    · have hs : s = 0 := Fin.ext h0
      subst hs
      simp
    · by_cases hk : m ≤ (s : ℕ) + r
      · simp [h0, hk]
      · simp [h0, hk]

theorem card_sum_type_eq_card_mul_m {m r : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (hr : r < m) :
    Fintype.card (constrained_pair_type m r Λ ⊕ restricted_index_subtype m r Λ) = Fintype.card Λ * m := by
  have h := Fintype.card_congr (sum_equiv_lambda_times_fin (Λ := Λ) hr)
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.mul_succ] at h
  exact Nat.add_right_cancel h

theorem transport_equal_params {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {P P' : σ → grid_function_type} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε lo U δ : ℝ}
    (hP : P = P') (hq : q = q') (s : approximation_data_admissible_function_sieve w sc h η P q D R o ε)
    (hA : zmod_equidistribution_main.lwe_rounding_error_bound sc (fun α => (P α).iterative_join h η) s.y lo U δ) :
    ∃ s' : approximation_data_admissible_function_sieve w sc h η P' q' D R o ε, zmod_equidistribution_main.lwe_rounding_error_bound sc (fun α => (P' α).iterative_join h η) s'.y lo U δ := by
  subst hP hq
  exact ⟨s, hA⟩

theorem power_bound_two_over_T {T : ℝ} (hT : (2 : ℝ) ^ 20 ≤ T) : 2 / T ≤ T ^ (-(19 / 20 : ℝ)) := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have h1 : T ^ (-(19 / 20 : ℝ)) = T ^ (1 / 20 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add valuation_subring_integral]
    norm_num
  have h2 : (2 : ℝ) ≤ T ^ (1 / 20 : ℝ) := by
    have e : ((2 : ℝ) ^ 20) ^ (1 / 20 : ℝ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (2 : ℝ) = ((2 : ℝ) ^ 20) ^ (1 / 20 : ℝ) := e.symm
      _ ≤ T ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by norm_num) hT (by norm_num)
  rw [h1, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 valuation_subring_integral.le)

theorem parameter_power_bound {T Θ : ℝ} {c K : ℕ} (hΘ : 100 ≤ Θ) (h_third_3 : Θ ^ c ≤ T) (h_alg_map_in_e : 2000 * K ≤ c) (hK : 1 ≤ K) :
    (K : ℝ) ≤ T ^ (1 / 2000 : ℝ) ∧ Θ ≤ T ^ (1 / 2000 : ℝ) := by
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have e1 : (Θ ^ (2000 * K)) ^ (1 / 2000 : ℝ) = Θ ^ K := by
    rw [← Real.rpow_natCast Θ (2000 * K), ← Real.rpow_mul h_cast_nonneg_4, ← Real.rpow_natCast Θ K]
    congr 1
    push_cast
    ring
  have h1 : Θ ^ K ≤ T ^ (1 / 2000 : ℝ) := by
    rw [← e1]
    exact Real.rpow_le_rpow (pow_nonneg h_cast_nonneg_4 _) ((pow_le_pow_right₀ h_defect_lower_bound h_alg_map_in_e).trans h_third_3) (by norm_num)
  have h2 : (K : ℝ) ≤ 100 ^ K := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) K
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    norm_num at this
    linarith
  exact ⟨h2.trans ((pow_le_pow_left₀ (by norm_num) hΘ K).trans h1),
    (le_self_pow₀ h_defect_lower_bound (by omega)).trans h1⟩

end spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.cardinality_transport_bounds
