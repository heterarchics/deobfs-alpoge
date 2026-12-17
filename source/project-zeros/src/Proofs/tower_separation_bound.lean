module

public import Proofs.lattice_sieve_indicator
public import Proofs.lattice_sieve_main
public import Proofs.zeta_function_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.approximation_structure_and_tower_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem tower_separation_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {i₀ kl uniform_zero_bound m Q : ℕ} [NeZero Q] (hT : zmod_equidistribution_main.sieve_condition sc)
    (sieve_card_bound : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (hmn : m ≤ sc.n)
    (hK : i₀ + uniform_zero_bound ≤ g.K) (h_s_q_le_eta : zeta_root_condition w sc g i₀ kl uniform_zero_bound m Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ)) (d row : ℕ)
    {a a' : ℕ → ℝ → ℝ≥0} (ha : a = iterative_threshold_construction g i₀ kl uniform_zero_bound m d row) (h_idempotent_9 : a' = a) (z : structure_with_cell_distance_bound w sc Q a)
    (z' : structure_with_cell_distance_bound w sc Q a') : matrix_word_data.corner_distance_structure z.toapproximation_data_field_sieve_construction z'.toapproximation_data_field_sieve_construction (2 / sc.T) := by
  subst h_idempotent_9
  subst ha
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)))
      hT.1
  have valuation_subring_integral : 0 < sc.T := by linarith
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set s : ℝ := sc.T ^ (1 / 2000 : ℝ) with h_s_def
  have hs0 : 0 ≤ s := Real.rpow_nonneg valuation_subring_integral.le _
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = ⌈s / Real.log 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have h_ceil_bound_4 : s ≤ (A : ℝ) * Real.log 2 := by
    have h := Nat.le_ceil (s / Real.log 2)
    rw [← hA] at h
    exact (div_le_iff₀ linear_le_tower).1 h
  have h_ceil_exp : (A : ℝ) * Real.log 2 ≤ s + Real.log 2 := by
    have h := Nat.ceil_lt_add_one (div_nonneg hs0 linear_le_tower.le)
    rw [← hA] at h
    have h2 := mul_le_mul_of_nonneg_right h.le linear_le_tower.le
    rwa [add_mul, div_mul_cancel₀ _ linear_le_tower.ne', one_mul] at h2
  have h_t_le_b : sc.T ≤ (B : ℝ) := hB ▸ Nat.le_ceil _
  have h_b_le_two_t : (B : ℝ) ≤ 2 * sc.T := by
    have h := Nat.ceil_lt_add_one valuation_subring_integral.le
    rw [← hB] at h
    linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have log_b_nonneg : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have h_log_bound_58 : Real.log B ≤ Real.log 2 + Real.log sc.T := by
    rw [← Real.log_mul (by norm_num) valuation_subring_integral.ne']
    exact Real.log_le_log hB0 h_b_le_two_t
  have h_log_two_le : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) iterated_tower_bounds_2
  obtain ⟨matrix_auxiliary_linear_relation_existence, card_lower_bound_5⟩ : ∃ matrix_auxiliary_linear_relation_existence : ℕ, matrix_auxiliary_linear_relation_existence = 2 ^ A * B ^ 10 := ⟨_, rfl⟩
  have h_valuation_nonneg : 0 < B := by exact_mod_cast hB0
  have h_pos_matrix_aux : 0 < matrix_auxiliary_linear_relation_existence := by rw [card_lower_bound_5]; positivity
  haveI : NeZero matrix_auxiliary_linear_relation_existence := ⟨h_pos_matrix_aux.ne'⟩
  have linear_relation : (matrix_auxiliary_linear_relation_existence : ℝ) = 2 ^ A * (B : ℝ) ^ 10 := by rw [card_lower_bound_5]; push_cast; ring
  have h_log_linear_relation : Real.log matrix_auxiliary_linear_relation_existence = A * Real.log 2 + 10 * Real.log B := by
    rw [linear_relation, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlo : s ≤ Real.log matrix_auxiliary_linear_relation_existence := by rw [h_log_linear_relation]; linarith
  have hhi : Real.log matrix_auxiliary_linear_relation_existence ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [h_log_linear_relation]; linarith
  have h_det_norm_lower_bound : (Q : ℝ) * sc.T ^ 10 ≤ matrix_auxiliary_linear_relation_existence := by
    have q_pos_3 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have h1 : (Q : ℝ) ≤ 2 ^ A := by
      calc (Q : ℝ) = Real.exp (Real.log Q) := (Real.exp_log q_pos_3).symm
        _ ≤ Real.exp (A * Real.log 2) := Real.exp_le_exp.2 (hQ.trans h_ceil_bound_4)
        _ = 2 ^ A := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    have h2 : sc.T ^ 10 ≤ (B : ℝ) ^ 10 := pow_le_pow_left₀ valuation_subring_integral.le h_t_le_b 10
    rw [linear_relation]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  obtain ⟨hst, main_result_with_hypotheses_padic_matrix_lie_algebra, hle⟩ :=
    properties_lattice_sieve_indicator_bounds (g := g) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound) (m := m) hK (n := m) le_rfl d row
  have h_sig_le_lam : ∀ j μ, indicator_sum_over_window g i₀ kl uniform_zero_bound m row j μ = 0 ∨ indicator_sum_over_window g i₀ kl uniform_zero_bound m row j μ = 1 :=
    (indicator_properties_lattice_sieve_indicator_bounds (g := g) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound) hK (n := m) (k := m) (row := row) le_rfl).2.2
  have padic_val_bound : ∀ j μ, iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ ≤ 1 := fun j μ =>
    (hle j μ).trans (by rcases h_sig_le_lam j μ with h | h <;> simp [h])
  have hsupp : ∀ j μ, iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ ≠ 0 →
      ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound), μ ∈ g.pairing_map i := by
    intro j μ h0
    have hs : indicator_sum_over_window g i₀ kl uniform_zero_bound m row j μ ≠ 0 := fun h =>
      h0 (le_antisymm ((hle j μ).trans h.le) (by positivity))
    simp only [indicator_sum_over_window] at hs
    obtain ⟨i, hi, kernel_nonzero_2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    split_ifs at kernel_nonzero_2 with hc
    · exact kernel_nonzero_2 (Set.indicator_apply_eq_zero.2 fun h => absurd h hμ)
    · exact kernel_nonzero_2 rfl
  obtain ⟨J⟩ := (h_s_q_le_eta _ hst main_result_with_hypotheses_padic_matrix_lie_algebra padic_val_bound hsupp).1 matrix_auxiliary_linear_relation_existence hlo hhi
  exact spectral_character_approximation.zmod_equidistribution_main.zeta_function_bound_zmod_equidistribution_main h_det_norm_lower_bound hhi J z z'

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.approximation_structure_and_tower_bounds
