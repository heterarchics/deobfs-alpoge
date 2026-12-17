module

public import Proofs.root_monotonicity_diophantine
public import Proofs.bounded_approximation_decay
public import Proofs.spectral_frame_parameters
public import Proofs.geometric_grid_partition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.main_existence_results

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem power_of_two_approximation {X : ℝ} (hX : 1 ≤ X) : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * X := by
  classical
  have hex : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | j
  · rw [pow_zero]
    linarith
  · have hlt : ¬ X ≤ (2 : ℝ) ^ j := Nat.find_min hex (by omega)
    push_neg at hlt
    rw [pow_succ]
    linarith

theorem param_matrix : ∀ c' : ℕ, ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ} {sc : sieve_parameter_context} {h η : ℝ}
    {M : ℕ} {z : ℝ} {σ : Type} [Fintype σ] {P : σ → grid_function_type} {m N : ℕ} {e : σ → ℕ}
    (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50), 1 ≤ x → partial_rref_form ce c c' B x witt_vector_root_data Θ sc h η M → m ≤ sc.n →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) → (Fintype.card σ : ℝ) ≤ Θ →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    Θ ^ 20 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) →
    ∃ Ω : σ → ℕ, spectral_character_approximation.Frame c' sc (spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (subexponential_matrix.log_threshold_exponent η)) Θ z N (approx_bound_fn h η P) (fun α => 2 ^ e α) Ω := by
  intro c'
  refine ⟨0, fun ce _ => ⟨c', ?_⟩⟩
  intro B x witt_vector_root_data Θ sc h η M z σ _ P m N e hh hη eta_bound hx hs hm hP hcard he hN hN'
  have h_pow_lt_one : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
      by_contra kernel_nonzero_2
      rw [Finset.not_nonempty_iff_eq_empty] at kernel_nonzero_2
      have h1 := sc.ω.gaussian_sum_one_dim_bound
      rw [kernel_nonzero_2, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P₀ hP₀
    exact h7.trans (sc.scaled_component_has P₀ hP₀).2
  have log_height_nonneg : 0 < sc.Y := by linarith
  have h_log_y_eq : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le log_height_nonneg]
    have := Real.exp_one_lt_d9
    linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans hs.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_ratio_eq_lam : 0 ≤ Real.log h := Real.log_nonneg norm_le_one_2
  have h_mem_t : Real.log (h * sc.T) = Real.log h + Real.log sc.T :=
    Real.log_mul (by positivity) (by positivity)
  have hch : (c' : ℝ) * Real.log (h * sc.T) ≤ sc.n := hs.log_bound_31
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
  have hc0 : (0 : ℝ) ≤ c' := Nat.cast_nonneg c'
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_sep : (sc.n : ℝ) ≤ sc.n * Real.log sc.Y := by nlinarith
  obtain ⟨k, from_membership, transfer_prop_a⟩ := power_of_two_approximation (one_le_pow₀ analytic_approx : (1 : ℝ) ≤ sc.T ^ c')
  have house_pow_le_pow_house : ∀ α, sc.Y ^ (3 * sc.n) ≤ (2 : ℝ) ^ e α := by
    intro α
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [(he α).1]
  have htwo : 2 * sc.T ^ c' ≤ sc.Y ^ (3 * sc.n) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  have ly_eq_e_yz : ∀ α, k ≤ e α := fun α =>
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ((transfer_prop_a.trans htwo).trans (house_pow_le_pow_house α))
  have hsplit : ∀ α, ((2 ^ e α : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (e α - k) : ℕ) : ℝ) := by
    intro α
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' (ly_eq_e_yz α)]
  have hβ : (spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (subexponential_matrix.log_threshold_exponent η)).β = h := by
    simp [spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config]
  refine ⟨fun α => 2 ^ (e α - k), hcard, hN, hN', fun α => (spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.partition_grid_properties (P α) (hP α) hh hη eta_bound).2.2.1,
    fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · beta_reduce
    rw [hβ]
    have hq : sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ sc.Y ^ (3 * sc.n) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      nlinarith
    push_cast
    exact hq.trans (house_pow_le_pow_house α)
  · beta_reduce
    push_cast
    rw [Real.log_pow]
    exact (he α).2
  · exact pow_dvd_pow 2 (Nat.sub_le _ _)
  · beta_reduce
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right from_membership (by positivity)
  · beta_reduce
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right transfer_prop_a (by positivity)

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.main_existence_results
