module
public import Proofs.inductive_sieve_growth
public import Proofs.iterative_approximation
public import Proofs.modulus_transport_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.subexponential_matrix.mixed_log_approximation_transfer
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

theorem log_two_pow (x : ℕ) : Real.log ((2 ^ x : ℕ) : ℝ) = x * Real.log 2 := by
  push_cast
  exact Real.log_pow _ _

theorem transfer_along_eq {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε : ℝ} (hq : q = q')
    (s : approximation_data_admissible_function_sieve w sc h η P q D R o ε) (p : σ → ℕ → ℝ → ℝ≥0) :
    ∃ s' : approximation_data_admissible_function_sieve w sc h η P q' D R o ε, ∀ lo U δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc p s.y lo U δ → zmod_equidistribution_main.lwe_rounding_error_bound sc p s'.y lo U δ := by
  subst hq
  exact ⟨s, fun _ _ _ hA => hA⟩

theorem weight_nonneg_counting_estimate_sieve (P : grid_function_type) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ P.wt η m k₀ k₁ := by
  unfold grid_function_type.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [sub_nonneg, Real.exp_le_exp]
  nlinarith

theorem holds_mixed_log_approximation_transfer {η : ℝ} (hη : 0 < η) {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} {A : ℝ≥0} (hA : A ≤ 1)
    (h_ball_bound_2 : parameter_conditions η f) (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    (scale_predicate A (wrapped_shifted_frequency_grid m f) α).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) := by
  have hs : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
  unfold grid_function_type.valid_encoding_structure_conditional_midpoint_protocol scale_predicate wrapped_shifted_frequency_grid shifted_frequency_function grid_function_type.exists_J_prime_halved
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' j_eq_j_prime
    dsimp only
    by_cases h1 : j' < f α.1 k + (α.2 : ℕ) - m
    · have h2 : j < f α.1 k + (α.2 : ℕ) - m := lt_of_le_of_lt j_eq_j_prime h1
      simp [h1, h2]
    · simp [h1]
  · intro j k
    dsimp only
    split_ifs
    · simpa using hA
    · simp
  · intro j k hj
    dsimp only
    have finrank_pos_3 := hf α.1 k
    have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
    simp [hn]
  · intro j k kernel_nonzero_2
    dsimp only at kernel_nonzero_2
    have hj : j < f α.1 k + (α.2 : ℕ) - m := by
      by_contra hc
      simp [hc] at kernel_nonzero_2
    have rational_in_zmultiples_implies_zero : f α.1 k ≠ 0 := by omega
    obtain ⟨transition_matrix_existence, exp_nilpotent_intertiner⟩ := h_ball_bound_2 α.1 k rational_in_zmultiples_implies_zero
    refine ⟨transition_matrix_existence, ?_⟩
    have hl := Real.log_le_log (Real.exp_pos _) exp_nilpotent_intertiner
    rw [Real.log_exp] at hl
    have hk : ((k : ℝ) + 1) ≤ Real.log 1.8 / η := by rw [le_div_iff₀ hη]; exact hl
    unfold log_threshold_exponent
    exact Int.lt_ceil.mpr (by linarith)

theorem at_zero_mixed_log_approximation_transfer {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hf : ∀ ℓ k, f ℓ k ≤ m) (A : ℝ≥0)
    (α : Λ × Fin (m + 1)) (h0 : (α.2 : ℕ) = 0) : is_zero_predicate (scale_predicate A (wrapped_shifted_frequency_grid m f)) α := by
  intro j k
  have finrank_pos_3 := hf α.1 k
  have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
  simp [scale_predicate, wrapped_shifted_frequency_grid, shifted_frequency_function, grid_function_type.exists_J_prime_halved, hn]

end spectral_character_approximation.subexponential_matrix.mixed_log_approximation_transfer
