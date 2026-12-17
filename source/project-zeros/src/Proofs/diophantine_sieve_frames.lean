module
public import Proofs.root_monotonicity_diophantine
public import Proofs.bounded_approximation_decay
public import Proofs.spectral_frame_parameters
public import Proofs.geometric_grid_partition
public import Proofs.siegel_lemma_quantitative
public import Proofs.power_two_frame_existence
public import Proofs.galois_field_existence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem frame_existence_single_diophantine_sieve_existence : ∀ c' : ℕ, ∃ h_threshold C₀ : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ} {sc : sieve_parameter_context} {h η : ℝ}
    {M : ℕ} {z : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50), 1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η M →
    100 ≤ z → z ≤ witt_vector_root_data → sc.n * Real.log sc.Y ≤ z → spectral_character_approximation.approx_condition_D c' sc (spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (subexponential_matrix.log_threshold_exponent η)) Θ z :=
  main_existence_results.siegel_lemma_quantitative

theorem frame_existence_finite_type : ∀ c' : ℕ, ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ} {sc : sieve_parameter_context} {h η : ℝ}
    {M : ℕ} {z : ℝ} {σ : Type} [Fintype σ] {P : σ → grid_function_type} {m N : ℕ} {e : σ → ℕ}
    (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50), 1 ≤ x → partial_rref_form ce c c' B x witt_vector_root_data Θ sc h η M → m ≤ sc.n →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) → (Fintype.card σ : ℝ) ≤ Θ →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    Θ ^ 20 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) →
    ∃ Ω : σ → ℕ, spectral_character_approximation.Frame c' sc (spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (subexponential_matrix.log_threshold_exponent η)) Θ z N (approx_bound_fn h η P) (fun α => 2 ^ e α) Ω :=
  main_existence_results.param_matrix

theorem frame_existence_with_nonempty (hH : uniform_nonempty_property) : ∀ c' : ℕ, ∃ h_threshold C₀ : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ}
    {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {M : ℕ} {z : ℝ} {σ : Type} {P : σ → grid_function_type} {m : ℕ} {e : σ → ℕ},
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η M → m ≤ sc.n → (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) → z ≤ witt_vector_root_data →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    (∀ α, ((2 ^ e α : ℕ) : ℝ) * (h * sc.T) ^ c' ≤ ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) + z ≤ sc.T / 2) ∧
      ∀ α (Q : ℕ) [NeZero Q], 2 ^ (e α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (e α + 2 * sc.n) * 2 ^ e α →
        Nonempty (w.field_sieve_data sc Q (approx_bound_fn h η P α)) :=
  main_existence_results.lambda_at_least_100 hH

theorem evaluation_identity_diophantine_sieve_existence {h η : ℝ} {P : grid_function_type} {m n : ℕ} (hh : 0 < h) (hη : 0 < η) (hm : m ≤ n)
    (hP : P.valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) : spectral_character_approximation.sum_of_integrals n (P.iterative_join h η) = h * P.wt η m 0 (subexponential_matrix.log_threshold_exponent η) := by
  classical
  obtain ⟨-, -, house_zero_eq_zero_house_function_and_theta_polynomials, hsupp⟩ := hP
  have bound_second : ∀ μ : ℝ, 0 < μ → ∀ k : ℤ,
      μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ↔ ⌈Real.log (μ / h) / η⌉ - 1 = k := by
    intro μ hμ k
    have obtain_component : 0 < μ / h := div_pos hμ hh
    rw [Set.mem_Ioc, sub_eq_iff_eq_add, Int.ceil_eq_iff]
    have e1 : h * Real.exp (k * η) < μ ↔ (k : ℝ) < Real.log (μ / h) / η := by
      rw [lt_div_iff₀ hη, Real.lt_log_iff_exp_lt obtain_component, lt_div_iff₀ hh, mul_comm h]
    have e2 : μ ≤ h * Real.exp ((k + 1) * η) ↔ Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
      rw [div_le_iff₀ hη, Real.log_le_iff_le_exp obtain_component, div_le_iff₀ hh, mul_comm h]
    rw [e1, e2]
    push_cast
    constructor
    · rintro ⟨a, b⟩; exact ⟨by linarith, b⟩
    · rintro ⟨a, b⟩; exact ⟨by linarith, b⟩
  have existence_special_eigenvector : ∀ j, Set.EqOn (fun μ => ((P.iterative_join h η j μ : ℝ≥0) : ℝ))
      (fun μ => ∑ k ∈ Finset.Ico 0 (subexponential_matrix.log_threshold_exponent η),
        (Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))).indicator (fun _ => (P j k : ℝ)) μ)
      (Set.Ioi 0) := by
    intro j μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    simp only [Set.indicator_apply, bound_second μ hμ']
    rw [Finset.sum_ite_eq]
    simp only [grid_function_type.iterative_join, if_pos hμ']
    split_ifs with hk
    · rfl
    · have h0 : P j (⌈Real.log (μ / h) / η⌉ - 1) = 0 := by
        by_contra kernel_nonzero_2
        exact hk (Finset.mem_Ico.mpr (hsupp j _ kernel_nonzero_2))
      simp [h0]
  have h_bit_decode_eq : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), ((P.iterative_join h η j μ : ℝ≥0) : ℝ) =
      h * ∑ k ∈ Finset.Ico 0 (subexponential_matrix.log_threshold_exponent η), (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioi (existence_special_eigenvector j), integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ⊆ Set.Ioi 0 :=
        fun x hx => lt_trans (mul_pos hh (Real.exp_pos _)) hx.1
      have hle : h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hh.le
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub, setIntegral_const,
        Real.volume_real_Ioc, max_eq_left (by linarith), smul_eq_mul]
      ring
    · intro k _
      exact ((integrableOn_const (μ := MeasureTheory.volume) measure_Ioc_lt_top.ne).integrable_indicator
        measurableSet_Ioc).integrableOn
  unfold spectral_character_approximation.sum_of_integrals grid_function_type.wt
  simp_rw [h_bit_decode_eq]
  rw [Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ hm]
  rw [Finset.sum_eq_zero (s := Finset.Ico m n) (fun j hj => ?_), add_zero]
  have h_m_le_j : m ≤ j := (Finset.mem_Ico.mp hj).1
  have hz : ∀ k, P j k = 0 := fun k => house_zero_eq_zero_house_function_and_theta_polynomials j k h_m_le_j
  simp [hz]

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence
