module
public import Proofs.parameter_constraints_setup

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.subexponential_matrix.construction_threshold_bounds
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.sieve_bootstrap_existence spectral_character_approximation.subexponential_matrix


namespace weight_threshold_decomposition

theorem telescoping_exp_sum_exponential_weight_telescoping (η : ℝ) (T : ℕ) :
    ∑ k ∈ Finset.Ico (0 : ℤ) T, (Real.exp ((k + 1) * η) - Real.exp (k * η)) = Real.exp (T * η) - 1 := by
  have hI : Finset.Ico (0 : ℤ) T = (Finset.range T).map Nat.castEmbedding := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := Int.toNat_of_nonneg h1
      exact ⟨k.toNat, by omega, h3⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [hI, Finset.sum_map]
  simp only [Nat.castEmbedding_apply, Int.cast_natCast]
  have h := Finset.sum_range_sub (fun i : ℕ => Real.exp (i * η)) T
  push_cast at h
  simpa using h

theorem log_nonneg_for_positive_eta {η : ℝ} (hη : 0 < η) : 0 ≤ log_threshold_exponent η := by
  unfold log_threshold_exponent
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem exp_times_eta_le_two {η : ℝ} (hη : 0 < η) (eta_le_one : η ≤ 1 / 100) : Real.exp (log_threshold_exponent η * η) ≤ 2 := by
  have hc : ((log_threshold_exponent η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    unfold log_threshold_exponent
    exact Int.ceil_lt_add_one _
  have h1 : (log_threshold_exponent η : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right hc hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h2 : Real.log 1.8 = Real.log 2 + Real.log (9 / 10) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h3 : Real.log (9 / 10) ≤ 9 / 10 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : (log_threshold_exponent η : ℝ) * η ≤ Real.log 2 := by linarith
  calc Real.exp (log_threshold_exponent η * η) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h4
    _ = 2 := Real.exp_log (by norm_num)

theorem wt_nonneg_weight_threshold_decomposition (P : grid_function_type) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ P.wt η m k₀ k₁ := by
  unfold grid_function_type.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [sub_nonneg, Real.exp_le_exp]
  nlinarith

theorem indicator_grid_entry_le_one (d : ℤ → ℕ) : ∀ j k, grid_function_type.exists_J_prime_halved d j k ≤ 1 := by
  intro j k
  unfold grid_function_type.exists_J_prime_halved
  split_ifs <;> simp

theorem wt_at_threshold_le_m (P : grid_function_type) {η : ℝ} (hη : 0 < η) (eta_le_one : η ≤ 1 / 100) (m : ℕ) (hP : ∀ j k, P j k ≤ 1) :
    P.wt η m 0 (log_threshold_exponent η) ≤ m := by
  have hlen : ∀ k : ℤ, 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) := fun k =>
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  have h1 : P.wt η m 0 (log_threshold_exponent η) ≤ ∑ _j ∈ Finset.range m, ∑ k ∈ Finset.Ico (0 : ℤ) (log_threshold_exponent η),
      (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    unfold grid_function_type.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have h' : (P j k : ℝ) ≤ 1 := by exact_mod_cast hP j k
    exact mul_le_of_le_one_left (hlen k) h'
  have h2 : ∑ k ∈ Finset.Ico (0 : ℤ) (log_threshold_exponent η), (Real.exp ((k + 1) * η) - Real.exp (k * η)) ≤ 1 := by
    obtain ⟨T, hT⟩ : ∃ T : ℕ, log_threshold_exponent η = T := ⟨_, (Int.toNat_of_nonneg (log_nonneg_for_positive_eta hη)).symm⟩
    have he := exp_times_eta_le_two hη eta_le_one
    rw [hT] at he ⊢
    rw [telescoping_exp_sum_exponential_weight_telescoping]
    push_cast at he
    linarith
  calc P.wt η m 0 (log_threshold_exponent η) ≤ _ := h1
    _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun j _ => h2
    _ = m := by simp

theorem wt_sum_decomposition_weight_threshold_decomposition (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (g : ℕ → ℝ) :
    ∑ α : Λ × Fin (m + 1), grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) * g α.2 =
      ∑ s ∈ Finset.range (m + 1), weighted_entropy_sum_gap_condition_sieve_construction η m f s * g s := by
  have h1 : ∀ i : Fin (m + 1), ∑ ℓ : Λ, grid_function_type.wt (wrapped_shifted_frequency_grid m f (ℓ, i)) η m 0 (log_threshold_exponent η) * g (ℓ, i).2 =
      weighted_entropy_sum_gap_condition_sieve_construction η m f i * g i := by
    intro i
    rw [weighted_entropy_sum_gap_condition_sieve_construction, Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => h1 i).trans ?_
  exact Fin.sum_univ_eq_sum_range (fun s => weighted_entropy_sum_gap_condition_sieve_construction η m f s * g s) (m + 1)

end weight_threshold_decomposition

theorem main_estimate_and_bounds {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {E Θ : ℝ}
    (hh : 0 ≤ h) (hη : 0 < η) (eta_le_one : η ≤ 1 / 100) (h_ball_bound_2 : parameter_conditions η f) (hf : ∀ ℓ k, f ℓ k ≤ m)
    (hee : ∀ s ≤ m, e s ≤ e' s) (coroot_commutes_with_other_e : ∀ s ≤ m, (e' s : ℝ) ≤ Θ) (h_e_eq_zero : 0 ≤ E) (hE : E ≤ Θ) (hΘ : 1 ≤ Θ)
    (h_m_le_theta : (m : ℝ) ≤ Θ) :
    total_weight_bound_gap_condition_sieve_construction h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), weighted_entropy_sum_gap_condition_sieve_construction η m f s * ((e' s : ℝ) - e s) =
      total_weight_bound_gap_condition_sieve_construction h η m f e' E ∧
    0 ≤ total_weight_bound_gap_condition_sieve_construction h η m f e E ∧
    total_weight_bound_gap_condition_sieve_construction h η m f e' E ≤ 2 * h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 ∧
    (∀ s, 0 ≤ weighted_entropy_sum_gap_condition_sieve_construction η m f s) ∧ ∀ s, weighted_entropy_sum_gap_condition_sieve_construction η m f s ≤ (Fintype.card Λ : ℝ) * m := by
  have hw : ∀ α : Λ × Fin (m + 1), 0 ≤ grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) := fun α =>
    weight_threshold_decomposition.wt_nonneg_weight_threshold_decomposition _ hη m 0 (log_threshold_exponent η)
  have hw1 : ∀ α : Λ × Fin (m + 1), grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) ≤ m := fun α =>
    weight_threshold_decomposition.wt_at_threshold_le_m _ hη eta_le_one m (weight_threshold_decomposition.indicator_grid_entry_le_one _)
  have linear_le_tower : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_last_bound_3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc : (0 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have key : ∑ s ∈ Finset.range (m + 1), weighted_entropy_sum_gap_condition_sieve_construction η m f s * ((e' s : ℝ) - e s) =
        ∑ α : Λ × Fin (m + 1), grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) * ((e' α.2 : ℝ) - e α.2) :=
      (weight_threshold_decomposition.wt_sum_decomposition_weight_threshold_decomposition η m f fun s => (e' s : ℝ) - e s).symm
    have split : ∑ α : Λ × Fin (m + 1), grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) * (e' α.2 : ℝ) * Real.log 2 =
        ∑ α : Λ × Fin (m + 1), grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) * (e α.2 : ℝ) * Real.log 2 +
          Real.log 2 * ∑ α : Λ × Fin (m + 1),
            grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) * ((e' α.2 : ℝ) - e α.2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [key]
    unfold total_weight_bound_gap_condition_sieve_construction
    rw [split]
    ring
  · have hs : 0 ≤ ∑ α : Λ × Fin (m + 1), grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) * (e α.2 : ℝ) * Real.log 2 :=
      Finset.sum_nonneg fun α _ => mul_nonneg (mul_nonneg (hw α) (Nat.cast_nonneg _)) h_last_bound_3
    unfold total_weight_bound_gap_condition_sieve_construction
    have h1 := mul_nonneg hh hs
    have h2 := mul_nonneg (mul_nonneg hh hc) h_e_eq_zero
    linarith
  · have log_height_bound : ∀ α : Λ × Fin (m + 1),
        grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) * (e' α.2 : ℝ) * Real.log 2 ≤ Θ ^ 2 := by
      intro α
      have hα : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
      have h1 : grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) * (e' α.2 : ℝ) ≤ Θ * Θ :=
        mul_le_mul ((hw1 α).trans h_m_le_theta) (coroot_commutes_with_other_e _ hα) (Nat.cast_nonneg _) (by linarith)
      have h2 : 0 ≤ grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) * (e' α.2 : ℝ) :=
        mul_nonneg (hw α) (Nat.cast_nonneg _)
      nlinarith
    have hsum : ∑ α : Λ × Fin (m + 1), grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) * (e' α.2 : ℝ) * Real.log 2 ≤
        (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 := by
      calc _ ≤ ∑ _α : Λ × Fin (m + 1), Θ ^ 2 := Finset.sum_le_sum fun α _ => log_height_bound α
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have implies_euclidean_plane : E ≤ Θ ^ 2 := by nlinarith
    have h3 : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * E ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left implies_euclidean_plane (mul_nonneg hh hc)
    have h4 := mul_le_mul_of_nonneg_left hsum hh
    unfold total_weight_bound_gap_condition_sieve_construction
    linarith
  · intro s
    exact Finset.sum_nonneg fun ℓ _ => weight_threshold_decomposition.wt_nonneg_weight_threshold_decomposition _ hη m 0 (log_threshold_exponent η)
  · intro s
    calc weighted_entropy_sum_gap_condition_sieve_construction η m f s ≤ ∑ term_upeklh : Λ, (m : ℝ) :=
          Finset.sum_le_sum fun ℓ _ => weight_threshold_decomposition.wt_at_threshold_le_m _ hη eta_le_one m (weight_threshold_decomposition.indicator_grid_entry_le_one _)
      _ = (Fintype.card Λ : ℝ) * m := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end spectral_character_approximation.subexponential_matrix.construction_threshold_bounds
