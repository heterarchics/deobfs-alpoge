module
public import Proofs.sieve_lattice_existence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.lattice_approximation_constructions

private theorem kernel_bounded_by_one_step_function_properties_3 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : sieve_construction_estimates.op_a r η k₀ i j k ≤ 1 := by
  unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one

private theorem exp_step_bracket {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  obtain ⟨t, ht⟩ : ∃ t, t = Real.log (μ / h) / η := ⟨_, rfl⟩
  rw [← ht]
  have hc : (((⌈t⌉ - 1 : ℤ)) : ℝ) = (⌈t⌉ : ℝ) - 1 := by push_cast; ring
  have hlt : (⌈t⌉ : ℝ) - 1 < t := by linarith [Int.ceil_lt_add_one t]
  have hle : t ≤ (⌈t⌉ : ℝ) := Int.le_ceil t
  have hpos : 0 < μ / h := div_pos hμ hh
  have exp_nilpotent_intertiner : Real.exp (t * η) = μ / h := by
    rw [ht, div_mul_cancel₀ _ hη.ne', Real.exp_log hpos]
  rw [hc]
  constructor
  · have h1 : Real.exp (((⌈t⌉ : ℝ) - 1) * η) < Real.exp (t * η) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt hη)
    rw [exp_nilpotent_intertiner, lt_div_iff₀ hh] at h1
    linarith
  · have h1 : Real.exp (t * η) ≤ Real.exp (((⌈t⌉ : ℝ) - 1 + 1) * η) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hη.le)
    rw [exp_nilpotent_intertiner, div_le_iff₀ hh] at h1
    linarith

private theorem omega_vanishes_at_ceil_minus_one {h η μ : ℝ} {ω : grid_function_type} (hoff : ∀ j k, ¬ sieve_construction_estimates.exp_in_range_condition η k → ω j k = 0)
    (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (hout : ¬ (6 / 5 * h < μ ∧ μ ≤ 8 / 5 * h)) (j : ℕ) :
    ω j (⌈Real.log (μ / h) / η⌉ - 1) = 0 := by
  apply hoff
  rintro ⟨h1, h2⟩
  obtain ⟨t1, t2⟩ := exp_step_bracket hh hη hμ
  apply hout
  have a1 := mul_le_mul_of_nonneg_left h1 hh.le
  have a2 := mul_le_mul_of_nonneg_left h2 hh.le
  constructor <;> linarith

private theorem ratio_term_vanishes_at_zero {h β : ℝ} {r : ℕ} (l : ℕ) {m : ℝ} (hm : 0 < m) : calculate_ratio_term h β r 0 0 l m = 0 := by
  unfold calculate_ratio_term
  have hz : max 0 (6 * min (scaled_height h * 0) m - 3 * scaled_height h * 0 - 2 * m) = (0 : ℝ) := by
    rw [mul_zero, min_eq_left hm.le]
    apply max_eq_left
    linarith
  rw [hz]
  simp

theorem approximation_error_bounded_by_ten_eta {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {Φ : Type} {local_embedding : Φ × Fin (r + 1) → grid_function_type}
    (hN : large_params_struct h η β r k₀) (hle : ∀ α j k, local_embedding α j k ≤ sieve_construction_estimates.op_a r η k₀ α.2 j k)
    (hoff : ∀ α j k, ¬ sieve_construction_estimates.exp_in_range_condition η k → local_embedding α j k = 0) (α : Φ × Fin (r + 1)) (l : Fin (ceiling_step_count β r + 1))
    (j : ℕ) (μ : ℝ) :
    |((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scaled_height h * total_step_count β r))⁻¹ : ℝ≥0) *
        (tensor_entry_construction (ceiling_step_count β r) (scaled_height h) ((local_embedding α).iterative_join h η) (grid_function_type.iterative_join (fun j k => (r : ℝ≥0) * local_embedding α j k) h η) l j μ : ℝ) -
      ((apply_scaled_map (β := β) h η local_embedding (α, l)).iterative_join h η j μ : ℝ)| ≤ 10 * η := by
  have hh := hN.h_pos
  have hη := hN.h_eta_pos_4
  have ha : 0 < scaled_height h := by unfold scaled_height; positivity
  have hρ : (0 : ℝ) ≤ (total_step_count β r : ℝ) := Nat.cast_nonneg _
  have h_deg : (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scaled_height h * total_step_count β r))⁻¹ : ℝ≥0) : ℝ) =
      (3 * scaled_height h * total_step_count β r)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg ha.le hρ)]
    push_cast
    ring
  rw [h_deg, inv_mul_eq_div]
  by_cases opaque_X_property_from_group_data : μ ∈ large_mu_set (scaled_height h) ∧ μ ≤ 3 * scaled_height h
  · exact normalized_difference_bound hN (fun j k => (hle α j k).trans (kernel_bounded_by_one_step_function_properties_3 r η k₀ α.2 j k)) l j opaque_X_property_from_group_data.1 opaque_X_property_from_group_data.2
  have h_iterate_le_4 : (0.76 : ℝ) = 19 / 25 := by norm_num
  have hout : ¬ (6 / 5 * h < μ ∧ μ ≤ 8 / 5 * h) := by
    rintro ⟨h1, h2⟩
    apply opaque_X_property_from_group_data
    refine ⟨?_, ?_⟩
    · show (0.76 : ℝ) * scaled_height h ≤ μ
      rw [h_iterate_le_4, scaled_height]
      linarith
    · rw [scaled_height]
      linarith
  have hK : ((apply_scaled_map (β := β) h η local_embedding (α, l)).iterative_join h η j μ : ℝ) = 0 := by
    show ((map_to_nnreal h η β r (local_embedding α) (fun j k => (r : ℝ≥0) * local_embedding α j k) l).iterative_join h η j μ : ℝ) = 0
    unfold grid_function_type.iterative_join
    split_ifs with hμ
    · have h0 := omega_vanishes_at_ceil_minus_one (hoff α) hh hη hμ hout j
      have hm : 0 < exponential_scale h η (⌈Real.log (μ / h) / η⌉ - 1) := by unfold exponential_scale; positivity
      simp only [map_to_nnreal, h0, mul_zero, NNReal.coe_zero]
      rw [ratio_term_vanishes_at_zero _ hm]
      simp
    · simp
  have hT : (tensor_entry_construction (ceiling_step_count β r) (scaled_height h) ((local_embedding α).iterative_join h η) (grid_function_type.iterative_join (fun j k => (r : ℝ≥0) * local_embedding α j k) h η) l j μ : ℝ)
      = 0 := by
    by_cases hs : μ ∈ large_mu_set (scaled_height h)
    · have h_supp : 3 * scaled_height h < μ := by
        by_contra hc
        exact opaque_X_property_from_group_data ⟨hs, not_lt.mp hc⟩
      have hμ : 0 < μ := by linarith
      have h0 : (local_embedding α).iterative_join h η j μ = 0 := by
        unfold grid_function_type.iterative_join
        rw [if_pos hμ]
        exact omega_vanishes_at_ceil_minus_one (hoff α) hh hη hμ hout j
      have k_nonneg : grid_function_type.iterative_join (fun j k => (r : ℝ≥0) * local_embedding α j k) h η j μ = 0 := by
        unfold grid_function_type.iterative_join
        rw [if_pos hμ]
        simp only [omega_vanishes_at_ceil_minus_one (hoff α) hh hη hμ hout j, mul_zero]
      have hg : correction_term_lattice_approximation_constructions (scaled_height h) ((local_embedding α).iterative_join h η) j μ = 0 := by
        unfold correction_term_lattice_approximation_constructions
        rw [h0, NNReal.coe_zero, mul_zero, min_eq_left hμ.le]
        apply max_eq_left
        linarith
      simp only [tensor_entry_construction, Set.indicator_of_mem hs]
      rw [NNReal.coe_eq_zero, Real.toNNReal_eq_zero, hg, h0, k_nonneg]
      simp
    · simp [tensor_entry_construction, Set.indicator, hs]
  rw [hT, hK, zero_div, sub_zero, abs_zero]
  linarith

end spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds
