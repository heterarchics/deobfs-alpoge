module
public import Proofs.diophantine_sieve_data
public import Proofs.bounded_index_compression
public import Proofs.scaled_threshold_indicator_defs
public import Proofs.weight_predicate_preservation
public import Proofs.ratio_step_bound
public import Proofs.weighted_integral_scaling
public import Proofs.bounded_index_compression_3
public import Proofs.entropy_threshold_bounds
public import Proofs.threshold_coefficient_identity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.support_and_threshold_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.main_sieve_estimate spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools spectral_character_approximation.main_sieve_estimate.bounded_index_compression

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem support_widening {P : grid_function_type} {m : ℕ} {a b a' b' : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m a b)
    (hs : ∀ j k, P j k ≠ 0 → a' ≤ k ∧ k < b') : P.valid_encoding_structure_conditional_midpoint_protocol m a' b' :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hs⟩

theorem decay_monotone_in_k {P : grid_function_type} {m : ℕ} {a b a' b' : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m a b) (ha : a' ≤ a) (hb : b ≤ b') :
    P.valid_encoding_structure_conditional_midpoint_protocol m a' b' :=
  support_widening hP fun j k kernel_nonzero_2 => ⟨ha.trans (hP.2.2.2 j k kernel_nonzero_2).1, lt_of_lt_of_le (hP.2.2.2 j k kernel_nonzero_2).2 hb⟩

theorem threshold_le_main_threshold (hη : 0 < η) : subexponential_matrix.log_threshold_exponent η ≤ log_two_over_eta_ceil η := by
  unfold subexponential_matrix.log_threshold_exponent log_two_over_eta_ceil
  exact Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) hη.le)

theorem exp_bound_implies_below_threshold (hη : 0 < η) {k : ℤ} (he : Real.exp ((k + 1) * η) ≤ 8 / 5) : k < subexponential_matrix.log_threshold_exponent η := by
  have h_sqrt_three_bound : (8 / 5 : ℝ) < 1.8 := by norm_num
  have one_le_pow_eighteen : Real.exp ((k + 1) * η) < Real.exp (Real.log 1.8) := by
    rw [Real.exp_log (by norm_num)]
    linarith
  have h3 : ((k : ℝ) + 1) * η < Real.log 1.8 := Real.exp_lt_exp.1 one_le_pow_eighteen
  have h4 : (k : ℝ) < Real.log 1.8 / η := by
    rw [lt_div_iff₀ hη]
    linarith
  unfold subexponential_matrix.log_threshold_exponent
  exact Int.lt_ceil.2 h4

theorem valid_index_range (hη : 0 < η) {k : ℤ} (hk : sieve_construction_estimates.exp_in_range_condition η k) : 0 ≤ k ∧ k < subexponential_matrix.log_threshold_exponent η := by
  obtain ⟨h1, h2⟩ := hk
  refine ⟨?_, exp_bound_implies_below_threshold hη h2⟩
  have e : Real.exp 0 < Real.exp (k * η) := by
    rw [Real.exp_zero]
    linarith
  have e' : (0 : ℝ) < k * η := Real.exp_lt_exp.1 e
  have transition_matrix_existence : (0 : ℝ) < k := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact_mod_cast transition_matrix_existence.le

theorem filtered_index_range (hN : large_params_struct h η β r k₀) {k : ℤ} (hk : exponential_in_beta_band h η β k) : 0 ≤ k ∧ k < subexponential_matrix.log_threshold_exponent η := by
  refine ⟨(ratio_term_properties.index_range_and_property hN hk).1.1, ?_⟩
  have hh := hN.h_pos
  have hη := hN.h_eta_pos_4
  have hβ' := hN.beta_bound_4
  have h2 := hk.2
  unfold scaled_height exponential_scale at h2
  have hb := mul_le_mul_of_nonneg_left hβ' hh.le
  have e1 : h * Real.exp ((k + 1) * η) ≤ h * (8 / 5) := by nlinarith
  exact exp_bound_implies_below_threshold hη (le_of_mul_le_mul_left e1 hh)

theorem zero_coeff_vanishes (hh : 0 < h) {ω : grid_function_type} {l j : ℕ} {k : ℤ} (h0 : ω j k = 0) : scaled_map_function h η β r ω l j k = 0 := by
  have hμ : 0 < exponential_scale h η k := mul_pos hh (Real.exp_pos _)
  unfold scaled_map_function map_to_nnreal calculate_ratio_term
  rw [Real.toNNReal_eq_zero]
  simp only [h0, NNReal.coe_zero, NNReal.coe_mul, mul_zero, zero_mul, add_zero, zero_add, zero_div, sub_zero,
    zero_sub, min_eq_left hμ.le]
  rw [max_eq_left (by linarith)]
  simp

theorem coefficient_bounded_by_one_support_and_threshold_properties (i j : ℕ) (k : ℤ) : sieve_construction_estimates.linear_decay_profile r i j k ≤ 1 := by
  unfold sieve_construction_estimates.linear_decay_profile
  rw [Real.toNNReal_le_one]
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  linarith

theorem toNNReal_sub_eq_sub_toNNReal {a : ℝ≥0} {t : ℝ} (ht : 0 ≤ t) : Real.toNNReal ((a : ℝ) - t) = a - t.toNNReal := by
  apply NNReal.eq
  rw [Real.coe_toNNReal', NNReal.coe_sub_def, Real.coe_toNNReal _ ht]

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.support_and_threshold_properties

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools spectral_character_approximation.main_sieve_estimate.bounded_index_compression

open Classical

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {q q₁ : ℕ} [NeZero q] [NeZero q₁] {local_embedding : Φ × Fin (r + 1) → grid_function_type} {k₀ : ℤ}
  {D R o ν lo U δ δ₁ S Λ e : ℝ}

theorem poly_coefficient_bound (hN : large_params_struct h η β r k₀)
    (hc : sieve_construction_estimates.weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e) (α : Φ × Fin (r + 1)) :
    (local_embedding α).valid_encoding_structure_conditional_midpoint_protocol r 0 (subexponential_matrix.log_threshold_exponent η) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (by have := hN.h_r_ge_one_2; omega)
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · have hs := hc.h_weight_ineq α j k
    have h0 : (0 : ℝ) ≤ local_embedding α (j + 1) k := (local_embedding α (j + 1) k).2
    have : ((local_embedding α (j + 1) k : ℝ)) ≤ local_embedding α j k := by nlinarith
    exact_mod_cast this
  · exact (hc.weight_bound α j k).trans (weighted_integral_smul_bounds.kernel_bounded_by_one_step_function_properties_3 r η k₀ α.2 j k)
  · exact le_antisymm ((hc.weight_bound α j k).trans_eq ((ratio_term_properties.indexed_property_holds hN α.2).2.2.1 j k hj)) zero_le
  · by_cases hb : sieve_construction_estimates.exp_in_range_condition η k
    · exact support_and_threshold_properties.valid_index_range hN.h_eta_pos_4 hb
    · exact absurd (hc.support_outside_range α j k hb) kernel_nonzero_2

theorem lifted_poly_coefficient_bound (hN : large_params_struct h η β r k₀) (hω : ∀ α, (local_embedding α).valid_encoding_structure_conditional_midpoint_protocol r 0 (subexponential_matrix.log_threshold_exponent η)) (x : integral_section_main Φ β r) :
    (apply_scaled_map (β := β) h η local_embedding x).valid_encoding_structure_conditional_midpoint_protocol r 0 (subexponential_matrix.log_threshold_exponent η) := by
  have h_theta_param_2 := weight_preservation_under_construction hN (support_and_threshold_properties.decay_monotone_in_k (hω x.1) hN.k_nonpositive (support_and_threshold_properties.threshold_le_main_threshold hN.h_eta_pos_4)) (Fin.is_le x.2)
  refine support_and_threshold_properties.support_widening h_theta_param_2 fun j k kernel_nonzero_2 => ?_
  by_cases h0 : local_embedding x.1 j k = 0
  · exact absurd (support_and_threshold_properties.zero_coeff_vanishes hN.h_pos h0) kernel_nonzero_2
  · exact (hω x.1).2.2.2 j k h0

theorem scaled_poly_preserves_bound {σ : Type} {P : σ → grid_function_type} {m : ℕ} {k₁ k₂ : ℤ} (θ : ℝ≥0) (hP : ∀ x, (P x).valid_encoding_structure_conditional_midpoint_protocol m k₁ k₂)
    (x : σ) : (cap_threshold θ P x).valid_encoding_structure_conditional_midpoint_protocol m k₁ k₂ := by
  obtain ⟨ha, h1, hz, hs⟩ := hP x
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · exact min_le_min_right θ (ha k hj)
  · exact (min_le_left _ _).trans (h1 j k)
  · show min (P x j k) θ = 0
    rw [hz j k hj]
    exact min_eq_left zero_le
  · refine hs j k fun h0 => kernel_nonzero_2 ?_
    show min (P x j k) θ = 0
    rw [h0]
    exact min_eq_left zero_le

theorem remainder_poly_coefficient_bound (hN : large_params_struct h η β r k₀) (x : integral_section_main Φ β r) :
    (compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η x).valid_encoding_structure_conditional_midpoint_protocol r 0 (subexponential_matrix.log_threshold_exponent η) := by
  have h_theta_param_2 := property_via_bounded_index_compression_2 (Φ := Φ) hN.h_pos hN.h_eta_pos_4 hN.beta_pos_x hN.beta_bound_4 hN.h_r_ge_one_2 hN.k_nonpositive x
  refine support_and_threshold_properties.support_widening h_theta_param_2 fun j k kernel_nonzero_2 => ?_
  by_cases hI : exponential_in_beta_band h η β k
  · exact support_and_threshold_properties.filtered_index_range hN hI
  · exact absurd (show compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η x j k = 0 by
      unfold compute_shifted_sequence exponential_nilpotent
      rw [if_neg hI]) kernel_nonzero_2

theorem parameter_ratio_bounds (hN : large_params_struct h η β r k₀) : 1 / 2 ≤ fractional_weight β r ∧ fractional_weight β r ≤ 1 := by
  have hβ := hN.beta_pos_x
  have hβ' := hN.beta_bound_4
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have hW : 60 * (r : ℝ) / β ≤ ceiling_step_count β r := Nat.le_ceil _
  have hW' : 1200 * (r : ℝ) ≤ ceiling_step_count β r := by
    have : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    linarith
  have hρ : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by
    unfold total_step_count
    push_cast
    ring
  have h_w_nonneg_2 : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have rho_pos : (0 : ℝ) < 3 * total_step_count β r := by
    rw [hρ]
    linarith
  unfold fractional_weight
  constructor
  · rw [le_div_iff₀ rho_pos, hρ]
    nlinarith [mul_le_mul_of_nonneg_right hβ' h_w_nonneg_2]
  · rw [div_le_one rho_pos, hρ]
    nlinarith [mul_nonneg hβ.le h_w_nonneg_2]

theorem sum_factorization_diophantine_sieve_existence (hN : large_params_struct h η β r k₀) (local_embedding : Φ × Fin (r + 1) → grid_function_type) :
    ∑ x : integral_section_main Φ β r, grid_function_type.wt (apply_scaled_map (β := β) h η local_embedding x) η r 0 (subexponential_matrix.log_threshold_exponent η) =
      (∑ l, (normalized_level_factor β r l : ℝ)) * ∑ α, grid_function_type.wt (local_embedding α) η r 0 (subexponential_matrix.log_threshold_exponent η) := by
  unfold grid_function_type.wt
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [apply_scaled_map]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, sum_decomposition_of_construction hN, ← Finset.sum_mul, mul_assoc]

theorem lifted_minus_ratio_equals_remainder (hN : large_params_struct h η β r k₀)
    (hc : sieve_construction_estimates.weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e) (x : integral_section_main Φ β r) (j : ℕ) (k : ℤ) :
    apply_scaled_map (β := β) h η local_embedding x j k - (fractional_weight β r).toNNReal = compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η x j k := by
  have hθ : 0 ≤ fractional_weight β r := le_trans (by norm_num) (parameter_ratio_bounds hN).1
  have e := (difference_from_baseline_equals hN (ω := local_embedding x.1) (i := x.1.2)
    (fun j k => (hc.weight_bound x.1 j k).trans (weighted_integral_smul_bounds.kernel_bounded_by_one_step_function_properties_3 r η k₀ x.1.2 j k))
    (fun j k hk => hc.weight_eq_log_growth x.1 j k hk) (Fin.is_le x.2) j k).1
  rw [support_and_threshold_properties.toNNReal_sub_eq_sub_toNNReal hθ] at e
  exact e

theorem alt_lifted_minus_ratio_equals_remainder (hN : large_params_struct h η β r k₀) (x : integral_section_main Φ β r) (j : ℕ) (k : ℤ) :
    compute_scaled_config (Φ := Φ) (β := β) (r := r) h η k₀ x j k - (fractional_weight β r).toNNReal =
      compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η x j k := by
  have hθ : 0 ≤ fractional_weight β r := le_trans (by norm_num) (parameter_ratio_bounds hN).1
  have e := (difference_from_baseline_equals hN (ω := sieve_construction_estimates.linear_decay_profile r x.1.2) (i := x.1.2) (fun j k => support_and_threshold_properties.coefficient_bounded_by_one_support_and_threshold_properties _ j k)
    (fun j k _ => rfl) (Fin.is_le x.2) j k).2
  rw [support_and_threshold_properties.toNNReal_sub_eq_sub_toNNReal hθ] at e
  exact e

theorem weight_sum_split (hN : large_params_struct h η β r k₀)
    (hc : sieve_construction_estimates.weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e) :
    ∑ x : integral_section_main Φ β r, grid_function_type.wt (cap_threshold (fractional_weight β r).toNNReal (apply_scaled_map (β := β) h η local_embedding) x) η r 0 (subexponential_matrix.log_threshold_exponent η) +
        ∑ x : integral_section_main Φ β r, grid_function_type.wt (compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η x) η r 0 (subexponential_matrix.log_threshold_exponent η) =
      ∑ x : integral_section_main Φ β r, grid_function_type.wt (apply_scaled_map (β := β) h η local_embedding x) η r 0 (subexponential_matrix.log_threshold_exponent η) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold grid_function_type.wt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← add_mul, ← lifted_minus_ratio_equals_remainder hN hc x j k]
  congr 1
  have : min (apply_scaled_map (β := β) h η local_embedding x j k) (fractional_weight β r).toNNReal +
      (apply_scaled_map (β := β) h η local_embedding x j k - (fractional_weight β r).toNNReal) = apply_scaled_map (β := β) h η local_embedding x j k := by
    rw [add_comm]
    exact tsub_add_min
  exact_mod_cast this

theorem weight_level_equality (hN : large_params_struct h η β r k₀)
    (hc : sieve_construction_estimates.weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e) (α : Φ × Fin (r + 1)) :
    grid_function_type.wt (local_embedding α) η r 0 (subexponential_matrix.log_threshold_exponent η) = grid_function_type.wt (local_embedding α) η r 0 ⌈Real.log 1.9 / η⌉ := by
  unfold grid_function_type.wt
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : Finset.Ico 0 (subexponential_matrix.log_threshold_exponent η) ⊆ Finset.Ico 0 ⌈Real.log 1.9 / η⌉ :=
    Finset.Ico_subset_Ico le_rfl (Int.ceil_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by norm_num) (by norm_num)) hN.h_eta_pos_4.le))
  refine Finset.sum_subset hsub fun k hk hk' => ?_
  have hz : local_embedding α j k = 0 := by
    by_contra kernel_nonzero_2
    have := (poly_coefficient_bound hN hc α).2.2.2 j k kernel_nonzero_2
    exact hk' (Finset.mem_Ico.2 ⟨this.1, this.2⟩)
  rw [hz]
  simp

theorem wt_at_threshold_le_m {P : grid_function_type} {m : ℕ} (hη : 0 < η) (eta_bound : η ≤ 1 / 10 ^ 4) (hP : ∀ j k, P j k ≤ 1) :
    0 ≤ grid_function_type.wt P η m 0 (subexponential_matrix.log_threshold_exponent η) ∧ grid_function_type.wt P η m 0 (subexponential_matrix.log_threshold_exponent η) ≤ m := by
  refine ⟨Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _)
    (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))), ?_⟩
  exact sieve_construction_estimates.threshold_construction_bounds.wt_bound_by_m P hP hη (le_of_le_of_eq eta_bound (by norm_num)) m

theorem sum_bounded_by_card (hN : large_params_struct h η β r k₀) : ∑ l, (normalized_level_factor β r l : ℝ) ≤ ceiling_step_count β r + 1 := by
  have h1 : ∀ l : Fin (ceiling_step_count β r + 1), (normalized_level_factor β r l : ℝ) ≤ 1 := by
    intro l
    have hle : (ceiling_step_count β r - l + r : ℕ) ≤ total_step_count β r := by
      unfold total_step_count
      omega
    have hle' : ((ceiling_step_count β r - l + r : ℕ) : ℝ≥0) ≤ (total_step_count β r : ℝ≥0) := by exact_mod_cast hle
    have hw : normalized_level_factor β r l ≤ 1 := div_le_one_of_le₀ hle' zero_le
    exact_mod_cast hw
  calc ∑ l, (normalized_level_factor β r l : ℝ) ≤ ∑ _l : Fin (ceiling_step_count β r + 1), (1 : ℝ) := Finset.sum_le_sum fun l _ => h1 l
    _ = ceiling_step_count β r + 1 := by simp

theorem remainder_indexing_identity {h₀ : ℕ} (hN : large_params_struct h η β r k₀) (φ : Φ) (i : Fin (r + 1)) (l : Fin (ceiling_step_count β r + 1))
    (lv : Fin (2 ^ h₀)) :
    binary_threshold_indicator h₀ (compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η) (((φ, i), l), lv) =
      grid_function_type.exists_J_prime_halved (fun k => count_valid_indices η β r h₀ (l, lv) k - i) := by
  exact coefficient_identity_lemmas.coefficient_identity_under hN φ i l lv

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence
