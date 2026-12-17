module

public import Proofs.scaled_threshold_indicator_defs
public import Proofs.predicate_height_bounds
public import Proofs.pigeonhole_mod_lift
public import Proofs.scaling_solution_existence
public import Proofs.sieve_parity_spectral_tools
public import Proofs.admissible_function_pseudometric
public import Proofs.log_sieve_bounds
public import Proofs.admissible_function_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

private theorem property_preserved_under_transform_sieve_parity_and_spectral_tools {σ : Type} {P : σ → grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0)
    (hP : ∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (α : σ) : (cap_threshold θ P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k kernel_nonzero_2 => ?_⟩
  · show min (P α b k) θ ≤ min (P α a k) θ
    exact min_le_min_right θ (h1 k hab)
  · show min (P α i k) θ ≤ 1
    exact (min_le_left _ _).trans (h2 i k)
  · show min (P α i k) θ = 0
    rw [h3 i k hi]
    exact min_eq_left bot_le
  · refine h4 i k fun h0 => kernel_nonzero_2 ?_
    show min (P α i k) θ = 0
    rw [h0]
    exact min_eq_left bot_le

private theorem binary_decomposition_identity {σ : Type} (P : σ → grid_function_type) :
    scale_predicate 2 (Sum.elim (cap_threshold (1 / 2) P) (subtract_threshold_admissible_function_sieve (1 / 2) P)) = sum_elim_scaled_pair_sieve_parity_and_spectral_tools P := by
  funext x
  cases x <;> rfl

private theorem log_pow_two (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
  push_cast
  rw [Real.log_pow]

private theorem log_pow_two_monotone {k l : ℕ} (exists_compatible_beta : k ≤ l) :
    Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log ((2 ^ l : ℕ) : ℝ) := by
  rw [log_pow_two, log_pow_two]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast exists_compatible_beta) (Real.log_nonneg (by norm_num))

private theorem power_bound_with_log_constraint {T : ℝ} {a b j : ℕ} (hT : 1 ≤ T) (hsn_consequence : T ^ 10 ≤ (2 : ℝ) ^ j)
    (hab : a + j ≤ b) : ((2 ^ a : ℕ) : ℝ) * T ^ 4 ≤ ((2 ^ b : ℕ) : ℝ) := by
  push_cast
  have h4 : T ^ 4 ≤ T ^ 10 := pow_le_pow_right₀ hT (by norm_num)
  calc (2 : ℝ) ^ a * T ^ 4 ≤ 2 ^ a * 2 ^ j := mul_le_mul_of_nonneg_left (h4.trans hsn_consequence) (by positivity)
    _ = 2 ^ (a + j) := (pow_add 2 a j).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem main_reduction_theorem_sieve_parity_and_spectral_tools : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type} {D R o ε S S₁ radius_val : ℝ} (e j : ℕ),
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → zc ≤ Real.log ((2 ^ (e - 2 * j) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val →
    2 * (Fintype.card σ : ℝ) * z ≤ S₁ → 10 ^ 5 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → R ≤ S₁ / 8 → D ≤ S / 10 ^ 11 →
    e * Real.log 2 + 60 * Real.log sc.T ≤ U →
    lo + (c + 30) * Real.log sc.T ≤ U - 30 * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 →
    2 * j ≤ e →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : approximation_data_admissible_function_sieve w sc h η (sum_elim_scaled_pair_sieve_parity_and_spectral_tools P) (fun _ => 2 ^ (e - 2 * j)) (2 * D + 50 * S₁ ^ 6 * Real.log S)
          (2 * R + 5000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + radius_val) (2 * o + 70 * radius_val)
          (2 * ε + 4 * o₁ sc),
        s'.y = injective_reindex 1 (fun _ => 2 ^ (e - 2 * j))
          ((zmod_equidistribution_main.lift_to_sum_zmod (1 / 2) (fun _ : σ => 2 ^ (e - j)) s.y).smul 2) ∧
        ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) s.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (sum_elim_scaled_pair_sieve_parity_and_spectral_tools P)) s'.y lo (U - 30 * Real.log sc.T) (2 * δ + 4 * o₁ sc) := by
  obtain ⟨c₁, hsplit⟩ := spectral_character_approximation.canonical_submodule_pair.main_approximation_existence_admissible_function_sieve
  obtain ⟨c₂, homogeneous_scaling_identity⟩ := main_scaling_existence
  obtain ⟨c₃, hres⟩ := spectral_character_approximation.canonical_submodule_pair.existence_of_modified_solution_with_tighter_parameters
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P D R o ε S S₁ radius_val e j hT hce hSup hP coeff_complex_height_bound hz_mem coordinate_satisfies_H hcard h_matrix_eq
    h_card_sum_3 half_pow_sq hS hR hD hU hlo linarith_step h_derivation_in hUT hsn_consequence h_j_not_mem_t h_eq_result s
  rw [← binary_decomposition_identity P]
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T := le_trans ((by norm_num : (2 : ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_discriminant_eq_2 : ∀ c, c ≤ max c₁ (max c₂ c₃) → sc.e ≤ (sc.T ^ c)⁻¹ := fun c hc =>
    hce.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hc))
  have h_height_bound_6 := h_matrix_eq.s_lower_bound_2
  have h_field_proj := h_matrix_eq.h_height_lower_bound_2
  have hδ1 := h_matrix_eq.delta_lower_bound
  have hδ2 := h_matrix_eq.delta_le_one_3
  have h_delta_nonneg_3 : 0 ≤ radius_val := le_trans (by positivity) hδ1
  have h_log_le_7 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have log_s1_nonneg : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hy0 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_log_le_7
  have hx0 : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) log_s1_nonneg
  have hcz : 0 ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have card_ge_two : (Fintype.card (σ ⊕ σ) : ℝ) = 2 * Fintype.card σ := by
    rw [Fintype.card_sum]
    push_cast
    ring
  have hσ2 : 1 ≤ Fintype.card (σ ⊕ σ) := by
    rw [Fintype.card_sum]; omega
  have hloc : ∀ c' : ℕ, c' ≤ max c₁ (max c₂ c₃) →
      lo + (c' + 30) * Real.log sc.T ≤ U - 30 * Real.log sc.T := fun c' hc' => by
    have hm := mul_le_mul_of_nonneg_right
      (show (c' : ℝ) ≤ ((max c₁ (max c₂ c₃) : ℕ) : ℝ) by exact_mod_cast hc') hL
    linarith
  have h_norm_sq_bound_9 : Real.sqrt (Fintype.card (σ ⊕ σ) * z) = Real.sqrt 2 * Real.sqrt (Fintype.card σ * z) := by
    rw [card_ge_two, mul_assoc, Real.sqrt_mul (by norm_num)]
  have pfaffian_as_determinant_of_submatrix : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hx2 : Real.sqrt 2 * (Real.sqrt (Fintype.card σ * z) * Real.log S₁) ≤
      3 / 2 * (Real.sqrt (Fintype.card σ * z) * Real.log S₁) := mul_le_mul_of_nonneg_right pfaffian_as_determinant_of_submatrix hx0
  have h_log_bound_64 : ∀ {k : ℕ}, k ≤ e → Real.log ((2 ^ k : ℕ) : ℝ) ≤ e * Real.log 2 := fun hk =>
    (log_pow_two_monotone hk).trans (le_of_eq (log_pow_two e))
  have h_log_bound_54 : zc ≤ Real.log ((2 ^ (e - j) : ℕ) : ℝ) := coeff_complex_height_bound.trans (log_pow_two_monotone (by omega))
  have h_ne_zero_8 : zc ≤ Real.log ((2 ^ e : ℕ) : ℝ) := coeff_complex_height_bound.trans (log_pow_two_monotone (by omega))
  have h_sigma_sum_prop : ∀ α : σ ⊕ σ,
      zc ≤ Real.log ((Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j)) α : ℕ) : ℝ) := by
    rintro (a | a)
    exacts [h_ne_zero_8, h_log_bound_54]
  have h_large_prime : ∀ α : σ ⊕ σ,
      Real.log ((Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j)) α : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rintro (a | a)
    exacts [h_log_bound_64 le_rfl, h_log_bound_64 (by omega)]
  have hP' : ∀ α, (Sum.elim (cap_threshold (1 / 2) P) (subtract_threshold_admissible_function_sieve (1 / 2) P) α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
    rintro (a | a)
    exacts [property_preserved_under_transform_sieve_parity_and_spectral_tools _ hP a, preserves_admissible_function_sieve _ hP a]
  have hκ : ∀ α i k, (2 : ℝ≥0) * Sum.elim (cap_threshold (1 / 2) P) (subtract_threshold_admissible_function_sieve (1 / 2) P) α i k ≤ 1 := by
    rintro (a | a) i k
    · show 2 * min (P a i k) (1 / 2) ≤ 1
      calc (2 : ℝ≥0) * min (P a i k) (1 / 2) ≤ 2 * (1 / 2) := by gcongr; exact min_le_right _ _
        _ = 1 := by norm_num
    · show 2 * (P a i k - 1 / 2) ≤ 1
      have h1 : P a i k - 1 / 2 ≤ 1 / 2 := by
        rw [tsub_le_iff_right, add_halves]
        exact (hP a).2.1 i k
      calc (2 : ℝ≥0) * (P a i k - 1 / 2) ≤ 2 * (1 / 2) := by gcongr
        _ = 1 := by norm_num
  have hθ : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  obtain ⟨s₁, hy₁, hab₁⟩ := hsplit (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U) (zc := zc) (z := z) (P := P) (q := fun _ => 2 ^ e) (1 / 2)
    (fun _ => 2 ^ (e - j)) hT (h_discriminant_eq_2 c₁ (le_max_left _ _)) hSup hP (fun _ => h_ne_zero_8)
    (fun _ => (h_log_bound_64 le_rfl).trans hz_mem) coordinate_satisfies_H (by linarith) h_matrix_eq (by linarith) (by linarith)
    (by linarith) (fun _ => by linarith [h_log_bound_64 (le_refl e)]) (by linarith [hloc c₁ (le_max_left _ _)]) linarith_step hUT hθ
    (by norm_num) (fun _ => power_bound_with_log_constraint analytic_approx hsn_consequence (by omega)) (fun _ => h_log_bound_54) h_derivation_in (by linarith) s
  obtain ⟨s₂, hy₂, hab₂⟩ := homogeneous_scaling_identity (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T) (zc := zc) (z := z) (σ := σ ⊕ σ)
    (P := Sum.elim (cap_threshold (1 / 2) P) (subtract_threshold_admissible_function_sieve (1 / 2) P))
    (q := Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j))) (2 : ℝ≥0) hT
    (h_discriminant_eq_2 c₂ (le_trans (le_max_left _ _) (le_max_right _ _))) (zeta_root_condition.mono (by linarith) hSup) hP' h_sigma_sum_prop
    (fun α => (h_large_prime α).trans hz_mem) coordinate_satisfies_H (by rw [card_ge_two]; linarith) h_matrix_eq (by push_cast; linarith)
    (by rw [card_ge_two]; linarith) (by push_cast; linarith) (fun α => by linarith [h_large_prime α])
    (by linarith [hloc c₂ (le_trans (le_max_left _ _) (le_max_right _ _))]) linarith_step hσ2
    (by linarith) (by norm_num) (by norm_num) hκ s₁
  obtain ⟨s₃, common_multiple, h_bound_product_2⟩ := hres (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T - 10 * Real.log sc.T) (zc := zc) (z := z) (σ := σ ⊕ σ)
    (P := scale_predicate 2 (Sum.elim (cap_threshold (1 / 2) P) (subtract_threshold_admissible_function_sieve (1 / 2) P)))
    (q := Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j))) (fun _ => 2 ^ (e - 2 * j)) hT
    (h_discriminant_eq_2 c₃ (le_trans (le_max_right _ _) (le_max_right _ _))) (zeta_root_condition.mono (by linarith) hSup)
    (fun α => by rw [binary_decomposition_identity P]; exact sum_type_sieve_parity_and_spectral_tools hP α) h_sigma_sum_prop (fun α => (h_large_prime α).trans hz_mem) coordinate_satisfies_H
    (by rw [card_ge_two]; linarith) h_matrix_eq (by push_cast; linarith) (by rw [card_ge_two]; linarith)
    (by push_cast; linarith) (fun α => by linarith [h_large_prime α])
    (by linarith [hloc c₃ (le_trans (le_max_right _ _) (le_max_right _ _))]) linarith_step (by linarith)
    (by
      rintro (a | a)
      exacts [power_bound_with_log_constraint analytic_approx hsn_consequence (by omega), power_bound_with_log_constraint analytic_approx hsn_consequence (by omega)])
    (fun _ => coeff_complex_height_bound) hσ2 s₂
  obtain ⟨s₄, choose_y4⟩ := approximation_data_admissible_function_sieve.mono (D' := 2 * D + 50 * S₁ ^ 6 * Real.log S)
    (R' := 2 * R + 5000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + radius_val) (o' := 2 * o + 70 * radius_val)
    (ε' := 2 * ε + 4 * o₁ sc) (by push_cast; linarith) (by rw [h_norm_sq_bound_9]; push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith) s₃
  refine ⟨s₄, ?_, fun δ hδ => ?_⟩
  · rw [choose_y4, common_multiple, hy₂, hy₁]
  · rw [choose_y4]
    exact mono_in_U_delta (by linarith) (by push_cast; linarith) (h_bound_product_2 _ (hab₂ _ (hab₁ δ hδ)))

end spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools
