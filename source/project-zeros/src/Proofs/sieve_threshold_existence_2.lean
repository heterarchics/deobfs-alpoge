module

public import Proofs.sieve_iteration_estimate
public import Proofs.sieve_existence_threshold
public import Proofs.energy_form_sieve_bound
public import Proofs.admissible_function_sieve
public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem main_existence_with_parameters_sieve_construction_estimates (hH : uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ cp : ℝ, 0 < cp → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N : ℕ) (E ρ o ε U δ : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → sc.n = n → threshold_conditions c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → cp * m ≤ 3 * r → r < m → m ≤ n → parameter_conditions η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ E → N * total_weight_bound_gap_condition_sieve_construction h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    existence_of_struct_with_lwe_rounding_property w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (approximation_data_structure_sieve_construction_estimates w sc h η (constrained_pair_type m r Λ × Fin N) (fun α => shifted_function_by_pair f α.1) (2 ^ side)
      (h * (∑ α : constrained_pair_type m r Λ × Fin N, grid_function_type.wt (grid_function_type.exists_J_prime_halved (shifted_function_by_pair f α.1)) η m 0 (log_threshold_exponent η)) *
          (side * Real.log 2) +
        C * h * Fintype.card (Λ × Fin (m + 1)) * N * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (C * ε + zmod_equidistribution_main.sieve_decay_power sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c * Real.log sc.T) (C * δ + zmod_equidistribution_main.sieve_decay_power sc 9)) := by
  obtain ⟨h_submodule_result, hA⟩ := sieve_iteration_core.main_iteration_estimate hH
  obtain ⟨h_bound_105, hB⟩ := sieve_iteration_core.main_sieve_existence_sieve_iteration_core hH
  refine ⟨max h_submodule_result h_bound_105, fun cp hcp => ?_⟩
  obtain ⟨box_combined_bound, hCB, hB1⟩ := hB (3 / cp) (by positivity)
  refine ⟨box_combined_bound + 2, by linarith, fun ce hce => ?_⟩
  obtain ⟨combined_param, hA1⟩ := hA ce (le_trans (le_max_left _ _) hce)
  obtain ⟨tower_height_base, etale_lifting_3⟩ := hB1 ce (le_trans (le_max_right _ _) hce)
  refine ⟨max (max combined_param tower_height_base) 1, ?_⟩
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N E ρ o ε U δ graded_ring_inst hn main_implication derivation_valuation_transfer_from_hypotheses h_transfer_hypothesis hrm hmn intro_hypothesis_6 hfm hN1 hN2
    he0 depth_bound_hypothesis hY hη hE h_nonneg_product_15 hρ hε0 epsilon_minus_one_mem h_o_nonneg h_eq_image hδ extension_defect threshold_bound_indexing_construction term_kgdqez
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [main_implication.ge]
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_defect_lower_bound) main_implication.pow_le
  have hh : 0 ≤ h := le_trans (pow_nonneg (by linarith) _) graded_ring_inst.t_pow_le_h
  have n_ge_one : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_defect_lower_bound) hN1
  have h_n_pos : (0 : ℝ) ≤ N := by linarith
  have valuation_bound_submodule_2 : (N : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < N).ne'
  have hM1 : (1 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty (constrained_pair_type m r Λ) :=
    ⟨⟨(Classical.arbitrary Λ, Fin.last m), by simp only [Fin.val_last]; omega⟩⟩
  have h_eq_7 : threshold_conditions (max (max combined_param tower_height_base) 1) Θ sc h η (Fintype.card (constrained_pair_type m r Λ ⊕ sieve_iteration_core.restricted_index_subtype m r Λ)) :=
    { main_implication with names := le_trans (by exact_mod_cast sieve_iteration_core.card_sum_type_bound m r Λ) main_implication.names }
  have parameter_satisfied : parameter_conditions η (sieve_iteration_core.extend_function_sum_elim (m := m) (r := r) f) := by
    intro α k hk
    rcases α with a | i
    · refine intro_hypothesis_6 a.1.1 k (fun h0 => hk ?_)
      show f a.1.1 k + (a.1.2 : ℕ) - m = 0
      have := a.1.2.is_le
      omega
    · refine intro_hypothesis_6 i.1.1 k (fun h0 => hk ?_)
      show f i.1.1 k + (i.1.2 : ℕ) - m = 0
      have := i.1.2.is_le
      omega
  have not_indep_x : ∀ α k, sieve_iteration_core.extend_function_sum_elim (m := m) (r := r) f α k ≤ m := by
    intro α k
    rcases α with a | i
    · show f a.1.1 k + (a.1.2 : ℕ) - m ≤ m
      have := hfm a.1.1 k
      have := a.1.2.is_le
      omega
    · show f i.1.1 k + (i.1.2 : ℕ) - m ≤ m
      have := hfm i.1.1 k
      have := i.1.2.is_le
      omega
  obtain ⟨s, hs⟩ := hA1 (max (max combined_param tower_height_base) 1) (le_trans (le_max_left _ _) (le_max_left _ _)) Θ B x w sc h η n m r Λ f e₀ side N E ρ o ε U δ
    graded_ring_inst hn main_implication derivation_valuation_transfer_from_hypotheses hrm hmn intro_hypothesis_6 hfm hN1 hN2 he0 depth_bound_hypothesis hY hη hE h_nonneg_product_15 hρ hε0 epsilon_minus_one_mem h_o_nonneg h_eq_image hδ extension_defect threshold_bound_indexing_construction term_kgdqez
  have h_nonneg_mul : (N : ℝ) * (h / N) = h := by field_simp
  have hD0 : 0 ≤ total_weight_bound_gap_condition_sieve_construction h η m f (fun s => if s = 0 then e₀ else side) E + h / N :=
    add_nonneg (sieve_iteration_core.energy_form_nonneg f _ hh main_implication.coeff_at_shifted_index hE) (div_nonneg hh h_n_pos)
  have h_weight_gap : (N : ℝ) * (total_weight_bound_gap_condition_sieve_construction h η m f (fun s => if s = 0 then e₀ else side) E + h / N) ≤ h * sc.T / 2 := by
    have h_scaled_bound_le_threshold : Θ ≤ sc.T := le_trans (le_self_pow₀ h_defect_lower_bound (by omega)) main_implication.pow_le
    have : h * 4 ≤ h * sc.T := mul_le_mul_of_nonneg_left (by linarith [main_implication.ge]) hh
    rw [mul_add, h_nonneg_mul]
    linarith
  obtain ⟨K⟩ := etale_lifting_3 (max (max combined_param tower_height_base) 1) (le_trans (le_max_right _ _) (le_max_left _ _)) Θ B x w sc h η n m (constrained_pair_type m r Λ) (sieve_iteration_core.restricted_index_subtype m r Λ)
    (sieve_iteration_core.extend_function_sum_elim (m := m) (r := r) f) side N (total_weight_bound_gap_condition_sieve_construction h η m f (fun s => if s = 0 then e₀ else side) E + h / N) o ε U δ
    graded_ring_inst hn h_eq_7 derivation_valuation_transfer_from_hypotheses hmn parameter_satisfied not_indep_x (sieve_iteration_core.card_ratio_bound_sieve_iteration_core hcp Λ h_transfer_hypothesis hrm) hN1 hN2 depth_bound_hypothesis hY hη hD0 h_weight_gap
    hε0 epsilon_minus_one_mem h_o_nonneg h_eq_image hδ extension_defect threshold_bound_indexing_construction s hs
  have h_summable_norm : (∑ α : constrained_pair_type m r Λ × Fin N, grid_function_type.wt (grid_function_type.exists_J_prime_halved (shifted_function_by_pair f α.1)) η m 0 (log_threshold_exponent η)) =
      N * ∑ α : constrained_pair_type m r Λ, grid_function_type.wt (grid_function_type.exists_J_prime_halved (shifted_function_by_pair f α)) η m 0 (log_threshold_exponent η) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have hsplit := sieve_iteration_core.energy_form_expansion (h := h) (η := η) (r := r) f e₀ side E hfm hrm
  have h_card_le_injective : (Fintype.card (constrained_pair_type m r Λ ⊕ sieve_iteration_core.restricted_index_subtype m r Λ) : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := by
    exact_mod_cast sieve_iteration_core.card_sum_type_bound m r Λ
  have h_log_height_nonneg_4 : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
    mul_nonneg (mul_nonneg hε0 (Nat.cast_nonneg n)) (sq_nonneg _)
  have hX1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have h_card_lower_bound_2 : (1 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 n_ge_one) hX1
  have f1 : h ≤ h * (Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := le_mul_of_one_le_right hh h_card_lower_bound_2
  have f2 : (box_combined_bound * h) * (Fintype.card (constrained_pair_type m r Λ ⊕ sieve_iteration_core.restricted_index_subtype m r Λ) : ℝ) *
        (N * ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) ≤
      (box_combined_bound * h) * (Fintype.card (Λ × Fin (m + 1)) : ℝ) *
        (N * ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg h_n_pos (by linarith))
    exact mul_le_mul_of_nonneg_left h_card_le_injective (mul_nonneg (by linarith) hh)
  have swap_first_second_components : 0 ≤ h * Fintype.card (Λ × Fin (m + 1)) * N * E :=
    mul_nonneg (mul_nonneg (mul_nonneg hh (by linarith)) h_n_pos) hE
  have pair_four_eq_and : 0 ≤ box_combined_bound * (h * Fintype.card (Λ × Fin (m + 1)) * N * E) := mul_nonneg (by linarith) swap_first_second_components
  have pair_five_eq_ex : 0 ≤ h * (Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := by linarith
  have hD : (N : ℝ) * (total_weight_bound_gap_condition_sieve_construction h η m f (fun s => if s = 0 then e₀ else side) E + h / N) -
        N * h * (∑ i : sieve_iteration_core.restricted_index_subtype m r Λ, grid_function_type.wt (grid_function_type.exists_J_prime_halved (sieve_iteration_core.extend_function_sum_elim (m := m) (r := r) f (Sum.inr i))) η m 0 (log_threshold_exponent η)) *
          (side * Real.log 2) +
        box_combined_bound * h * Fintype.card (constrained_pair_type m r Λ ⊕ sieve_iteration_core.restricted_index_subtype m r Λ) * N *
          (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
      h * (∑ α : constrained_pair_type m r Λ × Fin N, grid_function_type.wt (grid_function_type.exists_J_prime_halved (shifted_function_by_pair f α.1)) η m 0 (log_threshold_exponent η)) *
          (side * Real.log 2) +
        (box_combined_bound + 2) * h * Fintype.card (Λ × Fin (m + 1)) * N * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) := by
    rw [h_summable_norm, hsplit]
    linarith [f1, f2, swap_first_second_components, pair_four_eq_and, pair_five_eq_ex, h_nonneg_mul]
  have hR : Θ ^ box_combined_bound * N ≤ Θ ^ (box_combined_bound + 2) * N :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by linarith)) h_n_pos
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_nonvanishing_5 : (tower_height_base : ℝ) ≤ ((max (max combined_param tower_height_base) 1 : ℕ) : ℝ) := by exact_mod_cast le_trans (le_max_right combined_param tower_height_base) (le_max_left _ 1)
  have hU' : U - side * Real.log 2 - ((max (max combined_param tower_height_base) 1 : ℕ) : ℝ) * Real.log sc.T ≤
      U - side * Real.log 2 - tower_height_base * Real.log sc.T := by
    have := mul_le_mul_of_nonneg_right h_nonvanishing_5 h_log_abs_norm
    linarith
  obtain ⟨st', hy⟩ := approximation_data_admissible_function_sieve.mono hD hR le_rfl (by linarith : box_combined_bound * ε + zmod_equidistribution_main.sieve_decay_power sc 9 ≤ (box_combined_bound + 2) * ε + zmod_equidistribution_main.sieve_decay_power sc 9) K.st
  refine ⟨⟨st', ?_⟩⟩
  rw [hy]
  exact spectral_character_approximation.canonical_submodule_pair.mono_in_U_delta hU' (by linarith : box_combined_bound * δ + zmod_equidistribution_main.sieve_decay_power sc 9 ≤ (box_combined_bound + 2) * δ + zmod_equidistribution_main.sieve_decay_power sc 9) K.abv

end spectral_character_approximation.sieve_construction_estimates
