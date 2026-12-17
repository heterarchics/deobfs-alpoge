module

public import Proofs.lattice_sieve_indicator
public import Proofs.lattice_sieve_main
public import Proofs.siegel_pushforward
public import Proofs.cross_modular_distance_bound
public import Proofs.zmod_pair_shift_equiv
public import Proofs.tower_separation_bound
public import Proofs.approximation_structure_existence
public import Proofs.row_construction
public import Proofs.binomial_moment_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem main_approximation_existence_lattice_sieve_indicator_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {κ m k d Q q' i₀ kl uniform_zero_bound : ℕ} [NeZero Q]
    [NeZero q'] (factorial_divisibility_preservation : k + (d + 1) = m) (hmn : m ≤ sc.n) (hK : i₀ + uniform_zero_bound ≤ g.K) (hT : zmod_equidistribution_main.sieve_condition sc)
    (sieve_card_bound : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_s_q_le_eta : zeta_root_condition w sc g i₀ kl uniform_zero_bound m Q) (hsq : zeta_root_condition w sc g i₀ kl uniform_zero_bound m q')
    (hq : (q' : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ))
    (ζ₁ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc Q (iterative_threshold_construction g i₀ kl uniform_zero_bound m d α.2))
    (ζ₂ : ∀ β : is_norm_on_R2 κ k, structure_with_cell_distance_bound w sc q' (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound β))
    (ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc Q (iterative_threshold_construction g i₀ kl uniform_zero_bound m (d + 1) α.2))
    (h₁ : ∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ₁ α)) (h₂ : ∀ β, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ₂ β)) (h : ∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) :
    matrix_word_data.corner_distance_structure (pushforward_via_equiv (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ₁ α).toapproximation_data_field_sieve_construction))
        (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle ((m - k : ℕ) : ℝ≥0)) (approximation_data_field_sieve_construction.smul ((4 * m + k : ℕ) : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun β => (ζ₂ β).toapproximation_data_field_sieve_construction))))
      (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction))
      (5 * m * (zmod_equidistribution_main.sieve_decay_power sc 6 * √((κ * (m + 1) : ℕ) : ℝ))) := by
  have final_assembly_result : k ≤ m := by omega
  obtain ⟨sigmoid_lt_one_x, ha, hb⟩ := approximation_structure_and_tower_bounds.binomial_ratio_identities factorial_divisibility_preservation
  obtain ⟨rpow_sum_eq, h_ramification_tower, he0⟩ := approximation_structure_and_tower_bounds.moment_six_bounds hT
  have key := approximation_structure_and_tower_bounds.main_approximation_theorem_approximation_structure_and_tower_bounds (w := w) (Q := Q) (q' := q') final_assembly_result (5 * m : ℝ≥0)
    ((m - k : ℕ) : ℝ≥0) ((4 * m + k : ℕ) : ℝ≥0) (threshold_ratio m k) (1 - threshold_ratio m k) ha hb
    (F := fun α => (ζ₁ α).toapproximation_data_field_sieve_construction) (H := fun α => (ζ α).toapproximation_data_field_sieve_construction) (G := fun β => (ζ₂ β).toapproximation_data_field_sieve_construction)
    (e := fun _ => zmod_equidistribution_main.sieve_decay_power sc 6) (fun _ => he0) ?_ ?_
  · intro X hX
    refine le_trans (key X hX) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = ((κ * (m + 1) : ℕ) : ℝ) := by
      simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
    rw [hc, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he0]
    push_cast
    ring
  · intro β Z X' h_subset_4
    have height_bound_bilinear : ((approximation_structure_and_tower_bounds.up final_assembly_result β).2 : ℕ) ≤ k := Nat.le_of_lt_succ β.2.isLt
    obtain ⟨hs1, pfaffian_as_determinant_of_submatrix, hle, hbase, house_one_le_one_house_function_and_theta_polynomials⟩ := recurrence_decomposition (g := g) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound) factorial_divisibility_preservation height_bound_bilinear
    obtain ⟨h_row_construction, decreasing_trunc_seq_prop, h_teichmuller_zero, t_in_o⟩ := approximation_structure_and_tower_bounds.row_construction_properties (g := g) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound)
      (n := sc.n) hK hmn factorial_divisibility_preservation height_bound_bilinear
    obtain ⟨h_indicator, htS, h_indicator_bound⟩ := indicator_properties_lattice_sieve_indicator_bounds (g := g) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound) hK (n := sc.n) (k := k)
      (row := (approximation_structure_and_tower_bounds.up final_assembly_result β).2) (by omega)
    obtain ⟨indicator_bound_triple, h_tm_bound, lattice_sieve_bounds⟩ := indicator_properties_lattice_sieve_indicator_bounds (g := g) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound) hK (n := sc.n) (k := m)
      (row := (approximation_structure_and_tower_bounds.up final_assembly_result β).2) hmn
    obtain ⟨-, -, h_eventually_bound_2⟩ := properties_lattice_sieve_indicator_bounds (g := g) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound) hK hmn d (approximation_structure_and_tower_bounds.up final_assembly_result β).2
    have htop : ∀ j μ, replace_one_with_threshold m k (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) (approximation_structure_and_tower_bounds.up final_assembly_result β).2 j μ +
        (1 - threshold_ratio m k) * binarize_function (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) (approximation_structure_and_tower_bounds.up final_assembly_result β).2 j μ ≤
        indicator_sum_over_window g i₀ kl uniform_zero_bound m (approximation_structure_and_tower_bounds.up final_assembly_result β).2 j μ := fun j μ => by
      have h := h_eventually_bound_2 j μ
      rw [hs1] at h
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
    have threshold_zero_or : ∀ j μ, binarize_function (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) (approximation_structure_and_tower_bounds.up final_assembly_result β).2 j μ = 0 ∨
        binarize_function (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) (approximation_structure_and_tower_bounds.up final_assembly_result β).2 j μ = 1 := fun j μ => by
      unfold binarize_function
      split_ifs <;> simp
    have gen : ∀ (a₁ a₀ : ℕ → ℝ → ℝ≥0), a₁ = iterative_threshold_construction g i₀ kl uniform_zero_bound m d (approximation_structure_and_tower_bounds.up final_assembly_result β).2 →
        a₀ = iterative_threshold_construction g i₀ kl uniform_zero_bound m (d + 1) (approximation_structure_and_tower_bounds.up final_assembly_result β).2 →
        ∀ (z₁ : structure_with_cell_distance_bound w sc Q a₁) (z : structure_with_cell_distance_bound w sc Q a₀), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main z₁ → zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main z →
        dist (preserves_truncation Z ((z₁.Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ (1 - threshold_ratio m k) • (ζ₂ β).Y X') ⊞₂
          threshold_ratio m k • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X')) (z.Y Z) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
      intro a₁ a₀ h1 h0 z₁ z hz₁ hz
      rw [hs1] at h1
      rw [pfaffian_as_determinant_of_submatrix] at h0
      subst h1 h0
      exact pairing_pattern_structure.cross_modular_distance.main_distance_bound_cross_modular_distance sigmoid_lt_one_x hT sieve_card_bound ⟨h_row_construction, h_indicator, decreasing_trunc_seq_prop, indicator_bound_triple⟩ ⟨h_teichmuller_zero, htS, t_in_o, h_tm_bound⟩ h_indicator_bound threshold_zero_or
        lattice_sieve_bounds hle hbase house_one_le_one_house_function_and_theta_polynomials htop (approximation_structure_and_tower_bounds.existence_of_structures_with_properties hmn hK h_s_q_le_eta hsq _) hq hQ hz₁ (h₂ β) hz h_subset_4
    exact le_trans (gen _ _ rfl rfl (ζ₁ _) (ζ _) (h₁ _) (h _)) rpow_sum_eq
  · intro α hα X hX
    exact le_trans (approximation_structure_and_tower_bounds.tower_separation_bound hT sieve_card_bound hmn hK h_s_q_le_eta hQ d α.2 rfl
      (stabilize_when_row_lt_k (g := g) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound) factorial_divisibility_preservation hα) (ζ₁ α) (ζ α) X hX) h_ramification_tower

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds
