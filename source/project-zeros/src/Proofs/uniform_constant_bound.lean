module
public import Proofs.residue_sieve_approximation
public import Proofs.free_lattice_independence
public import Proofs.bijective_action_lattice_bound
public import Proofs.approximation_transfer_2
public import Proofs.independence_measure_action
public import Proofs.scaling_approximation_error
public import Proofs.shift_weight_algebra
public import Proofs.zmod_shift_pairing_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

set_option maxHeartbeats 800000 in
theorem uniform_le_bound_with_constants : ∃ C : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {κ m k N modulus_exponent_shifted N₁ : ℕ} [NeZero N]
    [NeZero modulus_exponent_shifted] [NeZero N₁] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {finset_input : Finset (is_norm_on_R2 κ k → ℤ)} {ϖ : ℝ≥0} {R R₀ i₀ kl uniform_zero_bound : ℕ}
    {δ δ' o e S τ : ℝ}, zmod_equidistribution_main.sieve_condition sc → k < m → 0 < ϖ → 100 / (ϖ : ℝ) ≤ o → S ≤ sc.T ^ (1 / 1000 : ℝ) →
    Function.Injective (lifted_eval 𝓔 N) → Function.Injective (lifted_eval finset_input modulus_exponent_shifted) → finset_input.Nonempty →
    (∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) m v (lifted_eval 𝓔 N))) (R / ϖ) o) →
    (∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (matrix_word_data.perturbed_element_construction (dimension_gap m k v) id (make_filter_object (w := w) k v (lifted_eval finset_input modulus_exponent_shifted)))) (R / ϖ) o) →
    (∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) k v (lifted_eval finset_input modulus_exponent_shifted))) (R / ϖ) o) → 0 ≤ δ' → 0 ≤ δ → 0 ≤ e →
    (∀ v, Le (add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted) (make_filter_object (w := w) m v (lifted_eval 𝓔 N))
      (matrix_word_data.perturbed_element_construction (dimension_gap m k v) id (make_filter_object (w := w) k v (lifted_eval finset_input modulus_exponent_shifted))) δ') →
    matrix_word_data.valuation_ordering_property (filter_refinement (w := w) 𝓔 N ϖ R) S (100 * m) e → 0 ≤ τ → τ ≤ 1 → ((κ * (k + 1) * N₁ : ℕ) : ℝ) ≤ τ * modulus_exponent_shifted →
    matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := lifted_state finset_input modulus_exponent_shifted) 1) (R₀ / ϖ) o →
    matrix_word_data.corner_distance_structure (filter_construction_sieve_constructions_2 (w := w) finset_input modulus_exponent_shifted ϖ R) (matrix_word_data.perturbed_element_construction (5 * k : ℝ≥0) id (filter_refinement finset_input modulus_exponent_shifted ϖ R)) o →
    ∀ ζ : ∀ α : is_norm_on_R2 κ k, structure_with_cell_distance_bound w sc N₁ (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
    Le (shift_modular (𝓔 := finset_input) (N₁ := N₁)) (filter_refinement (w := w) finset_input modulus_exponent_shifted ϖ R)
      (approximation_data_field_sieve_construction.smul (5 * k : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) δ →
    Le (add_zmod_contribution (k := k) 𝓔 N (N₁ := N₁)) (filter_refinement (w := w) 𝓔 N ϖ R)
      (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle ((m - k : ℕ) : ℝ≥0)) (approximation_data_field_sieve_construction.smul ((4 * m + k : ℕ) : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)))
      (C * (δ + δ' + e + (m + 1) * o) + 100 * m * sqrt_three_tau_power_plus_tau_h τ S) := by
  refine ⟨1000, ?_⟩
  intro w sc g κ m k N modulus_exponent_shifted N₁ _ _ _ 𝓔 finset_input ϖ R R₀ i₀ kl uniform_zero_bound δ δ' o e S τ hT final_assembly_result hϖ h_delta_bound_2 hS hinj kernel_nonzero kernel_nonzero_2 h_kernel_nonzero_6 h_kernel_nonzero_2
    h_approximation_error h_delta_prime_bound hδ he hle hM g_nonzero_tau hτ1 hτ hF h_last_intro_2 ζ hζ hsup
  have h_aux_2 : (0 : ℝ) < ϖ := by exact_mod_cast hϖ
  have ho : 0 < o := lt_of_lt_of_le (by positivity) h_delta_bound_2
  have existence_special_eigenvector : matrix_word_data.good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hL : ∀ i : Fin 3, Le (add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted)
      (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (make_filter_object (w := w) m (example_values i) (lifted_eval 𝓔 N)))
      (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (matrix_word_data.perturbed_element_construction (dimension_gap m k (example_values i)) id
        (make_filter_object (w := w) k (example_values i) (lifted_eval finset_input modulus_exponent_shifted)))) (4 * δ') := by
    intro i
    refine matrix_word_data.le_monotone_in_delta (matrix_word_data.smul_le_mono (hle _) _) ?_
    have hc : ((mk_renaming_perm (example_values i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [mk_renaming_perm, example_values] <;> norm_num
    exact mul_le_mul_of_nonneg_right hc h_delta_prime_bound
  have h1 : Le (add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted) (filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R)
      (scaled_combination_filter ϖ R fun v => matrix_word_data.perturbed_element_construction (dimension_gap m k v) id (make_filter_object (w := w) k v (lifted_eval finset_input modulus_exponent_shifted)))
      ((3 : ℝ≥0) * (4 * δ' + 20 * o + 100 / ϖ)) :=
    matrix_word_data.smul_le_mono (matrix_word_data.lattice_distance_bound_predicate_height_bounds fin3_embedding_injective existence_special_eigenvector (by norm_num) hϖ hL (fun i => h_kernel_nonzero_6 _) (fun i => h_kernel_nonzero_2 _)) 3
  set ρ : Fin 3 → ℕ := ![0, 3 * (m - k), 3 * (m - k)] with hρ
  set z : Fin 3 → approximation_data_field_sieve_construction w (lifted_state finset_input modulus_exponent_shifted) := fun i =>
    approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (make_filter_object (w := w) k (example_values i) (lifted_eval finset_input modulus_exponent_shifted)) with hz
  have h_y_lt_im : ∀ i, approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (matrix_word_data.perturbed_element_construction (dimension_gap m k (example_values i)) id
      (make_filter_object (w := w) k (example_values i) (lifted_eval finset_input modulus_exponent_shifted))) = matrix_word_data.perturbed_element_construction (ρ i : ℝ≥0) id (z i) := by
    intro i
    rw [shift_weight_algebra.shift_smul_commute]
    congr 1
    fin_cases i <;> simp [hρ, mk_renaming_perm, dimension_gap, example_values]
  have hN1 := spectral_character_approximation.sieve_equidistribution.composite_approximation_error_bound_sieve_equidistribution fin3_embedding_injective existence_special_eigenvector (by norm_num) hϖ ρ z (fun i => h_approximation_error _)
    (fun i => by rw [← h_y_lt_im i]; exact h_kernel_nonzero_2 _) hF
  have hsum : (∑ v, ρ v) = 6 * (m - k) := by
    simp [hρ, Fin.sum_univ_three]
    ring
  set s : ℝ := ∑ v, (ρ v : ℝ) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have h_dual_pair : s ≤ 6 * m := by
    have : s = ((∑ v, ρ v : ℕ) : ℝ) := by rw [hs]; push_cast; rfl
    rw [this, hsum]
    exact_mod_cast Nat.mul_le_mul_left 6 (Nat.sub_le m k)
  have h_hom_bound : (scaled_combination_filter ϖ R fun v => matrix_word_data.perturbed_element_construction (dimension_gap m k v) id (make_filter_object (w := w) k v (lifted_eval finset_input modulus_exponent_shifted))) =
      approximation_data_field_sieve_construction.smul 3 (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R fun i => matrix_word_data.perturbed_element_construction (ρ i : ℝ≥0) id (z i)) := by
    show approximation_data_field_sieve_construction.smul 3 (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i))
      (matrix_word_data.perturbed_element_construction (dimension_gap m k (example_values i)) id (make_filter_object (w := w) k (example_values i) (lifted_eval finset_input modulus_exponent_shifted)))) = _
    simp only [h_y_lt_im]
  have l_maps_to_zero : filter_construction_sieve_constructions_2 (w := w) finset_input modulus_exponent_shifted ϖ R = approximation_data_field_sieve_construction.smul 3 (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R z) := rfl
  have h_deg : (3 : ℝ≥0) * (((∑ v, ρ v : ℕ) : ℝ≥0) / ((3 : ℕ) : ℝ≥0)) = ((6 * (m - k) : ℕ) : ℝ≥0) := by
    rw [hsum]
    apply NNReal.eq
    push_cast
    ring
  have h2 : matrix_word_data.corner_distance_structure (scaled_combination_filter ϖ R fun v => matrix_word_data.perturbed_element_construction (dimension_gap m k v) id (make_filter_object (w := w) k v (lifted_eval finset_input modulus_exponent_shifted)))
      (matrix_word_data.perturbed_element_construction ((6 * (m - k) : ℕ) : ℝ≥0) id (filter_construction_sieve_constructions_2 (w := w) finset_input modulus_exponent_shifted ϖ R))
      ((3 : ℝ≥0) * (10 * (1 + s) * o + 100 * (1 + s) / ϖ)) := by
    have := matrix_word_data.corner_distance_structure.smul 3 hN1
    rw [shift_weight_algebra.shift_smul_commute, h_deg, ← h_hom_bound, ← l_maps_to_zero] at this
    exact this
  have hd : ∃ d, m = k + d := ⟨m - k, by omega⟩
  obtain ⟨d, h_half_dim⟩ := hd
  have main_conjunction_third_group_holds : m - k = d := by omega
  have h3 : matrix_word_data.corner_distance_structure (matrix_word_data.perturbed_element_construction ((6 * (m - k) : ℕ) : ℝ≥0) id (filter_construction_sieve_constructions_2 (w := w) finset_input modulus_exponent_shifted ϖ R))
      (matrix_word_data.perturbed_element_construction ((5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)) id (filter_refinement (w := w) finset_input modulus_exponent_shifted ϖ R)) o := by
    have := matrix_word_data.corner_distance_structure.perturbed_element_construction ((6 * (m - k) : ℕ) : ℝ≥0) id h_last_intro_2
    rw [shift_weight_algebra.shift_composition_additive_shift_weight_algebra] at this
    have hc : (5 * k : ℝ≥0) + ((6 * (m - k) : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0) := by
      rw [main_conjunction_third_group_holds, h_half_dim]
      push_cast
      ring
    rw [hc] at this
    exact this
  have h_pos_mul : (0 : ℝ≥0) < 5 * m := by
    have : (0 : ℝ≥0) < m := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le k) final_assembly_result
    positivity
  have h_k_g_snd := shift_weight_algebra.split_shift_decomposition (5 * m : ℝ≥0) ((5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)) h_pos_mul le_self_add
    (filter_refinement (w := w) finset_input modulus_exponent_shifted ϖ R)
  rw [add_tsub_cancel_left] at h_k_g_snd
  have box_extension_bound := shift_weight_algebra.distance_triangle
    (matrix_word_data.corner_distance_structure.scale_tower (5 * m : ℝ≥0) (shift_weight_algebra.distance_triangle h2 h3)) h_k_g_snd
  have h4 : Le (add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted) (filter_refinement (w := w) 𝓔 N ϖ R)
      (matrix_word_data.perturbed_element_construction ((m - k : ℕ) : ℝ≥0) id (filter_refinement (w := w) finset_input modulus_exponent_shifted ϖ R))
      ((3 : ℝ≥0) * (4 * δ' + 20 * o + 100 / ϖ) +
        2 * ((3 : ℝ≥0) * (10 * (1 + s) * o + 100 * (1 + s) / ϖ) + o + 0)) :=
    matrix_word_data.le_approximate_triangle_y (matrix_word_data.le_truncation h1 (5 * m : ℝ≥0)) box_extension_bound
  have hp : Le (shift_modular (𝓔 := finset_input) (N₁ := N₁)) (approximation_data_field_sieve_construction.scaled_cycle ((m - k : ℕ) : ℝ≥0) : approximation_data_field_sieve_construction w (lifted_state finset_input modulus_exponent_shifted))
      (approximation_data_field_sieve_construction.scaled_cycle ((m - k : ℕ) : ℝ≥0) : approximation_data_field_sieve_construction w (is_norm_on_R2 κ k → ZMod N₁)) 0 := by
    have := matrix_word_data.le_entropy_transfer hsup.1 ((m - k : ℕ) : ℝ≥0) (id : lifted_state finset_input modulus_exponent_shifted → lifted_state finset_input modulus_exponent_shifted)
      (id : (is_norm_on_R2 κ k → ZMod N₁) → (is_norm_on_R2 κ k → ZMod N₁)) (fun d a => shift_modular a d) (fun d => (hsup.1 d).1)
      (fun a d => rfl) (w := w)
    rw [← shift_weight_algebra.constant_as_shift_of_zero, ← shift_weight_algebra.constant_as_shift_of_zero] at this
    exact this
  have h5 : Le (shift_modular (𝓔 := finset_input) (N₁ := N₁)) (matrix_word_data.perturbed_element_construction ((m - k : ℕ) : ℝ≥0) id (filter_refinement (w := w) finset_input modulus_exponent_shifted ϖ R))
      (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle ((m - k : ℕ) : ℝ≥0))
        (approximation_data_field_sieve_construction.smul ((4 * m + k : ℕ) : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction))) (0 + δ) := by
    have := matrix_word_data.le_monotone_under_add_right (matrix_word_data.le_additivity hp hsup)
      (approximation_data_field_sieve_construction.smul ((4 * (m - k) : ℕ) : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction))
    rw [shift_weight_algebra.add_smul_distributive,
      ← shift_weight_algebra.shift_id_equals_add_constant ((m - k : ℕ) : ℝ≥0) (filter_refinement (w := w) finset_input modulus_exponent_shifted ϖ R)] at this
    have hc : (5 * k : ℝ≥0) + ((4 * (m - k) : ℕ) : ℝ≥0) = ((4 * m + k : ℕ) : ℝ≥0) := by
      rw [main_conjunction_third_group_holds, h_half_dim]
      push_cast
      ring
    rw [hc] at this
    exact this
  have h_bijective_jnf : ∀ D : is_norm_on_R2 κ k → ZMod N₁, Function.Bijective fun a : lifted_state 𝓔 N => add_zmod_contribution (k := k) 𝓔 N a D := by
    intro D
    refine ⟨fun a b h => ?_, fun y => ⟨(y.1, fun α => y.2 α -
      (extend_index_set k (fun β => ((D β).val : ℤ)) α : ZMod N)), ?_⟩⟩
    · have h_coeff_eq_5 := congrArg Prod.fst h
      have h2' := congrArg Prod.snd h
      simp only [add_zmod_contribution] at h_coeff_eq_5 h2'
      exact Prod.ext h_coeff_eq_5 (funext fun α => add_right_cancel (congrFun h2' α))
    · simp [add_zmod_contribution]
  haveI : Nonempty (lifted_state finset_input modulus_exponent_shifted) := ⟨(⟨kernel_nonzero_2.choose, kernel_nonzero_2.choose_spec⟩, 0)⟩
  have hw := zmod_shift_pairing_bounds.pairing_mismatch_count_bound (N := N) (N₁ := N₁) 𝓔 finset_input hτ
  have hchain := matrix_word_data.le_composition_bound h4 h5 h_bijective_jnf g_nonzero_tau hτ1 (by convert hw) hM
  refine matrix_word_data.le_monotone_in_delta hchain ?_
  have aeval_valuation_one_preserved : 100 * (1 + s) / (ϖ : ℝ) = (1 + s) * (100 / ϖ) := by ring
  have choice_2_aI1_n1_le_k0_2T : (1 + s) * (100 / (ϖ : ℝ)) ≤ (1 + s) * o := mul_le_mul_of_nonneg_left h_delta_bound_2 (by linarith)
  have choice_a_n1_bound : s * o ≤ 6 * m * o := mul_le_mul_of_nonneg_right h_dual_pair ho.le
  rw [aeval_valuation_one_preserved]
  simp only [NNReal.coe_ofNat, Nat.cast_ofNat]
  nlinarith [choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound, h_delta_bound_2, ho, hs0, hδ, h_delta_prime_bound, he]

end spectral_character_approximation.pairing_pattern_structure
