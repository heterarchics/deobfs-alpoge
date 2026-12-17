module

public import Proofs.zmod_tuple_bijections
public import Proofs.sieve_weight_constructions
public import Proofs.averaged_bound_inequality
public import Proofs.tower_weight_identities
public import Proofs.scaling_evaluation_bounds
public import Proofs.entropy_filter_composition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem field_power_bound : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
      (∑ v, complement_weight v * ∑ i : Fin m,
          entropy_decomposition_determinant.gl_index_type.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              apply_transform v (lift_modular (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * entropy_decomposition_determinant.gl_index_type.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (triangular_number_shifted m : ℝ) * combined_subspace + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) →
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : product_finite_type → lifted_state (curried_finset_map E) N, uniform_random_variable X → ∀ B : partition_block, B.Is X →
      -inner_product_form ((filter_construction_sieve_constructions_2 (w := w) (curried_finset_map E) N ϖ R).Y X) (partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤
        5 * m * H X + 5 * κ * (triangular_number_shifted m : ℝ) * combined_subspace +
          15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) + zmod_equidistribution_main.sieve_decay_power sc 5 := by
  obtain ⟨C, c, h_approx_bound_23⟩ := scaling_evaluation_bounds.main_lower_bound_estimate_scaling_evaluation_bounds
  refine ⟨C, c, ?_⟩
  intro w sc g h_infimum_bound_2 ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS E hreg hE R hR₁ hR₂ X hX B hB
  set exponential_growth_bounds_4 := partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant B with hnB
  have quadratic_form_real_part_nonnegativity : exponential_growth_bounds_4.step_mean = 0 := tower_composition_and_weight_identities.tower_is_zero (w := w) B
  have hϖ : (0 : ℝ) < ϖ := by
    rw [hS.approx_weight_eq]
    exact mul_pos (by norm_num) (mul_pos g.beta_pos_x (Real.exp_pos _))
  have h_aux_2 : (0 : ℝ≥0) < ϖ := by exact_mod_cast hϖ
  have existence_special_eigenvector : matrix_word_data.good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  set off_diagonal_block : Fin 3 → approximation_data_field_sieve_construction w (lifted_state (curried_finset_map E) N) := fun i =>
    approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (make_filter_object (w := w) m (example_values i) (lifted_eval (curried_finset_map E) N)) with z_decomposition
  set inner_prod_form := inner_product_form ((matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R off_diagonal_block).Y X) exponential_growth_bounds_4 with term_zkykmd
  have hA : ((3 : ℝ) * ϖ)⁻¹ * ∑ i, inner_product_form (matrix_step_filtration_foundations.trunc_id_of_bounded R (ϖ • (off_diagonal_block i).Y X)) exponential_growth_bounds_4 ≤ inner_prod_form := by
    have h := averaged_evaluation_bound.averaged_bound_inequality fin3_embedding_injective existence_special_eigenvector h_aux_2 R off_diagonal_block X exponential_growth_bounds_4 quadratic_form_real_part_nonnegativity
    have e : ((Nat.succ 2 : ℕ) : ℝ) = 3 := by norm_num
    rw [e] at h
    exact h
  have h_log_height_bound_3 : inner_product_form ((filter_construction_sieve_constructions_2 (w := w) (curried_finset_map E) N ϖ R).Y X) exponential_growth_bounds_4 = 3 * inner_prod_form := by
    have e : (filter_construction_sieve_constructions_2 (w := w) (curried_finset_map E) N ϖ R).Y X = (3 : ℝ≥0) • (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R off_diagonal_block).Y X := rfl
    rw [e, inner_smul_left_nnreal, term_zkykmd]
    norm_num
  have almost_every : ∀ i : Fin 3, (ϖ : ℝ) * ((mk_renaming_perm (example_values i) : ℝ) * inner_product_form ((make_filter_object (w := w) m (example_values i)
      (lifted_eval (curried_finset_map E) N)).Y X) exponential_growth_bounds_4) - ϖ * (m + zmod_equidistribution_main.sieve_decay_power sc 5 / 3) ≤ inner_product_form (matrix_step_filtration_foundations.trunc_id_of_bounded R (ϖ • (off_diagonal_block i).Y X)) exponential_growth_bounds_4 := by
    intro i
    have h := h_approx_bound_23 w sc g h_infimum_bound_2 ε Θ r κ m N ϖ i₀ kl uniform_zero_bound hS E hE R hR₁ hR₂ X hX B hB i
    have e : inner_product_form ((approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (make_filter_object (w := w) m (example_values i) (lifted_eval (curried_finset_map E) N))).Y X) exponential_growth_bounds_4 =
        (mk_renaming_perm (example_values i) : ℝ) * inner_product_form ((make_filter_object (w := w) m (example_values i) (lifted_eval (curried_finset_map E) N)).Y X) exponential_growth_bounds_4 :=
      inner_smul_left_nnreal _ _ _
    rw [e] at h
    exact h
  have threshold_le_u : ∀ (i : Fin 3) (v : Fin 3), example_values i = Q_to_B v →
      inner_product_form ((make_filter_object (w := w) m (example_values i) (lifted_eval (curried_finset_map E) N)).Y X) exponential_growth_bounds_4 =
        -∑ j : Fin m, entropy_decomposition_determinant.gl_index_type.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
          fun (k : Fin κ) (l : Fin ((j : ℕ) + 1)) =>
            apply_transform v (lift_modular (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ j.2.le) l)) := by
    intro i v hiv
    rw [tower_composition_and_weight_identities.weight_of_Y_equals_negative_sum_H (example_values i) (lifted_eval (curried_finset_map E) N) X hX B hB, Finset.sum_range, hiv]
    congr 1
    exact Finset.sum_congr rfl fun j _ => entropy_composition.H_partial_sum_decomposition E X hX v j
  set S : Fin 3 → ℝ := fun v => ∑ j : Fin m, entropy_decomposition_determinant.gl_index_type.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
      fun (k : Fin κ) (l : Fin ((j : ℕ) + 1)) =>
        apply_transform v (lift_modular (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ j.2.le) l)) with h_s_def_2
  have rational_in_zmultiples_implies_zero := threshold_le_u 0 2 rfl
  have hf1 := threshold_le_u 1 1 rfl
  have hf2 := threshold_le_u 2 0 rfl
  have hc0 : ((mk_renaming_perm (example_values 0) : ℝ≥0) : ℝ) = 4 := by simp [mk_renaming_perm, example_values]
  have hc1 : ((mk_renaming_perm (example_values 1) : ℝ≥0) : ℝ) = 3 := by simp [mk_renaming_perm, example_values]
  have norm_inv_two_complex_le_one : ((mk_renaming_perm (example_values 2) : ℝ≥0) : ℝ) = 3 := by simp [mk_renaming_perm, example_values]
  have h_last_bound_3 := almost_every 0
  have l_ne_one := almost_every 1
  have linear_le_tower := almost_every 2
  rw [hc0, rational_in_zmultiples_implies_zero] at h_last_bound_3
  rw [hc1, hf1] at l_ne_one
  rw [norm_inv_two_complex_le_one, hf2] at linear_le_tower
  rw [Fin.sum_univ_three] at hA
  have h_growth_bound : complement_weight 0 = 3 / 5 := by simp [complement_weight, A]; norm_num
  have h_lower_bound_27 : complement_weight 1 = 3 / 5 := by simp [complement_weight, A]; norm_num
  have index_value : complement_weight 2 = 4 / 5 := by simp [complement_weight, A]; norm_num
  rw [Fin.sum_univ_three, h_growth_bound, h_lower_bound_27, index_value, ← entropy_composition.H_eq_explicit_H E X hX] at hreg
  set Q : ℝ := 4 * S 2 + 3 * S 1 + 3 * S 0 with hQ
  have hsum : (ϖ : ℝ) * (-Q - (3 * m + zmod_equidistribution_main.sieve_decay_power sc 5)) ≤
      inner_product_form (matrix_step_filtration_foundations.trunc_id_of_bounded R (ϖ • (off_diagonal_block 0).Y X)) exponential_growth_bounds_4 + inner_product_form (matrix_step_filtration_foundations.trunc_id_of_bounded R (ϖ • (off_diagonal_block 1).Y X)) exponential_growth_bounds_4 +
        inner_product_form (matrix_step_filtration_foundations.trunc_id_of_bounded R (ϖ • (off_diagonal_block 2).Y X)) exponential_growth_bounds_4 := by
    have e : (ϖ : ℝ) * (-Q - (3 * m + zmod_equidistribution_main.sieve_decay_power sc 5)) =
        ((ϖ : ℝ) * (4 * -S 2) - ϖ * (m + zmod_equidistribution_main.sieve_decay_power sc 5 / 3)) + ((ϖ : ℝ) * (3 * -S 1) - ϖ * (m + zmod_equidistribution_main.sieve_decay_power sc 5 / 3)) +
          ((ϖ : ℝ) * (3 * -S 0) - ϖ * (m + zmod_equidistribution_main.sieve_decay_power sc 5 / 3)) := by
      rw [hQ]; ring
    rw [e]
    linarith
  have hC : (-Q - (3 * m + zmod_equidistribution_main.sieve_decay_power sc 5)) / 3 ≤ inner_prod_form := by
    have e : (-Q - (3 * m + zmod_equidistribution_main.sieve_decay_power sc 5)) / 3 = ((3 : ℝ) * ϖ)⁻¹ * ((ϖ : ℝ) * (-Q - (3 * m + zmod_equidistribution_main.sieve_decay_power sc 5))) := by
      field_simp
    rw [e]
    calc ((3 : ℝ) * ϖ)⁻¹ * ((ϖ : ℝ) * (-Q - (3 * m + zmod_equidistribution_main.sieve_decay_power sc 5)))
        ≤ ((3 : ℝ) * ϖ)⁻¹ * (inner_product_form (matrix_step_filtration_foundations.trunc_id_of_bounded R (ϖ • (off_diagonal_block 0).Y X)) exponential_growth_bounds_4 + inner_product_form (matrix_step_filtration_foundations.trunc_id_of_bounded R (ϖ • (off_diagonal_block 1).Y X)) exponential_growth_bounds_4 +
          inner_product_form (matrix_step_filtration_foundations.trunc_id_of_bounded R (ϖ • (off_diagonal_block 2).Y X)) exponential_growth_bounds_4) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ inner_prod_form := hA
  have hL : 0 ≤ Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) := by
    have h := Real.log_natCast_nonneg (4 * ((m + 1) * κ))
    push_cast at h ⊢
    exact h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : (3 : ℝ) * m ≤ 10 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) := by nlinarith
  rw [h_log_height_bound_3]
  linarith

end spectral_character_approximation.Filter
