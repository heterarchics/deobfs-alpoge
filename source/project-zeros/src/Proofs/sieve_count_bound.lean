module

public import Proofs.iterative_zeta_inductive_data
public import Proofs.weight_sieve_construction
public import Proofs.character_sum_smooth_bound
public import Proofs.trunc_shift_coefficients

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

open Classical

theorem bound_on_sieve_count : ∀ (ce c : ℕ)  (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ → grid_function_type) (D R o e U δ δ₁ cost_structure h_cost em : ℝ) (ν : ℝ),
    hypotheses ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ cost_structure h_cost em →
    ∀ s : filtering_conditions w sc h η σ (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ cost_structure
      h_cost em, y_common_value s.y ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) := by
  intro ce c Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ _ k₀ a b D R o e U δ δ₁ cost_structure h_cost em ν H s
  have analytic_approx : 1 ≤ sc.T := (one_le_pow₀ (by linarith [H.step.ge] : (1 : ℝ) ≤ Θ)).trans H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (pow_pos (by linarith) c) H.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have hmn : m ≤ sc.n := by
    have hm := H.m_leq_D_n
    rw [← H.n_eq] at hm
    exact_mod_cast hm
  have eta_le_one : η ≤ 1 / 50 := H.eta_bound_7.trans (by norm_num)
  have hpos : (0 : ℝ) ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) := by positivity
  unfold y_common_value
  split_ifs with hX
  · set X := hX.choose with h_ratio_quantity_eq
    have h_det_unit : uniform_random_variable X := hX.choose_spec
    obtain ⟨h_cell_distance_bound_2, h_shifted_approx_struct, hgm, hgr, box_extension_bound⟩ := s.Z_satisfies_relation
    have hd := box_extension_bound X h_det_unit
    have h1 : uniform_random_variable fun o => (X o).1 :=
      independent_family_measure.indep_fst (E := fun o => (X o).1) (E' := fun o => (X o).2) h_det_unit
    have h2 : uniform_random_variable fun o => (X o).2 :=
      independent_family_measure.pair_independent_snd (E := fun o => (X o).1) (E' := fun o => (X o).2) h_det_unit
    have nm := smooth_number_character_sum_bounds.character_sum_squared_bound analytic_approx hh H.h_eta_pos_4 eta_le_one hmn
      (fun α => spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence.monotone_map_inequalities.trunc_preserves_property_polytope_transform_property_preservation (H.a_components_have_property α) _) h_cell_distance_bound_2 hgm _ h1
    have galois_topology_filter := smooth_number_character_sum_bounds.character_sum_squared_bound analytic_approx hh H.h_eta_pos_4 eta_le_one hmn
      (fun α => spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence.monotone_map_inequalities.shift_preserves_property_polytope_transform_property_preservation (H.a_components_have_property α) _) h_shifted_approx_struct hgr _ h2
    have height_product_bound_height_invariance_and_dependence : norm_from_origin ((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_shifted_approx_struct α).toapproximation_data_field_sieve_construction)).Y X) ≤
        Real.sqrt ((m + 1) * Fintype.card σ) + Real.sqrt ((m + 1) * Fintype.card σ) := by
      have hb := normed_smul_metric_space.op_lipschitz ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction).Y fun o => (X o).1)
        ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_shifted_approx_struct α).toapproximation_data_field_sieve_construction).Y fun o => (X o).2) 0 0
      rw [normed_smul_metric_space.op_zero_right] at hb
      exact hb.trans (add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt nm))
        ((le_abs_self _).trans (Real.abs_le_sqrt galois_topology_filter)))
    have hsq : Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
    have he : e * Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
      have h0 := H.linear_log_cubic_bound
      have k_nonneg := H.error_nonnegativity
      calc e * Real.sqrt (Fintype.card σ) ≤ 1 * Real.sqrt (Fintype.card σ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hsq
    have distance_triangle_ineq := dist_triangle (s.y.Y X)
      ((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_shifted_approx_struct α).toapproximation_data_field_sieve_construction)).Y X) 0
    change norm_from_origin (s.y.Y X) ≤ _
    have hn : norm_from_origin (s.y.Y X) = dist (s.y.Y X) 0 := rfl
    have hn' : norm_from_origin ((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_shifted_approx_struct α).toapproximation_data_field_sieve_construction)).Y X) =
        dist ((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_shifted_approx_struct α).toapproximation_data_field_sieve_construction)).Y X) 0 := rfl
    linarith
  · exact hpos

end spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly
