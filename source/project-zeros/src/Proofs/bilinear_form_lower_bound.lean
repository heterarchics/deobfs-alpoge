module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.independence_norm_bounds
public import Proofs.product_metric_decomp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {a g : ℕ → ℝ → ℝ≥0}


theorem bilinear_form_lower_bound_zmod_equidistribution_main (hT : sieve_condition sc) {height_cardinality_instances : ℝ} (h_sc_reaches : 1 ≤ height_cardinality_instances) (h_le_t_6 : height_cardinality_instances ≤ sc.T ^ (1 / 1000 : ℝ))
    (hga : weighted_integral_sum_additive_combinatorics_sieve sc.n a a ≤ height_cardinality_instances ^ 2) (hgg : weighted_integral_sum_additive_combinatorics_sieve sc.n g g ≤ height_cardinality_instances ^ 2) {Δ : Type} [Fintype Δ]
    {q' Q : ℕ} [NeZero q'] [NeZero Q] (χ : Δ → ZMod q') (hχ : uniform_fiber_cardinality χ) (torsion_character_quotient_representation : w.field_sieve_data sc Q a)
    (y : approximation_data_field_sieve_construction w Δ)
    (hy : ∀ X : product_finite_type → Δ, uniform_random_variable X → norm_from_origin (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {δ : ℝ} (h : Le (fun (b : ZMod Q) (d : Δ) => b + ((χ d).val : ZMod Q)) torsion_character_quotient_representation.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction y δ)
    (hQ : (q' : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (approx_cond_one_point : w.field_sieve_data sc Q g)
    {ζ : structure_with_cell_distance_bound w sc q' g} (hζ : approximation_structure_zmod_equidistribution_main ζ) {X : product_finite_type → Δ} (hX : uniform_random_variable X) :
    weighted_integral_sum_additive_combinatorics_sieve sc.n a g - sieve_decay_power sc 1 - 10 * δ * height_cardinality_instances ≤ inner_product_form (y.Y X) (ζ.Y fun o => χ (X o)) := by
  classical
  obtain ⟨h_t_lower_bound, -, h_ramification_tower⟩ := hT
  obtain ⟨h_smooth_cover, h_t_n_sq_le_p⟩ := independence_norm_misc.small sc.T sc.e h_t_lower_bound h_ramification_tower
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_t_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  clear h_t_lower_bound
  have monic_root_height_bound : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := independence_norm_misc.root_le_half_for_large_T h_sc_lower_bound
  have log_q_bound_6 : Real.log Q ≤ sc.T / 2 := pair_second_component.trans monic_root_height_bound
  set X' : product_finite_type → ZMod q' := fun o => χ (X o) with hX'
  have h_sum_elim_eq : measurable_wrt X' X := fun ω ω' hω => by simp only [hX', hω]
  have h_comp_data : uniform_random_variable X' := uniform_random_variable.comp hX hχ
  obtain ⟨B, h_bounded_2, hBX⟩ := probabilistic_independence_bounds.exists_independent_rename (ZMod Q) hX.1
  have h_proper_action_21 : uniform_random_variable (shifted_pair B X) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_bounded_2, hX, hBX⟩
  have h_shifted_pair_analytic : uniform_random_variable (shifted_pair B X') :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_bounded_2, h_comp_data, hBX.mono (fun _ _ hω => hω) h_sum_elim_eq⟩
  set B' : product_finite_type → ZMod Q := fun o => B o + ((χ (X o)).val : ZMod Q) with hB'
  have h_proper_analytic_action_5 : uniform_random_variable (shifted_pair B' X) := by
    let e : ZMod Q × Δ ≃ ZMod Q × Δ :=
      { toFun := fun p => (p.1 + ((χ p.2).val : ZMod Q), p.2)
        invFun := fun p => (p.1 - ((χ p.2).val : ZMod Q), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact uniform_random_variable.comp h_proper_action_21 (probabilistic_independence_bounds.equiv_is_valid e)
  have proper_analytic_data_4 : uniform_random_variable B' := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_proper_analytic_action_5).1
  have hB'X : Indep B' X := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_proper_analytic_action_5).2.2
  have h_measure_bound_4 : dist (torsion_character_quotient_representation.Y B ⊞₂ y.Y X) (torsion_character_quotient_representation.Y B' ⊞₂ y.Y X) ≤ δ := h.2 B X h_proper_action_21
  have hδ : 0 ≤ δ := le_trans dist_nonneg h_measure_bound_4
  have h_approx_cond_14 : shift_label B (lift_vec_to_O X') = B' := by
    funext o
    simp [shift_label, lift_vec_to_O, hB', hX']
  have hc := ζ.cell Q hQ log_q_bound_6 approx_cond_one_point B X' h_shifted_pair_analytic
  rw [h_approx_cond_14] at hc
  set F : w.A.M.F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B with hF
  have h_rank_function : is_nonpositive_on_special_set F := loc_implies_of_construction h_bounded_2.1
  have stabilizer_fixed_point_4 : stabilizer_of_coloring B F := W_Z_satisfies_predicate h_bounded_2.1
  have nonpos_on_special_8 : is_nonpositive_on_special_set (torsion_character_quotient_representation.Y B) := zero_norm_implies_special_property (A := w.A) (torsion_character_quotient_representation.mean B h_bounded_2)
  have nonpositive_on_special_2 : is_nonpositive_on_special_set (torsion_character_quotient_representation.Y B ⊞₂ F) := by
    refine zero_norm_implies_special_property (A := w.A) ?_
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, torsion_character_quotient_representation.mean B h_bounded_2, h_rank_function.step_mean, add_zero]
  have h_fixed_point_7 : stabilizer_of_coloring X (ζ.Y X') := independence_norm_misc.dense_map_preserves_approx h_sum_elim_eq (ζ.fix X' h_comp_data)
  have valuation_subring_matrix_transfer := (pythagorean_indep_families hBX nonpos_on_special_8 h_rank_function nonpositive_on_special_2 (torsion_character_quotient_representation.fix B h_bounded_2) stabilizer_fixed_point_4 (y.fix X hX) h_fixed_point_7).2.1
  have lie_adjoint_and_bilinear_forms := (pythagorean_indep_families hBX nonpos_on_special_8 h_rank_function nonpositive_on_special_2 (torsion_character_quotient_representation.fix B h_bounded_2) stabilizer_fixed_point_4 (y.fix X hX) (independence_norm_misc.holds_for_zero_good_regime_eventual_bounds X)).2.1
  rw [op_zero_right, inner_zero_right_normed_cone_structure_3, add_zero] at lie_adjoint_and_bilinear_forms
  have h_nonpos_special_4 : is_nonpositive_on_special_set (torsion_character_quotient_representation.Y B') := zero_norm_implies_special_property (A := w.A) (torsion_character_quotient_representation.mean B' proper_analytic_data_4)
  have h_nonpositive_8 : is_nonpositive_on_special_set (approx_cond_one_point.Y B') := zero_norm_implies_special_property (A := w.A) (approx_cond_one_point.mean B' proper_analytic_data_4)
  have h_nonpositive_2 : is_nonpositive_on_special_set (torsion_character_quotient_representation.Y B' ⊞₂ approx_cond_one_point.Y B') := by
    refine zero_norm_implies_special_property (A := w.A) ?_
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, torsion_character_quotient_representation.mean B' proper_analytic_data_4, approx_cond_one_point.mean B' proper_analytic_data_4, add_zero]
  have gaussian_sum_period_domain := (pythagorean_indep_families hB'X h_nonpos_special_4 h_nonpositive_8 h_nonpositive_2 (torsion_character_quotient_representation.fix B' proper_analytic_data_4) (approx_cond_one_point.fix B' proper_analytic_data_4) (y.fix X hX)
    (independence_norm_misc.holds_for_zero_good_regime_eventual_bounds X)).2.1
  rw [op_zero_right, inner_zero_right_normed_cone_structure_3, add_zero] at gaussian_sum_period_domain
  set Y := torsion_character_quotient_representation.Y B ⊞₂ y.Y X with hY
  have i_two_ge_one := cross_inner_product_approx Y (approx_cond_one_point.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F)
  have alpha_plus_three_le_two_pow_i_two := additive_pairing Y (approx_cond_one_point.Y B') F
  have index_type_d_lower_bound_one := cross_inner_product_approx (approx_cond_one_point.Y B') Y (torsion_character_quotient_representation.Y B' ⊞₂ y.Y X)
  rw [inner_symm_normed_cone_structure (approx_cond_one_point.Y B') Y, inner_symm_normed_cone_structure (approx_cond_one_point.Y B') (torsion_character_quotient_representation.Y B' ⊞₂ y.Y X), gaussian_sum_period_domain] at index_type_d_lower_bound_one
  have k_times_index_type_d_bounded_by := torsion_character_quotient_representation.cross_inner_product_approx w approx_cond_one_point proper_analytic_data_4
  have choice_cubic_bound := approx_cond_one_point.squared_norm_approx_error_bound w proper_analytic_data_4
  have norm_bound_15 : norm_from_origin (approx_cond_one_point.Y B') ≤ 2 * height_cardinality_instances := by
    have h0 := norm_nonneg_normed_cone_structure_3 (approx_cond_one_point.Y B')
    have h1 := (abs_le.1 choice_cubic_bound).2
    nlinarith
  have h_sep : norm_from_origin Y ≤ 3 * √sc.T := by
    have h1 := independence_norm_misc.norm_subadditive_norm_group_action_properties (torsion_character_quotient_representation.Y B) (y.Y X)
    have h2 := torsion_character_quotient_representation.ball_bounds w h_bounded_2
    have h3 := hy X hX
    rw [← Real.sqrt_eq_rpow] at h3
    rw [hY]
    linarith
  have P1' : inner_product_form Y (ζ.Y X' ⊞₂ F) = inner_product_form (torsion_character_quotient_representation.Y B) F + inner_product_form (y.Y X) (ζ.Y X') := by
    rw [op_commutativity (ζ.Y X') F]
    exact valuation_subring_matrix_transfer
  rw [P1'] at i_two_ge_one
  have moller_column_decomposition : norm_from_origin Y * dist (approx_cond_one_point.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F) ≤ 3 * √sc.T / sc.T := by
    calc norm_from_origin Y * dist (approx_cond_one_point.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F) ≤ 3 * √sc.T * (1 / sc.T) :=
          mul_le_mul h_sep hc dist_nonneg (by positivity)
      _ = 3 * √sc.T / sc.T := by ring
  have modular_difference_expression_derivative : norm_from_origin (approx_cond_one_point.Y B') * dist Y (torsion_character_quotient_representation.Y B' ⊞₂ y.Y X) ≤ 2 * height_cardinality_instances * δ :=
    mul_le_mul norm_bound_15 h_measure_bound_4 dist_nonneg (by linarith)
  have h_sum_bound_3 : sieve_decay_power sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [h_sum_bound_3]
  have a1 := abs_le.1 i_two_ge_one
  have a3 := abs_le.1 index_type_d_lower_bound_one
  have a_le_t_minus_invR_times_J_with_Q := abs_le.1 k_times_index_type_d_bounded_by
  have h_delta_bound_6 : 0 ≤ δ * height_cardinality_instances := mul_nonneg hδ (by linarith)
  linarith [a1.1, a1.2, a3.1, a3.2, a_le_t_minus_invR_times_J_with_Q.1, a_le_t_minus_invR_times_J_with_Q.2]

variable {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 400000 in
theorem main_bilinear_form_lower_bound (hT : sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {height_cardinality_instances : ℝ} (h_sc_reaches : 1 ≤ height_cardinality_instances)
    (h_le_t_6 : height_cardinality_instances ≤ sc.T ^ (1 / 1000 : ℝ)) {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)]
    {as log2_color_count : σ → ℕ → ℝ → ℝ≥0} (hga : ∀ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (as α) (as α) ≤ height_cardinality_instances ^ 2)
    (hgg : ∀ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (log2_color_count α) (log2_color_count α) ≤ height_cardinality_instances ^ 2)
    (torsion_character_quotient_representation : ∀ α, w.field_sieve_data sc (Q α) (as α)) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (hy : ∀ X : product_finite_type → ∀ α, ZMod (q α), uniform_random_variable X → norm_from_origin (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {δ : ℝ}
    (h : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) y (δ * √(Fintype.card σ)))
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (approx_cond_one_point : ∀ α, w.field_sieve_data sc (Q α) (log2_color_count α)) {ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (log2_color_count α)}
    (hζ : ∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) {X : product_finite_type → ∀ α, ZMod (q α)} (hX : uniform_random_variable X) :
    ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (as α) (log2_color_count α) - (sieve_decay_power sc 1 + 10 * δ * height_cardinality_instances) * Fintype.card σ ≤
      inner_product_form (y.Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X) := by
  classical
  obtain ⟨h_t_lower_bound, -, h_ramification_tower⟩ := hT
  obtain ⟨h_smooth_cover, h_t_n_sq_le_p⟩ := independence_norm_misc.small sc.T sc.e h_t_lower_bound h_ramification_tower
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_t_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  clear h_t_lower_bound
  have monic_root_height_bound : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := independence_norm_misc.root_le_half_for_large_T h_sc_lower_bound
  set N : ℝ := (Fintype.card σ : ℝ) with hN
  have valuation_bound_submodule_2 : 0 ≤ N := Nat.cast_nonneg _
  have hsN : √N ≤ N := independence_norm_misc.sqrt_le_self_nat _
  have sqrt_sq_eq_2 : √N * √N = N := Real.mul_self_sqrt valuation_bound_submodule_2
  have h_sqrt_nonneg_11 : 0 ≤ √N := Real.sqrt_nonneg N
  have h_mul_le_26 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  obtain ⟨B, h_bounded_2, hBX⟩ := probabilistic_independence_bounds.exists_independent_rename (∀ α, ZMod (Q α)) hX.1
  have h_proper_action_21 : uniform_random_variable (shifted_pair B X) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_bounded_2, hX, hBX⟩
  set B' : product_finite_type → ∀ α, ZMod (Q α) := fun o => zmod_shift_add (B o) (X o) with hB'
  have h_proper_analytic_action_5 : uniform_random_variable (shifted_pair B' X) := by
    let e : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (zmod_shift_add p.1 p.2, p.2)
        invFun := fun p => (fun α => p.1 α - ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => by ext α <;> simp [zmod_shift_add]
        right_inv := fun p => by ext α <;> simp [zmod_shift_add] }
    exact uniform_random_variable.comp h_proper_action_21 (probabilistic_independence_bounds.equiv_is_valid e)
  have proper_analytic_data_4 : uniform_random_variable B' := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_proper_analytic_action_5).1
  have hB'X : Indep B' X := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_proper_analytic_action_5).2.2
  have hBc := (indep_pi_iff (E := fun α ω => B ω α)).1 h_bounded_2
  have h_coeff_val_bound := (indep_pi_iff (E := fun α ω => B' ω α)).1 proper_analytic_data_4
  have deriv_u_eq_one : uniform_random_variable (fun ω α => (B ω α, X ω α)) :=
    uniform_random_variable.comp h_proper_action_21 (probabilistic_independence_bounds.equiv_is_valid
      ({ toFun := fun p α => (p.1 α, p.2 α)
         invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } :
        (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ ∀ α, ZMod (Q α) × ZMod (q α)))
  obtain ⟨h_weakly_differentiable, v_continuous_on⟩ := (indep_pi_iff (E := fun α ω => (B ω α, X ω α))).1 deriv_u_eq_one
  have h_analytic_at_2 : ∀ α, uniform_random_variable fun o => X o α := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (h_weakly_differentiable α)).2.1
  have h_measure_bound_4 : dist ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B ⊞₂ y.Y X)
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B' ⊞₂ y.Y X) ≤ δ * √N := h.2 B X h_proper_action_21
  have hδ : 0 ≤ δ * √N := le_trans dist_nonneg h_measure_bound_4
  have h_delta_bound_6 : 0 ≤ δ * N := by
    by_cases hN' : N = 0
    · simp [hN']
    · have hpos : 0 < √N := Real.sqrt_pos.2 (lt_of_le_of_ne valuation_bound_submodule_2 (Ne.symm hN'))
      have h0 : 0 * √N ≤ δ * √N := by simpa using hδ
      exact mul_nonneg (le_of_mul_le_mul_right h0 hpos) valuation_bound_submodule_2
  set F : w.A.M.F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B with hF
  have h_rank_function : is_nonpositive_on_special_set F := loc_implies_of_construction h_bounded_2.1
  have stabilizer_fixed_point_4 : stabilizer_of_coloring B F := W_Z_satisfies_predicate h_bounded_2.1
  have nonpos_on_special_8 : is_nonpositive_on_special_set ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B) :=
    zero_norm_implies_special_property (A := w.A) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).mean B h_bounded_2)
  have nonpositive_on_special_2 : is_nonpositive_on_special_set ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B ⊞₂ F) := by
    refine zero_norm_implies_special_property (A := w.A) ?_
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).mean B h_bounded_2, h_rank_function.step_mean, add_zero]
  have valuation_subring_matrix_transfer := (pythagorean_indep_families hBX nonpos_on_special_8 h_rank_function nonpositive_on_special_2 ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).fix B h_bounded_2) stabilizer_fixed_point_4
    (y.fix X hX) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).fix X hX)).2.1
  have lie_adjoint_and_bilinear_forms := (pythagorean_indep_families hBX nonpos_on_special_8 h_rank_function nonpositive_on_special_2 ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).fix B h_bounded_2) stabilizer_fixed_point_4
    (y.fix X hX) (independence_norm_misc.holds_for_zero_good_regime_eventual_bounds X)).2.1
  rw [op_zero_right, inner_zero_right_normed_cone_structure_3, add_zero] at lie_adjoint_and_bilinear_forms
  have h_nonpos_special_4 : is_nonpositive_on_special_set ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B') :=
    zero_norm_implies_special_property (A := w.A) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).mean B' proper_analytic_data_4)
  have h_nonpositive_8 : is_nonpositive_on_special_set ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B') :=
    zero_norm_implies_special_property (A := w.A) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).mean B' proper_analytic_data_4)
  have h_nonpositive_2 : is_nonpositive_on_special_set ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B' ⊞₂
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B') := by
    refine zero_norm_implies_special_property (A := w.A) ?_
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).mean B' proper_analytic_data_4,
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).mean B' proper_analytic_data_4, add_zero]
  have gaussian_sum_period_domain := (pythagorean_indep_families hB'X h_nonpos_special_4 h_nonpositive_8 h_nonpositive_2 ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).fix B' proper_analytic_data_4)
    ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).fix B' proper_analytic_data_4) (y.fix X hX) (independence_norm_misc.holds_for_zero_good_regime_eventual_bounds X)).2.1
  rw [op_zero_right, inner_zero_right_normed_cone_structure_3, add_zero] at gaussian_sum_period_domain
  have torsion_in_zero_set : ∀ α, (torsion_character_quotient_representation α).Y (fun o => B' o α) ∈ zero_valued_set w.A (fun o => B' o α) :=
    fun α => ⟨(torsion_character_quotient_representation α).fix _ (h_coeff_val_bound.1 α), (torsion_character_quotient_representation α).mean _ (h_coeff_val_bound.1 α)⟩
  have h_y_in_zero_set : ∀ α, (approx_cond_one_point α).Y (fun o => B' o α) ∈ zero_valued_set w.A (fun o => B' o α) :=
    fun α => ⟨(approx_cond_one_point α).fix _ (h_coeff_val_bound.1 α), (approx_cond_one_point α).mean _ (h_coeff_val_bound.1 α)⟩
  have local_invariant_smooth : inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B') ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B') =
      ∑ α, inner_product_form ((torsion_character_quotient_representation α).Y fun o => B' o α) ((approx_cond_one_point α).Y fun o => B' o α) :=
    independence_norm_misc.prod_sum_2 h_coeff_val_bound.2 torsion_in_zero_set h_y_in_zero_set
  have almost_finite_zeros : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B') ^ 2 =
      ∑ α, norm_from_origin ((approx_cond_one_point α).Y fun o => B' o α) ^ 2 := by
    rw [← norm_sq_eq_sq_norm]
    simp only [← norm_sq_eq_sq_norm]
    exact independence_norm_misc.prod_sum_2 h_coeff_val_bound.2 h_y_in_zero_set h_y_in_zero_set
  have h_torsion_char_zero_valued : ∀ α, (torsion_character_quotient_representation α).Y (fun o => B o α) ∈ zero_valued_set w.A (fun o => B o α) :=
    fun α => ⟨(torsion_character_quotient_representation α).fix _ (hBc.1 α), (torsion_character_quotient_representation α).mean _ (hBc.1 α)⟩
  have intermediate_field_discriminant_bounds : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B) ^ 2 =
      ∑ α, norm_from_origin ((torsion_character_quotient_representation α).Y fun o => B o α) ^ 2 := by
    rw [← norm_sq_eq_sq_norm]
    simp only [← norm_sq_eq_sq_norm]
    exact independence_norm_misc.prod_sum_2 hBc.2 h_torsion_char_zero_valued h_torsion_char_zero_valued
  have hcell : ∀ α, dist ((approx_cond_one_point α).Y (fun o => B' o α) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => B o α))
      ((ζ α).Y (fun o => X o α) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => B o α)) ≤ 1 / sc.T := by
    intro α
    have hc := (ζ α).cell (Q α) (hQ α) ((pair_second_component α).trans monic_root_height_bound) (approx_cond_one_point α) (fun o => B o α) (fun o => X o α) (h_weakly_differentiable α)
    have h_approx_cond_14 : shift_label (fun o => B o α) (lift_vec_to_O fun o => X o α) = fun o => B' o α := by
      funext o
      simp [shift_label, lift_vec_to_O, hB', zmod_shift_add]
    rwa [h_approx_cond_14] at hc
  have measurable_shifted_4 : ∀ α, measurable_wrt (fun o => B' o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    simp [hB', zmod_shift_add, hω.1, hω.2]
  have spec_inclusion_to_invertible_subalgebra : ∀ α, measurable_wrt (fun o => B o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.1
  have var_in_poly_filtration : ∀ α, measurable_wrt (fun o => X o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.2
  have mu : ∀ α, (approx_cond_one_point α).Y (fun o => B' o α) ∈ zero_valued_set w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨independence_norm_misc.dense_map_preserves_approx (measurable_shifted_4 α) ((approx_cond_one_point α).fix _ (h_coeff_val_bound.1 α)), (approx_cond_one_point α).mean _ (h_coeff_val_bound.1 α)⟩
  have coeff_lift_surjective : ∀ α, kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => B o α) ∈ zero_valued_set w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨independence_norm_misc.dense_map_preserves_approx (spec_inclusion_to_invertible_subalgebra α) (W_Z_satisfies_predicate (hBc.1 α).1), (loc_implies_of_construction (hBc.1 α).1).step_mean⟩
  have substitution_preserves_property : ∀ α, (ζ α).Y (fun o => X o α) ∈ zero_valued_set w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨independence_norm_misc.dense_map_preserves_approx (var_in_poly_filtration α) ((ζ α).fix _ (h_analytic_at_2 α)), (ζ α).mean _ (h_analytic_at_2 α)⟩
  have h_norm_bound_9 : F = span_of_finset_pairwise Finset.univ (fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => B o α)) :=
    (product_of_local_spaces w.A hBc.2 (fun α => (hBc.1 α).1)).symm
  have geometric_fiber_pullbacks : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B' ⊞₂ F =
      span_of_finset_pairwise Finset.univ (fun α => (approx_cond_one_point α).Y (fun o => B' o α) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => B o α)) := by
    rw [h_norm_bound_9]
    exact (additive_combinatorics_sieve.product_dist_and_shift w.A v_continuous_on mu coeff_lift_surjective).2
  have galois_root_adjoin : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X ⊞₂ F =
      span_of_finset_pairwise Finset.univ (fun α => (ζ α).Y (fun o => X o α) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => B o α)) := by
    rw [h_norm_bound_9]
    exact (additive_combinatorics_sieve.product_dist_and_shift w.A v_continuous_on substitution_preserves_property coeff_lift_surjective).2
  have h_sq_le_mq_bound := (additive_combinatorics_sieve.product_dist_and_shift w.A v_continuous_on (fun α => (admissible_set_property w.A _).box _ (mu α) _ (coeff_lift_surjective α))
    (fun α => (admissible_set_property w.A _).box _ (substitution_preserves_property α) _ (coeff_lift_surjective α))).1
  have h_gen_diff_eq_one : dist ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B' ⊞₂ F)
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X ⊞₂ F) ≤ √N / sc.T := by
    rw [geometric_fiber_pullbacks, galois_root_adjoin]
    have hs : ∑ α, dist ((approx_cond_one_point α).Y (fun o => B' o α) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => B o α))
        ((ζ α).Y (fun o => X o α) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => B o α)) ^ 2 ≤ N * (1 / sc.T) ^ 2 := by
      calc _ ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
            Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
        _ = N * (1 / sc.T) ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← h_sq_le_mq_bound] at hs
    have hc0 : 0 ≤ √N / sc.T := div_nonneg h_sqrt_nonneg_11 valuation_subring_integral.le
    have hcs : (√N / sc.T) ^ 2 = N * (1 / sc.T) ^ 2 := by
      rw [div_pow, Real.sq_sqrt valuation_bound_submodule_2]
      ring
    have moller_character_formula := dist_nonneg (x := span_of_finset_pairwise Finset.univ (fun α => (approx_cond_one_point α).Y (fun o => B' o α) ⊞₂
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => B o α))) (y := span_of_finset_pairwise Finset.univ (fun α => (ζ α).Y (fun o => X o α) ⊞₂
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => B o α)))
    nlinarith
  have norm_bound_15 : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B') ≤ 2 * height_cardinality_instances * √N := by
    have hs1 : ∑ α, norm_from_origin ((approx_cond_one_point α).Y fun o => B' o α) ^ 2 ≤ N * (4 * height_cardinality_instances ^ 2) := by
      calc _ ≤ ∑ _α : σ, 4 * height_cardinality_instances ^ 2 := Finset.sum_le_sum fun α _ => by
            have h1 := (abs_le.1 ((approx_cond_one_point α).squared_norm_approx_error_bound w (h_coeff_val_bound.1 α))).2
            have h2 := hgg α
            nlinarith
        _ = N * (4 * height_cardinality_instances ^ 2) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← almost_finite_zeros] at hs1
    have h0 := norm_nonneg_normed_cone_structure_3 ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B')
    have hc0 : 0 ≤ 2 * height_cardinality_instances * √N := mul_nonneg (by linarith) h_sqrt_nonneg_11
    nlinarith
  have h_norm_bound_34 : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B) ≤ 2 * √N * √sc.T := by
    have hs1 : ∑ α, norm_from_origin ((torsion_character_quotient_representation α).Y fun o => B o α) ^ 2 ≤ N * (4 * sc.T) := by
      calc _ ≤ ∑ _α : σ, 4 * sc.T := Finset.sum_le_sum fun α _ => by
            have h1 := (torsion_character_quotient_representation α).ball_bounds w (hBc.1 α)
            have h2 := norm_nonneg_normed_cone_structure_3 ((torsion_character_quotient_representation α).Y fun o => B o α)
            have h3 := Real.sq_sqrt valuation_subring_integral.le
            nlinarith
        _ = N * (4 * sc.T) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← intermediate_field_discriminant_bounds] at hs1
    have h0 := norm_nonneg_normed_cone_structure_3 ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B)
    have hc0 : 0 ≤ 2 * √N * √sc.T := by positivity
    have hsq : (2 * √N * √sc.T) ^ 2 = N * (4 * sc.T) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt valuation_bound_submodule_2, Real.sq_sqrt valuation_subring_integral.le]
      ring
    have h4 := Real.sqrt_le_sqrt hs1
    rwa [Real.sqrt_sq h0, ← hsq, Real.sqrt_sq hc0] at h4
  set Y := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B ⊞₂ y.Y X with hY
  have h_sep : norm_from_origin Y ≤ 2 * √N * √sc.T + √sc.T := by
    have h1 := independence_norm_misc.norm_subadditive_norm_group_action_properties ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B) (y.Y X)
    have h3 := hy X hX
    rw [← Real.sqrt_eq_rpow] at h3
    rw [hY]
    linarith
  have moller_column_decomposition : norm_from_origin Y * dist ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B' ⊞₂ F)
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X ⊞₂ F) ≤ 3 * N * √sc.T / sc.T := by
    calc _ ≤ (2 * √N * √sc.T + √sc.T) * (√N / sc.T) := mul_le_mul h_sep h_gen_diff_eq_one dist_nonneg (by positivity)
      _ = (2 * (√N * √N) + √N) * √sc.T / sc.T := by ring
      _ ≤ 3 * N * √sc.T / sc.T := by
        rw [sqrt_sq_eq_2]
        gcongr
        linarith
  have modular_difference_expression_derivative : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B') *
      dist Y ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B' ⊞₂ y.Y X) ≤ 2 * height_cardinality_instances * δ * N := by
    calc _ ≤ 2 * height_cardinality_instances * √N * (δ * √N) := mul_le_mul norm_bound_15 h_measure_bound_4 dist_nonneg (mul_nonneg (by linarith) h_sqrt_nonneg_11)
      _ = 2 * height_cardinality_instances * δ * (√N * √N) := by ring
      _ = 2 * height_cardinality_instances * δ * N := by rw [sqrt_sq_eq_2]
  have hsum : ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (as α) (log2_color_count α) - N * (100 * sc.e * sc.T) ≤
      ∑ α, inner_product_form ((torsion_character_quotient_representation α).Y fun o => B' o α) ((approx_cond_one_point α).Y fun o => B' o α) := by
    have h1 : ∑ α, (weighted_integral_sum_additive_combinatorics_sieve sc.n (as α) (log2_color_count α) - 100 * sc.e * sc.T) ≤
        ∑ α, inner_product_form ((torsion_character_quotient_representation α).Y fun o => B' o α) ((approx_cond_one_point α).Y fun o => B' o α) :=
      Finset.sum_le_sum fun α _ => by
        have := (abs_le.1 ((torsion_character_quotient_representation α).cross_inner_product_approx w (approx_cond_one_point α) (h_coeff_val_bound.1 α))).1
        linarith
    rw [Finset.sum_sub_distrib] at h1
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN] using h1
  have P1' : inner_product_form Y ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X ⊞₂ F) =
      inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B) F + inner_product_form (y.Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X) := by
    rw [op_commutativity _ F]
    exact valuation_subring_matrix_transfer
  have i_two_ge_one := cross_inner_product_approx Y ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B' ⊞₂ F)
    ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X ⊞₂ F)
  rw [P1'] at i_two_ge_one
  have alpha_plus_three_le_two_pow_i_two := additive_pairing Y ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B') F
  have index_type_d_lower_bound_one := cross_inner_product_approx ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B') Y
    ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B' ⊞₂ y.Y X)
  rw [inner_symm_normed_cone_structure _ Y, inner_symm_normed_cone_structure _ ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B' ⊞₂ y.Y X), gaussian_sum_period_domain, local_invariant_smooth] at index_type_d_lower_bound_one
  have h_sum_bound_3 : sieve_decay_power sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [h_sum_bound_3]
  have a1 := abs_le.1 i_two_ge_one
  have a3 := abs_le.1 index_type_d_lower_bound_one
  have ceiling_quotient_formula : 0 ≤ δ * N * height_cardinality_instances := mul_nonneg h_delta_bound_6 (by linarith)
  have degree_formula_local_embedding_approximation := mul_le_mul_of_nonneg_right h_t_n_sq_le_p valuation_bound_submodule_2
  have t2 : inner_product_form Y ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B') + inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (torsion_character_quotient_representation α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B) F ≤
      inner_product_form Y ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B' ⊞₂ F) := by
    rw [← lie_adjoint_and_bilinear_forms]
    exact alpha_plus_three_le_two_pow_i_two
  have t1 := a1.2
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := a3.1
  have symplectic_action_implies_matrix_en : ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (as α) (log2_color_count α) - N * (100 * sc.e * sc.T) - 2 * height_cardinality_instances * δ * N ≤
      inner_product_form Y ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_cond_one_point α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B') := by linarith
  have height_decrease_and_nor_bound_conclusion : ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (as α) (log2_color_count α) - N * (100 * sc.e * sc.T) - 2 * height_cardinality_instances * δ * N - 3 * N * √sc.T / sc.T ≤
      inner_product_form (y.Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X) := by linarith
  linear_combination height_decrease_and_nor_bound_conclusion + degree_formula_local_embedding_approximation + 8 * ceiling_quotient_formula

end spectral_character_approximation.zmod_equidistribution_main

