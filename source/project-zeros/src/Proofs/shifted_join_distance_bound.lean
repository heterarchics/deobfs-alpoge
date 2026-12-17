module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.sieve_domination_bounds
public import Proofs.sieve_zeta_extension
public import Proofs.metric_approximation_bounds
public import Proofs.independent_component_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.shifted_join_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.independent_component_distance_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {a b : ℕ → ℝ → ℝ≥0}


private theorem dist_bound_shifted_joins (hab : ∀ m μ, a m μ ≤ b m μ) {Q q Q₂ : ℕ} [NeZero Q] [NeZero q]
    [NeZero Q₂] (six_condition_conjunction_structure : w.field_sieve_data sc Q b) (J₂ : w.field_sieve_data sc Q₂ a) {ζ : structure_with_cell_distance_bound w sc q b}
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T / 2) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (hT : sieve_condition sc) {Z : product_finite_type → ZMod Q₂} {X : product_finite_type → ZMod q} (h_subset_4 : uniform_random_variable (shifted_pair Z X)) :
    dist (J₂.Y Z ⊞₂ ζ.Y X) (J₂.Y (shift_label Z (lift_vec_to_O X)) ⊞₂ ζ.Y X) ≤
      2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) + (20 * sc.e + 20 * (4 / sc.T)) := by
  classical
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, hX, h_indep_pair_15⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_subset_4
  obtain ⟨B, hB, h_surjective_6⟩ := exists_independent_rename (ZMod Q) (Loc.shifted_pair one_point_weighted_sum_probabilistic_independence_bounds.1 hX.1)
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_q2_pos : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have hBX : Indep B X := Indep.mono h_surjective_6 (independent_family_measure.indep_self _) (independent_family_measure.indep_right Z X)
  have h_indep_shifted_pair_4 : Indep Z (shifted_pair B X) := (Indep.associativity_x h_surjective_6 h_indep_pair_15).2
  have h_proper_action_21 : uniform_random_variable (shifted_pair B X) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hB, hX, hBX⟩
  obtain ⟨h_unit_cofactor, -⟩ := Indep.rel_update hB hBX fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
  set C : product_finite_type → ZMod Q := shift_label B (lift_vec_to_O X) with h_c_def_2
  have h_measurable_shifted_4 : measurable_wrt C (shifted_pair B X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [C, shift_label, lift_vec_to_O, h1, h2]
  obtain ⟨h_upper_unipotent_2, h_upper_unipotent⟩ := Indep.rel_update one_point_weighted_sum_probabilistic_independence_bounds h_indep_shifted_pair_4 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.2.val : ℤ)) : ZMod Q₂)
  set global_reachable_set : product_finite_type → ZMod Q₂ := shift_label Z (lift_vec_to_O X) with h_reachable_def
  have h_indep_13 : Indep global_reachable_set (shifted_pair B X) := h_upper_unipotent
  have h_measurable_reach : measurable_wrt global_reachable_set (shifted_pair Z X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [global_reachable_set, shift_label, lift_vec_to_O, h1, h2]
  obtain ⟨h_dual_deriv_2, d_is_integral⟩ := Indep.rel_update h_upper_unipotent_2 h_indep_13 fun p : ZMod Q × ZMod q =>
    Equiv.subRight (((((p.1 + (((p.2.val : ℤ)) : ZMod Q)).val : ℤ)) : ZMod Q₂))
  set D : product_finite_type → ZMod Q₂ := fun ω => global_reachable_set ω - (((C ω).val : ℤ) : ZMod Q₂) with h_disc_eq
  have h_integrable_10 : Indep D (shifted_pair B X) := d_is_integral
  have h_is_unit_6 : uniform_random_variable D := h_dual_deriv_2
  have h_irred_poly : Indep D C := Indep.mono h_integrable_10 (independent_family_measure.indep_self _) h_measurable_shifted_4
  have h_intro_var2 : Indep D B := Indep.mono h_integrable_10 (independent_family_measure.indep_self _) (independent_family_measure.indep_left B X)
  have h_proper_analytic_51 : uniform_random_variable (shifted_pair D C) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_is_unit_6, h_unit_cofactor, h_irred_poly⟩
  have h_degree_bound_15 : shift_label D (lift_vec_to_O C) = global_reachable_set := by
    funext ω
    simp only [shift_label, lift_vec_to_O, D]
    ring
  obtain ⟨trunc_error_bound, h_eisenstein_data⟩ := Indep.rel_update h_is_unit_6 h_integrable_10 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set infinite_place_coefficient_data : ZMod Q → ℤ := fun x => (x.val : ℤ) with h_second_component_14
  set E : product_finite_type → ZMod Q₂ := shift_label D (infinite_place_coefficient_data ∘ B) with h_etale_chart_2
  have h_spec : Indep E (shifted_pair B X) := h_eisenstein_data
  have h_transfer_witness : uniform_random_variable E := trunc_error_bound
  set frobenius_lift_theta_axioms_bundle := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B with h_witness_60
  have step_mean_zero_17 : frobenius_lift_theta_axioms_bundle.step_mean = 0 := spectral_character_approximation.matrix_word_data.tow_mean_of_local_zero B hB.1
  have h_dense_approx : stabilizer_of_coloring (shifted_pair B X) frobenius_lift_theta_axioms_bundle := metric_approximation_bounds.dense_map_preserves_approx (independent_family_measure.indep_left B X) (W_Z_satisfies_predicate hB.1)
  have h_automorphism_fix : stabilizer_of_coloring (shifted_pair B X) (ζ.Y X) := metric_approximation_bounds.dense_map_preserves_approx (independent_family_measure.indep_right B X) (ζ.fix X hX)
  have h_stabilizer_17 : stabilizer_of_coloring (shifted_pair B X) (six_condition_conjunction_structure.Y C) := metric_approximation_bounds.dense_map_preserves_approx h_measurable_shifted_4 (six_condition_conjunction_structure.fix C h_unit_cofactor)
  have X_in_W_level_set : stabilizer_of_coloring (shifted_pair Z X) (J₂.Y Z ⊞₂ ζ.Y X) :=
    weighted_triple_approximation.indep_add_mem (metric_approximation_bounds.dense_map_preserves_approx (independent_family_measure.indep_left Z X) (J₂.fix Z one_point_weighted_sum_probabilistic_independence_bounds))
      (metric_approximation_bounds.dense_map_preserves_approx (independent_family_measure.indep_right Z X) (ζ.fix X hX))
  have h_stabilizer_fixed_8 : stabilizer_of_coloring (shifted_pair Z X) (J₂.Y global_reachable_set ⊞₂ ζ.Y X) :=
    weighted_triple_approximation.indep_add_mem (metric_approximation_bounds.dense_map_preserves_approx h_measurable_reach (J₂.fix global_reachable_set h_upper_unipotent_2))
      (metric_approximation_bounds.dense_map_preserves_approx (independent_family_measure.indep_right Z X) (ζ.fix X hX))
  have bilinear_form_inl_sum : (J₂.Y Z ⊞₂ ζ.Y X).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, J₂.mean Z one_point_weighted_sum_probabilistic_independence_bounds, ζ.mean X hX]; ring
  have bilinear_form_inr_sum : (J₂.Y global_reachable_set ⊞₂ ζ.Y X).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, J₂.mean global_reachable_set h_upper_unipotent_2, ζ.mean X hX]; ring
  have c1 := dist_preserved_by_independent_shift (w := w) h_surjective_6.symm bilinear_form_inl_sum bilinear_form_inr_sum X_in_W_level_set h_stabilizer_fixed_8 (W_Z_satisfies_predicate hB.1)
  rw [← c1]
  have r1 : (J₂.Y Z ⊞₂ ζ.Y X) ⊞₂ frobenius_lift_theta_axioms_bundle = J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ frobenius_lift_theta_axioms_bundle) :=
    mfs_additivity_independent h_indep_shifted_pair_4 (J₂.mean Z one_point_weighted_sum_probabilistic_independence_bounds) (J₂.fix Z one_point_weighted_sum_probabilistic_independence_bounds) h_automorphism_fix h_dense_approx
  have r2 : (J₂.Y global_reachable_set ⊞₂ ζ.Y X) ⊞₂ frobenius_lift_theta_axioms_bundle = J₂.Y global_reachable_set ⊞₂ (ζ.Y X ⊞₂ frobenius_lift_theta_axioms_bundle) :=
    mfs_additivity_independent h_indep_13 (J₂.mean global_reachable_set h_upper_unipotent_2) (J₂.fix global_reachable_set h_upper_unipotent_2) h_automorphism_fix h_dense_approx
  rw [r1, r2]
  have hcell : dist (six_condition_conjunction_structure.Y C ⊞₂ frobenius_lift_theta_axioms_bundle) (ζ.Y X ⊞₂ frobenius_lift_theta_axioms_bundle) ≤ 1 / sc.T := ζ.cell Q hQ pair_second_component six_condition_conjunction_structure B X h_proper_action_21
  have s1 : dist (J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ frobenius_lift_theta_axioms_bundle)) (J₂.Y Z ⊞₂ (six_condition_conjunction_structure.Y C ⊞₂ frobenius_lift_theta_axioms_bundle)) ≤ 1 / sc.T := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, zero_add, dist_comm]; exact hcell
  have s2 : dist (J₂.Y global_reachable_set ⊞₂ (six_condition_conjunction_structure.Y C ⊞₂ frobenius_lift_theta_axioms_bundle)) (J₂.Y global_reachable_set ⊞₂ (ζ.Y X ⊞₂ frobenius_lift_theta_axioms_bundle)) ≤ 1 / sc.T := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, zero_add]; exact hcell
  have q_ge_four : (Q : ℝ) * sc.T ^ 4 ≤ Q₂ := by
    have : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have t1 : J₂.Y global_reachable_set ⊞₂ (six_condition_conjunction_structure.Y C ⊞₂ frobenius_lift_theta_axioms_bundle) = (J₂.Y global_reachable_set ⊞₂ six_condition_conjunction_structure.Y C) ⊞₂ frobenius_lift_theta_axioms_bundle :=
    (mfs_additivity_independent h_indep_13 (J₂.mean global_reachable_set h_upper_unipotent_2) (J₂.fix global_reachable_set h_upper_unipotent_2) h_stabilizer_17 h_dense_approx).symm
  have h_approx_cond_14 := dist_bound_under_size_condition hT J₂ six_condition_conjunction_structure hab h_proper_analytic_51 q_ge_four
  rw [h_degree_bound_15] at h_approx_cond_14
  have t2 : dist ((J₂.Y global_reachable_set ⊞₂ six_condition_conjunction_structure.Y C) ⊞₂ frobenius_lift_theta_axioms_bundle) ((J₂.Y D ⊞₂ six_condition_conjunction_structure.Y C) ⊞₂ frobenius_lift_theta_axioms_bundle) ≤ 24 * sc.e + 16 / sc.T := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact h_approx_cond_14
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : (J₂.Y D ⊞₂ six_condition_conjunction_structure.Y C) ⊞₂ frobenius_lift_theta_axioms_bundle = (J₂.Y D ⊞₂ frobenius_lift_theta_axioms_bundle) ⊞₂ six_condition_conjunction_structure.Y C := by
    rw [mfs_additivity_independent h_integrable_10 (J₂.mean D h_is_unit_6) (J₂.fix D h_is_unit_6) h_stabilizer_17 h_dense_approx, op_commutativity (six_condition_conjunction_structure.Y C) frobenius_lift_theta_axioms_bundle,
      ← mfs_additivity_independent h_integrable_10 (J₂.mean D h_is_unit_6) (J₂.fix D h_is_unit_6) h_dense_approx h_stabilizer_17]
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation⟩ := ratio_bound_eight hQ₂
  have sum_nonneg_2 : H B ≤ sc.G := by
    have h1 := entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.entropy_bound_local hB.1
    rw [ZMod.card] at h1
    linarith [sc.t_upper_bound]
  have hκ : ∀ c : ZMod Q, |((infinite_place_coefficient_data c : ℤ) : ℝ)| ≤ (Q : ℝ) / Q₂ * Q₂ := by
    intro c
    rw [div_mul_cancel₀ _ h_q2_pos.ne', h_second_component_14]
    simp only [Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt c).le
  have embed_extended_into_augmented := additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_tau0 w J₂ h_is_unit_6 hB.1 h_intro_var2 sum_nonneg_2 infinite_place_coefficient_data hs1 hκ
  have hfp := tau_zero_bound hT pfaffian_as_determinant_of_submatrix h_unit_valuation
  have symplectic_action_implies_matrix_en : dist ((J₂.Y D ⊞₂ frobenius_lift_theta_axioms_bundle) ⊞₂ six_condition_conjunction_structure.Y C) ((J₂.Y E ⊞₂ frobenius_lift_theta_axioms_bundle) ⊞₂ six_condition_conjunction_structure.Y C) ≤ 50 * sc.e + 20 * (4 / sc.T) := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    refine embed_extended_into_augmented.trans ?_
    linarith
  have height_decrease_and_nor_bound_conclusion : (J₂.Y E ⊞₂ frobenius_lift_theta_axioms_bundle) ⊞₂ six_condition_conjunction_structure.Y C = J₂.Y E ⊞₂ (six_condition_conjunction_structure.Y C ⊞₂ frobenius_lift_theta_axioms_bundle) := by
    rw [mfs_additivity_independent h_spec (J₂.mean E h_transfer_witness) (J₂.fix E h_transfer_witness) h_dense_approx h_stabilizer_17, op_commutativity frobenius_lift_theta_axioms_bundle (six_condition_conjunction_structure.Y C)]
  have h_zmod_lift_bound : ∀ ω, |((lift_vec_to_O X ω : ℤ) : ℝ)| ≤ (q : ℝ) := by
    intro ω
    simp only [lift_vec_to_O, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt (X ω)).le
  have h_inverse_nonzero : Indep B (lift_vec_to_O X) := Indep.mono hBX (independent_family_measure.indep_self _) (by
    intro ω ω' h; simp only [lift_vec_to_O, h])
  have h_discrepancy_bound := exceptional_set_degree_bound hB h_inverse_nonzero h_zmod_lift_bound
  have h_indep_29 : ∀ ω, lift_vec_to_O C ω = lift_vec_to_O B ω + lift_vec_to_O X ω → E ω = Z ω := by
    intro ω hω
    have h_omega_ge_half : (((C ω).val : ℤ) : ZMod Q₂) = (((B ω).val : ℤ) : ZMod Q₂) + (((X ω).val : ℤ) : ZMod Q₂) := by
      have := congrArg (fun z : ℤ => (z : ZMod Q₂)) hω
      simpa [lift_vec_to_O] using this
    simp only [E, D, global_reachable_set, shift_label, lift_vec_to_O, Function.comp, infinite_place_coefficient_data]
    rw [h_omega_ge_half]
    ring
  have w_prob_bound : probability_x (fun ω => lift_vec_to_O E ω ≠ lift_vec_to_O Z ω) ≤ (q : ℝ) / Q := by
    refine le_trans (entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.entropy_monotone_in_event fun ω h => ?_) h_discrepancy_bound
    intro hω
    apply h
    simp only [lift_vec_to_O] at hω ⊢
    rw [h_indep_29 ω hω]
  obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one, hq3⟩ := ratio_bound_eight hQ
  have infimum_related_value := additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_small_disagreement w J₂ J₂ h_transfer_witness one_point_weighted_sum_probabilistic_independence_bounds integral_valued_implies_bounded_denominator w_prob_bound
  have hfq := tau_zero_bound hT norm_inv_two_rat_le_one hq3
  have relation_implies_algebraicity_lie_lattice_entry_bounds : dist (J₂.Y E ⊞₂ (six_condition_conjunction_structure.Y C ⊞₂ frobenius_lift_theta_axioms_bundle)) (J₂.Y Z ⊞₂ (six_condition_conjunction_structure.Y C ⊞₂ frobenius_lift_theta_axioms_bundle)) ≤ 20 * sc.e + 20 * (4 / sc.T) := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine infimum_related_value.trans ?_
    linarith
  rw [t1] at s2
  rw [bound_on_bind_one_pow_lie_lattice_entry_bounds] at t2
  rw [← height_decrease_and_nor_bound_conclusion] at relation_implies_algebraicity_lie_lattice_entry_bounds
  have d1 := dist_triangle (J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ frobenius_lift_theta_axioms_bundle)) (J₂.Y Z ⊞₂ (six_condition_conjunction_structure.Y C ⊞₂ frobenius_lift_theta_axioms_bundle)) (J₂.Y global_reachable_set ⊞₂ (ζ.Y X ⊞₂ frobenius_lift_theta_axioms_bundle))
  have d2 := dist_triangle (J₂.Y Z ⊞₂ (six_condition_conjunction_structure.Y C ⊞₂ frobenius_lift_theta_axioms_bundle)) ((J₂.Y E ⊞₂ frobenius_lift_theta_axioms_bundle) ⊞₂ six_condition_conjunction_structure.Y C)
    (J₂.Y global_reachable_set ⊞₂ (ζ.Y X ⊞₂ frobenius_lift_theta_axioms_bundle))
  have d3 := dist_triangle ((J₂.Y E ⊞₂ frobenius_lift_theta_axioms_bundle) ⊞₂ six_condition_conjunction_structure.Y C) ((J₂.Y D ⊞₂ frobenius_lift_theta_axioms_bundle) ⊞₂ six_condition_conjunction_structure.Y C)
    (J₂.Y global_reachable_set ⊞₂ (ζ.Y X ⊞₂ frobenius_lift_theta_axioms_bundle))
  have linear_combination_bounded_by_exponential := dist_triangle ((J₂.Y D ⊞₂ frobenius_lift_theta_axioms_bundle) ⊞₂ six_condition_conjunction_structure.Y C) ((J₂.Y global_reachable_set ⊞₂ six_condition_conjunction_structure.Y C) ⊞₂ frobenius_lift_theta_axioms_bundle)
    (J₂.Y global_reachable_set ⊞₂ (ζ.Y X ⊞₂ frobenius_lift_theta_axioms_bundle))
  rw [dist_comm] at relation_implies_algebraicity_lie_lattice_entry_bounds symplectic_action_implies_matrix_en t2
  have cubic_diophantine_bound_for_helper_fn := le_trans d1 (add_le_add s1 (le_trans d2 (add_le_add relation_implies_algebraicity_lie_lattice_entry_bounds (le_trans d3 (add_le_add symplectic_action_implies_matrix_en
    (le_trans linear_combination_bounded_by_exponential (add_le_add t2 s2)))))))
  refine cubic_diophantine_bound_for_helper_fn.trans (le_of_eq ?_)
  ring

theorem le_property_main_construction (hab : ∀ m μ, a m μ ≤ b m μ) {Q q : ℕ} [NeZero Q] [NeZero q] (J : w.field_sieve_data sc Q a)
    (h_approx_conditions_3 : w.field_sieve_data sc Q b)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_q2_ne_q : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (h_approx_cond_5 : w.field_sieve_data sc Q₂ a)
    {ζ : structure_with_cell_distance_bound w sc q b} (hζ : approximation_structure_zmod_equidistribution_main ζ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : sieve_condition sc) :
    Le (zmod_add_from_other_mod Q q) J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction ζ.toapproximation_data_field_sieve_construction (sieve_decay_power sc 1) := by
  classical
  refine ⟨fun d => (Equiv.addRight (((d.val : ℕ) : ZMod Q))).bijective, fun A X h_mul_le_16 => ?_⟩
  have h_approx_cond_14 : (fun o => zmod_add_from_other_mod Q q (A o) (X o)) = shift_label A (lift_vec_to_O X) := by
    funext o; simp [zmod_add_from_other_mod, shift_label, lift_vec_to_O]
  show dist (J.Y A ⊞₂ ζ.Y X) (J.Y (fun o => zmod_add_from_other_mod Q q (A o) (X o)) ⊞₂ ζ.Y X) ≤ sieve_decay_power sc 1
  rw [h_approx_cond_14]
  obtain ⟨h_sc_lower_bound, -, h_scheme_bound⟩ := metric_approximation_bounds.scheme_parameter_bounds hT pair_second_component
  obtain ⟨-, -, scheme_param_bound⟩ := metric_approximation_bounds.scheme_parameter_bounds hT h_q2_ne_q
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  obtain ⟨h_zeta_3, neg_vector_bound, -⟩ := exists_zeta_with_given_properties hT pair_second_component J
  have hY : ∀ V, h_zeta_3.Y V = J.Y V := fun V => congrFun (congrArg approximation_data_field_sieve_construction.Y neg_vector_bound) V
  have term_xkzjdq : uniform_random_variable (shifted_pair A X) := h_mul_le_16
  obtain ⟨hA, hX, h_bounds⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 term_xkzjdq
  obtain ⟨W₀, hW, independent_surjective⟩ := exists_independent_rename (ZMod Q₂) (Loc.shifted_pair hA.1 hX.1)
  obtain ⟨h_upper_unip, a'_y_eq⟩ := Indep.rel_update hA h_bounds fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
  set A' : product_finite_type → ZMod Q := shift_label A (lift_vec_to_O X) with h_adjoin_def
  have h_proper_action_10 : uniform_random_variable A' := h_upper_unip
  have h_indep_action_2 : Indep A' X := a'_y_eq
  have h_measurable_shifted_3 : measurable_wrt A' (shifted_pair A X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [A', shift_label, lift_vec_to_O, h1, h2]
  have h_measurable_3 : measurable_wrt (shifted_pair A' X) (shifted_pair A X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    show (A' ω, X ω) = (A' ω', X ω')
    simp only [A', shift_label, lift_vec_to_O, h1, h2]
  have h_indep : Indep W₀ (shifted_pair A' X) := Indep.mono independent_surjective (independent_family_measure.indep_self _) h_measurable_3
  have indep_shifted_4 : Indep (shifted_pair W₀ A) X := (Indep.associativity_x independent_surjective h_bounds).1
  have indep_shift_assoc : Indep (shifted_pair W₀ A') X := (Indep.associativity_x h_indep h_indep_action_2).1
  have h_complexity_bound_9 : Indep W₀ A := Indep.mono independent_surjective (independent_family_measure.indep_self _) (independent_family_measure.indep_left A X)
  have h_galois_orbit_map : Indep W₀ A' := Indep.mono h_indep (independent_family_measure.indep_self _) (independent_family_measure.indep_left A' X)
  have h_proper_action_16 : uniform_random_variable (shifted_pair W₀ A) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hW, hA, h_complexity_bound_9⟩
  have h_proper_analytic_7 : uniform_random_variable (shifted_pair W₀ A') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hW, h_proper_action_10, h_galois_orbit_map⟩
  set SubmoduleExpression := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W₀ with h_remaining_6
  have step_mean_zero : SubmoduleExpression.step_mean = 0 := spectral_character_approximation.matrix_word_data.tow_mean_of_local_zero W₀ hW.1
  have h_stabilizer_6 : stabilizer_of_coloring (shifted_pair W₀ A) SubmoduleExpression := metric_approximation_bounds.dense_map_preserves_approx (independent_family_measure.indep_left W₀ A) (W_Z_satisfies_predicate hW.1)
  have h_stabilizer_fixed : stabilizer_of_coloring (shifted_pair W₀ A') SubmoduleExpression := metric_approximation_bounds.dense_map_preserves_approx (independent_family_measure.indep_left W₀ A') (W_Z_satisfies_predicate hW.1)
  have fx : stabilizer_of_coloring (shifted_pair A X) (J.Y A ⊞₂ ζ.Y X) :=
    weighted_triple_approximation.indep_add_mem (metric_approximation_bounds.dense_map_preserves_approx (independent_family_measure.indep_left A X) (J.fix A hA))
      (metric_approximation_bounds.dense_map_preserves_approx (independent_family_measure.indep_right A X) (ζ.fix X hX))
  have fx' : stabilizer_of_coloring (shifted_pair A X) (J.Y A' ⊞₂ ζ.Y X) :=
    weighted_triple_approximation.indep_add_mem (metric_approximation_bounds.dense_map_preserves_approx h_measurable_shifted_3 (J.fix A' h_proper_action_10))
      (metric_approximation_bounds.dense_map_preserves_approx (independent_family_measure.indep_right A X) (ζ.fix X hX))
  have height_max_height_cardinality_instances : (J.Y A ⊞₂ ζ.Y X).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, J.mean A hA, ζ.mean X hX]; ring
  have h_d'_prop : (J.Y A' ⊞₂ ζ.Y X).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, J.mean A' h_proper_action_10, ζ.mean X hX]; ring
  have c0 := dist_preserved_by_independent_shift (w := w) independent_surjective.symm height_max_height_cardinality_instances h_d'_prop fx fx' (W_Z_satisfies_predicate hW.1)
  rw [← c0]
  have g1 : (J.Y A ⊞₂ ζ.Y X) ⊞₂ SubmoduleExpression = (J.Y A ⊞₂ SubmoduleExpression) ⊞₂ ζ.Y X :=
    commute_independent_components indep_shifted_4 (J.mean A hA) step_mean_zero
      (metric_approximation_bounds.dense_map_preserves_approx (independent_family_measure.indep_right W₀ A) (J.fix A hA)) h_stabilizer_6 (ζ.fix X hX)
  have g2 : (J.Y A' ⊞₂ ζ.Y X) ⊞₂ SubmoduleExpression = (J.Y A' ⊞₂ SubmoduleExpression) ⊞₂ ζ.Y X :=
    commute_independent_components indep_shift_assoc (J.mean A' h_proper_action_10) step_mean_zero
      (metric_approximation_bounds.dense_map_preserves_approx (independent_family_measure.indep_right W₀ A') (J.fix A' h_proper_action_10)) h_stabilizer_fixed (ζ.fix X hX)
  rw [g1, g2]
  have hc1 := h_zeta_3.cell Q₂ hQ₂ scheme_param_bound h_approx_cond_5 W₀ A h_proper_action_16
  have norm_inv_two_complex_le_one := h_zeta_3.cell Q₂ hQ₂ scheme_param_bound h_approx_cond_5 W₀ A' h_proper_analytic_7
  rw [hY] at hc1 norm_inv_two_complex_le_one
  obtain ⟨h_mem_z, h_char_eval⟩ := Indep.rel_update hW independent_surjective fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set Z : product_finite_type → ZMod Q₂ := shift_label W₀ (lift_vec_to_O A) with h_z_def
  have h_proper_analytic_action_9 : uniform_random_variable Z := h_mem_z
  have h_z_inr_eq : Indep Z (shifted_pair A X) := h_char_eval
  have h_subset_4 : Indep Z X := Indep.mono h_z_inr_eq (independent_family_measure.indep_self _) (independent_family_measure.indep_right A X)
  have h_proper_analytic_25 : uniform_random_variable (shifted_pair Z X) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_proper_analytic_action_9, hX, h_subset_4⟩
  have measurable_wrt_shifted_pair : measurable_wrt Z (shifted_pair W₀ A) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [Z, shift_label, lift_vec_to_O, h1, h2]
  obtain ⟨h_indep_pair_iff_3, -⟩ := Indep.rel_update hW h_indep fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set Z' : product_finite_type → ZMod Q₂ := shift_label W₀ (lift_vec_to_O A') with hz'_def
  have proper_action_data_2 : uniform_random_variable Z' := h_indep_pair_iff_3
  have h_measurable_pair_3 : measurable_wrt Z' (shifted_pair W₀ A') := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [Z', shift_label, lift_vec_to_O, h1, h2]
  have eta2_over_eta3_cubed : (h_approx_cond_5.Y Z ⊞₂ ζ.Y X) ⊞₂ SubmoduleExpression = (h_approx_cond_5.Y Z ⊞₂ SubmoduleExpression) ⊞₂ ζ.Y X :=
    commute_independent_components indep_shifted_4 (h_approx_cond_5.mean Z h_proper_analytic_action_9) step_mean_zero (metric_approximation_bounds.dense_map_preserves_approx measurable_wrt_shifted_pair (h_approx_cond_5.fix Z h_proper_analytic_action_9)) h_stabilizer_6 (ζ.fix X hX)
  have analytic_zeta_polynomial_dependence_result : (h_approx_cond_5.Y Z' ⊞₂ ζ.Y X) ⊞₂ SubmoduleExpression = (h_approx_cond_5.Y Z' ⊞₂ SubmoduleExpression) ⊞₂ ζ.Y X :=
    commute_independent_components indep_shift_assoc (h_approx_cond_5.mean Z' proper_action_data_2) step_mean_zero (metric_approximation_bounds.dense_map_preserves_approx h_measurable_pair_3 (h_approx_cond_5.fix Z' proper_action_data_2)) h_stabilizer_fixed
      (ζ.fix X hX)
  have construction_bound := dist_bound_shifted_joins hab h_approx_conditions_3 h_approx_cond_5 (ζ := ζ) hQ h_scheme_bound hQ₂ hT h_proper_analytic_25
  obtain ⟨h_upper_unipotent_2, -⟩ := Indep.rel_update h_proper_analytic_action_9 h_subset_4 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q₂)
  have h_proper_action_11 : uniform_random_variable (shift_label Z (lift_vec_to_O X)) := h_upper_unipotent_2
  have h_zmod_lift_bound : ∀ ω, |((lift_vec_to_O X ω : ℤ) : ℝ)| ≤ (q : ℝ) := by
    intro ω
    simp only [lift_vec_to_O, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt (X ω)).le
  have indep_lift_2 : Indep A (lift_vec_to_O X) := Indep.mono h_bounds (independent_family_measure.indep_self _) (by
    intro ω ω' h; simp only [lift_vec_to_O, h])
  have h_discrepancy_bound := exceptional_set_degree_bound hA indep_lift_2 h_zmod_lift_bound
  have h_transform_inv_cancel : ∀ ω, lift_vec_to_O A' ω = lift_vec_to_O A ω + lift_vec_to_O X ω → Z' ω = shift_label Z (lift_vec_to_O X) ω := by
    intro ω hω
    have h_omega_ge_half : (((A' ω).val : ℤ) : ZMod Q₂) = (((A ω).val : ℤ) : ZMod Q₂) + (((X ω).val : ℤ) : ZMod Q₂) := by
      have := congrArg (fun z : ℤ => (z : ZMod Q₂)) hω
      simpa [lift_vec_to_O] using this
    simp only [Z', Z, shift_label, lift_vec_to_O]
    rw [h_omega_ge_half]
    ring
  have h_prob_bound_14 : probability_x (fun ω => lift_vec_to_O (shift_label Z (lift_vec_to_O X)) ω ≠ lift_vec_to_O Z' ω) ≤ (q : ℝ) / Q := by
    refine le_trans (entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.entropy_monotone_in_event fun ω h => ?_) h_discrepancy_bound
    intro hω
    apply h
    simp only [lift_vec_to_O] at hω ⊢
    rw [h_transform_inv_cancel ω hω]
  obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one, hq3⟩ := ratio_bound_eight hQ
  have infimum_related_value := additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_small_disagreement w h_approx_cond_5 h_approx_cond_5 h_proper_action_11 proper_action_data_2 integral_valued_implies_bounded_denominator h_prob_bound_14
  have hfq := tau_zero_bound hT norm_inv_two_rat_le_one hq3
  have e1 : dist ((J.Y A ⊞₂ SubmoduleExpression) ⊞₂ ζ.Y X) ((h_approx_cond_5.Y Z ⊞₂ SubmoduleExpression) ⊞₂ ζ.Y X) ≤ 1 / sc.T := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]; exact hc1
  have e2 : dist ((h_approx_cond_5.Y Z ⊞₂ SubmoduleExpression) ⊞₂ ζ.Y X) ((h_approx_cond_5.Y (shift_label Z (lift_vec_to_O X)) ⊞₂ ζ.Y X) ⊞₂ SubmoduleExpression) ≤
      2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) + (20 * sc.e + 20 * (4 / sc.T)) := by
    rw [← eta2_over_eta3_cubed]
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact construction_bound
  have eval_rename_sum_inr_eq_aeval_map : dist ((h_approx_cond_5.Y (shift_label Z (lift_vec_to_O X)) ⊞₂ ζ.Y X) ⊞₂ SubmoduleExpression) ((h_approx_cond_5.Y Z' ⊞₂ SubmoduleExpression) ⊞₂ ζ.Y X) ≤
      20 * sc.e + 20 * (4 / sc.T) := by
    rw [← analytic_zeta_polynomial_dependence_result]
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine infimum_related_value.trans ?_
    linarith
  have bounded_rational_projection_from_linear_map : dist ((h_approx_cond_5.Y Z' ⊞₂ SubmoduleExpression) ⊞₂ ζ.Y X) ((J.Y A' ⊞₂ SubmoduleExpression) ⊞₂ ζ.Y X) ≤ 1 / sc.T := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact norm_inv_two_complex_le_one
  have cubic_diophantine_bound_for_helper_fn := le_trans (dist_triangle _ _ _) (add_le_add e1 (le_trans (dist_triangle _ _ _)
    (add_le_add e2 (le_trans (dist_triangle _ _ _) (add_le_add eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map)))))
  refine cubic_diophantine_bound_for_helper_fn.trans ?_
  have hsum : 1 / sc.T + ((2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) +
      (20 * sc.e + 20 * (4 / sc.T))) + ((20 * sc.e + 20 * (4 / sc.T)) + 1 / sc.T)) =
      260 / sc.T + 114 * sc.e := by ring
  rw [hsum]
  have h_scaled_bound_18 : 114 * sc.e ≤ 114 / sc.T := by
    have := sc.linear_log_cubic_bound
    calc 114 * sc.e ≤ 114 * (1 / sc.T) := by gcongr
      _ = 114 / sc.T := by ring
  have h_frac_ineq : 260 / sc.T + 114 / sc.T ≤ 1000 / sc.T := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) valuation_subring_integral.le
  have hfin := one_over_T_bound hT
  linarith

end spectral_character_approximation.zmod_equidistribution_main.shifted_join_bounds
