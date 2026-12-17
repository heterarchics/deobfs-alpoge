module

public import Proofs.modular_form_lift_equiv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj

theorem high {lam η : ℝ} {T : tower_data_probabilistic_independence_bounds W n lam η} {yh : (product_finite_type → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh) {c : ℝ≥0}
    (hc : lam ≤ c) {δ₁ δ₂ D ν : ℝ} (up : pairwise_approximate_independence δ₁ yh fun E => lam.toNNReal • kernel_quotient_path_construction W E)
    (almost_everywhere_main_result : ∀ E E', uniform_random_variable (shifted_pair E E') → dist (c • T.G j E' ⊞₂ yh (span_scaled_element E E' p)) (c • T.G j E' ⊞₂ yh E) ≤ δ₂)
    (hD : ∀ E E' : product_finite_type → ZMod (p ^ n), uniform_random_variable E → uniform_random_variable E' → norm_from_origin (lam.toNNReal • kernel_quotient_path_construction W E ⊞₂ c • T.G j E') ≤ D)
    (hν : ∀ E, uniform_random_variable E → norm_from_origin (proj_onto_special_set (yh E)) ≤ ν) :
    pairwise_approximate_independence (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := fun E E₀ hu => by
  obtain ⟨sub_zero_one, h_action_data, residue_field_alg_instance⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hu
  obtain ⟨w_target, h_surjective, h_surj_2⟩ := exists_independent_surjective (ZMod (p ^ n)) hu.1
  obtain ⟨E', h_indep_surj, h_surj_4⟩ := exists_independent_surjective (ZMod (p ^ n)) (hu.1.shifted_pair h_surjective.1)
  have i₀ : Indep E₀ w_target := (indep_trans_right h_surj_2 (relation_right_projection _ _)).symm
  have fL : ∀ A B : product_finite_type → ZMod (p ^ n), measurable_wrt (span_scaled_element A B p) (shifted_pair A B) := fun A B => by unfold span_scaled_element; main_implication_chain_3_holds_equivalence_block_matrix_properti
  obtain ⟨hv_exists, h_indep_7⟩ : uniform_random_variable (span_scaled_element E₀ w_target p) ∧ Indep (span_scaled_element E₀ w_target p) w_target := shift h_action_data i₀ (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  set l := lam.toNNReal
  have Z_equiv := T.S_G_is j hj.le
  have norm_squared_bound : ∀ {L}, uniform_random_variable L → is_nonpositive_on_special_set (c • T.G j L) := fun hL => (Z_equiv.top_and_satisfy _ hL).smul c
  have constraint_function : ∀ {L}, uniform_random_variable L → stabilizer_of_fixed_point L (c • T.G j L) := fun hL => scaled_element_satisfies_predicate Z_equiv.eqv hL (measurable_self _) c
  have main_upper_bound_expression : stabilizer_of_fixed_point (span_scaled_element E₀ w_target p) (l • kernel_quotient_path_construction W (span_scaled_element E₀ w_target p)) := cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 hv_exists.1) l
  set x := l • kernel_quotient_path_construction W (span_scaled_element E₀ w_target p) ⊞₂ c • T.G j w_target with hx
  have fx : stabilizer_of_fixed_point (shifted_pair E₀ w_target) x := cond_set_closed_add (main_upper_bound_expression.mono (fL _ _)) ((constraint_function h_surjective).mono (relation_right_projection _ _))
  have iterate_99 : is_nonpositive_on_special_set x := (norm_and_null_independent_shift h_indep_7 ((loc_implies_of_map hv_exists.1).smul l) main_upper_bound_expression (constraint_function h_surjective)).2 (norm_squared_bound h_surjective)
  have j_extended_combined_conditions : proj_onto_config_range E₀ x = l • T.f j E₀ := T.prob_indep_bound_4 j hj c hc E₀ w_target (indep_pair_join_finite h_action_data h_surjective i₀)
  have step : ∀ {A A' : product_finite_type → ZMod (p ^ n)}, uniform_random_variable A → uniform_random_variable A' → Indep A (shifted_pair E₀ w_target) →
      Indep A' (shifted_pair (shifted_pair A E₀) w_target) →
      dist (proj_onto_config_range (shifted_pair E₀ A) ((c • T.G j A' ⊞₂ yh A) ⊞₂ x)) (yh A ⊞₂ l • T.f j E₀) ≤ √(2 * D * ν) ∧
      (c • T.G j A' ⊞₂ yh (span_scaled_element A A' p)) ⊞₂ x =
        (c • T.G j A' ⊞₂ c • T.G j w_target) ⊞₂ (yh (span_scaled_element A A' p) ⊞₂ l • kernel_quotient_path_construction W (span_scaled_element E₀ w_target p)) ∧
      uniform_random_variable (shifted_pair (span_scaled_element A A' p) (span_scaled_element E₀ w_target p)) := fun {A A'} pi_pow_mem_A prob_indep iA indep_pair_bound => by
    have successor_x : stabilizer_of_fixed_point (shifted_pair (shifted_pair A E₀) w_target) (yh A) := (hy.path_independent_of_z pi_pow_mem_A).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
    have fx' : stabilizer_of_fixed_point (shifted_pair (shifted_pair A E₀) w_target) x := fx.mono (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
    obtain ⟨h_basis_ext_2, iL⟩ : uniform_random_variable (shifted_pair (span_scaled_element A A' p) (span_scaled_element E₀ w_target p)) ∧ Indep (shifted_pair (span_scaled_element A A' p) (span_scaled_element E₀ w_target p)) (shifted_pair A' w_target) :=
      shift (f := fun ω => (((p : ℤ) : ZMod (p ^ n)) * A' ω, ((p : ℤ) : ZMod (p ^ n)) * w_target ω))
        (indep_pair_join_finite pi_pow_mem_A h_action_data (indep_trans_right iA (relation_left_projection _ _))) (indep_pair_bound.shift_assoc (iA.shift_assoc i₀).1).2 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
    refine ⟨?_, ?_, h_basis_ext_2⟩
    · rw [← (isometry_and_assoc_independent indep_pair_bound (norm_squared_bound prob_indep) (constraint_function prob_indep) successor_x fx').2,
        proj_add_independent_right indep_pair_bound (by main_implication_chain_3_holds_equivalence_block_matrix_properti) (norm_squared_bound prob_indep) (constraint_function prob_indep) (cond_set_closed_add successor_x fx'), add2_comm (yh A), add2_comm (yh A), ← j_extended_combined_conditions]
      have := indep_addition_approx_dist iA.symm (relation_left_projection _ _) (measurable_self A) fx (hy.path_independent_of_z pi_pow_mem_A) iterate_99
        (j_extended_combined_conditions ▸ ((T.lifted_G_satisfies_condition j hj).top_and_satisfy _ h_action_data).smul l) (hD _ _ hv_exists h_surjective) ((proj_fix_on_measurable (hy.path_independent_of_z pi_pow_mem_A)).symm ▸ hν A pi_pow_mem_A)
      rwa [proj_fix_on_measurable (hy.path_independent_of_z pi_pow_mem_A)] at this
    · rw [hx, add2_comm (l • kernel_quotient_path_construction W _)]
      exact (pythagorean_independent_families iL.symm (norm_squared_bound prob_indep) (norm_squared_bound h_surjective)
        ((norm_and_null_independent_shift (indep_trans_right indep_pair_bound (relation_right_projection _ _)) (norm_squared_bound prob_indep) (constraint_function prob_indep) (constraint_function h_surjective)).2 (norm_squared_bound h_surjective))
        ((constraint_function prob_indep).mono (relation_left_projection _ _)) ((constraint_function h_surjective).mono (relation_right_projection _ _))
        ((hy.path_independent_of_z (indep_pair_iff_probabilistic_independence_bounds_2.1 h_basis_ext_2).1).mono (relation_left_projection _ _)) (main_upper_bound_expression.mono (relation_right_projection _ _))).2.2
  have h_disagreement_min : Indep E (shifted_pair E₀ w_target) := ((indep_trans_right h_surj_2 (by main_implication_chain_3_holds_equivalence_block_matrix_properti : measurable_wrt (shifted_pair E₀ E) (shifted_pair E E₀))).shift_assoc
    residue_field_alg_instance.symm).1.symm.mono (measurable_self _) (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  obtain ⟨pi_pow_mem_A, iA⟩ := shift sub_zero_one h_disagreement_min (relation_left_projection _ _)
  obtain ⟨prob_indep, indep_pair_bound⟩ := shift h_indep_surj h_surj_4 (relation_right_projection _ _)
  obtain ⟨a₀, b₀, h_basis_ext_2⟩ := step sub_zero_one h_indep_surj h_disagreement_min h_surj_4
  obtain ⟨a₁, b₁, -⟩ := step pi_pow_mem_A prob_indep iA (indep_trans_right indep_pair_bound (by main_implication_chain_3_holds_equivalence_block_matrix_properti))
  have h_indep_pair_result := (boxop_contractive_right _ _ x).trans (almost_everywhere_main_result E E' (indep_pair_join_finite sub_zero_one h_indep_surj (indep_trans_right h_surj_4 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)).symm))
  have indep_pair_result := (boxop_contractive_right _ _ x).trans (almost_everywhere_main_result _ _ (indep_pair_join_finite pi_pow_mem_A prob_indep (indep_trans_right indep_pair_bound (by main_implication_chain_3_holds_equivalence_block_matrix_properti)).symm))
  have flat := T.h_le_refl j hj.le _ _ (indep_pair_join_finite h_indep_surj h_surjective (indep_trans_right h_surj_4 (relation_right_projection _ _)))
  rw [b₀] at h_indep_pair_result
  rw [b₁, ← smul_sup_x, flat, smul_sup_x, show span_scaled_element (fun ω => E ω + E₀ ω) (fun ω => E' ω + w_target ω) p =
    fun ω => span_scaled_element E E' p ω + span_scaled_element E₀ w_target p ω from funext fun ω => by simp only [span_scaled_element]; ring] at indep_pair_result
  have mid := (boxop_contractive_left (c • T.G j E' ⊞₂ c • T.G j w_target) _ _).trans (up _ _ h_basis_ext_2)
  have indicator_weighted_sum_circuit_complexity_encoding := (projection_lipschitz_sieve_projection_bounds (shifted_pair E₀ E) _ _).trans ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((dist_comm _ _).trans_le indep_pair_result) mid) h_indep_pair_result))
  have part : measurable_wrt (shifted_pair E₀ E) (shifted_pair E₀ fun ω => E ω + E₀ ω) := fun ω ω' e => by
    simp only [shifted_pair, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [barycenter_well_defined (Z' := shifted_pair E₀ E) (by main_implication_chain_3_holds_equivalence_block_matrix_properti) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add a₁ indicator_weighted_sum_circuit_complexity_encoding) a₀).trans_eq (by ring))

variable {s : Sc} {C₀ : ℕ} (h : large_params_struct s n C₀ p) {T : tower_data_probabilistic_independence_bounds W n s.lam s.inverse_log_squared} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (product_finite_type → ZMod q) → W.M.F} (hS : approx_condition_A T j δ yo) {ρ : ℝ≥0}
include h hS

theorem low (h_pow_bound_2 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : product_finite_type → ZMod (p ^ n), uniform_random_variable E → uniform_random_variable E' → norm_from_origin (ρ • T.q j E ⊞₂ s.lam_cast_eq • kernel_quotient_path_construction W E') ≤ D)
    (hν : ∀ E : product_finite_type → ZMod (p ^ n), uniform_random_variable E → norm_from_origin (proj_onto_special_set (conditional_modular_form_map s.lam_cast_eq ρ yo E)) ≤ ν) :
    pairwise_approximate_independence (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ))) (fun E => s.lam_cast_eq • T.G (j + 1) E) (conditional_modular_form_map s.lam_cast_eq ρ yo) :=
    fun E' E hu => by
  obtain ⟨h_indep_surj, sub_zero_one, residue_field_alg_instance⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hu
  obtain ⟨X, prob_indep_bound, iX⟩ := exists_independent_surjective (ZMod q) hu.1
  have h_indep_join_2 := indep_pair_join_finite prob_indep_bound sub_zero_one (indep_trans_right iX (relation_right_projection _ _))
  obtain ⟨B, h_prob_indep_2, identity_in_set⟩ := exists_independent_surjective (ZMod (p ^ n)) (h_indep_surj.1.shifted_pair h_indep_join_2.1)
  have Z_equiv := T.h_eqv_measurable j hj
  have h_val_eq_one := negated_E_preserves_property h_indep_join_2
  set compatible_valuation_value_group_triple_and_valuation_bounds := shift_label X fun ω => -zmod_to_int_lift E ω with aeval_sum_elim_eq
  have h_finitely_generated : measurable_wrt compatible_valuation_value_group_triple_and_valuation_bounds (shifted_pair X E) := by rw [aeval_sum_elim_eq]; main_implication_chain_3_holds_equivalence_block_matrix_properti
  have step : ∀ {B₁ A : product_finite_type → ZMod (p ^ n)}, uniform_random_variable (shifted_pair B₁ A) → Indep (shifted_pair B₁ A) (shifted_pair X E) →
      dist (proj_onto_config_range (shifted_pair A E) ((ρ • T.q j B₁ ⊞₂ s.lam_cast_eq • kernel_quotient_path_construction W fun ω => A ω + B₁ ω) ⊞₂ psi_alpha s.lam_cast_eq ρ yo X E))
        (s.lam_cast_eq • T.G (j + 1) A ⊞₂ conditional_modular_form_map s.lam_cast_eq ρ yo E) ≤ √(2 * D * ν) + √(s.lam ^ 2 / ρ) ∧
      (ρ • T.q j B₁ ⊞₂ s.lam_cast_eq • kernel_quotient_path_construction W fun ω => A ω + B₁ ω) ⊞₂ psi_alpha s.lam_cast_eq ρ yo X E =
        ρ • (T.q j B₁ ⊞₂ yo compatible_valuation_value_group_triple_and_valuation_bounds) ⊞₂ s.lam_cast_eq • kernel_quotient_path_construction W (shifted_pair (fun ω => A ω + B₁ ω) X) := fun {B₁ A} h_mem_5 quot_ring_hom => by
    obtain ⟨h_indep_pair_2, pi_pow_mem_A, i₁⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h_mem_5
    obtain ⟨uS, algebra_map_to_quotient⟩ := shift pi_pow_mem_A i₁.symm (measurable_self B₁)
    have squared_wronskian_determinant := (Z_equiv.top_and_satisfy _ h_indep_pair_2).smul ρ
    have h_finite_place_log := (loc_implies_of_map (W := W) uS.1).smul s.lam_cast_eq
    have scale_integer_matrix : stabilizer_of_fixed_point (shifted_pair B₁ A) (ρ • T.q j B₁) := scaled_element_satisfies_predicate Z_equiv.eqv h_indep_pair_2 (relation_left_projection _ _) ρ
    have main_upper_bound_expression : stabilizer_of_fixed_point (shifted_pair B₁ A) (s.lam_cast_eq • kernel_quotient_path_construction W fun ω => A ω + B₁ ω) := scaled_element_satisfies_predicate gaussian_measure_finite_type_equivalence uS (by main_implication_chain_3_holds_equivalence_block_matrix_properti) _
    have iterate_99 := (norm_and_null_independent_shift algebra_map_to_quotient.symm squared_wronskian_determinant (scaled_element_satisfies_predicate Z_equiv.eqv h_indep_pair_2 (measurable_self _) ρ) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 uS.1) s.lam_cast_eq)).2 h_finite_place_log
    constructor
    · have e := equals_shift (equivalence_preserved_under_scaling Z_equiv.eqv ρ) s.lam_cast_eq (indep_pair_join_finite pi_pow_mem_A h_indep_pair_2 i₁.symm)
      obtain ⟨n₄, h_dvd_trans⟩ := T.h_nonpositive_field j hj ρ hρ A pi_pow_mem_A
      have e' := conditional_map_equals_lift s.lam_cast_eq ρ hS.eqv h_indep_join_2
      have := indep_addition_approx_dist quot_ring_hom (relation_right_projection _ _) (relation_right_projection _ _) (cond_set_closed_add scale_integer_matrix main_upper_bound_expression) (lift_satisfies_sieve_projection_bounds s.lam_cast_eq ρ hS.eqv h_indep_join_2) iterate_99 (e ▸ n₄)
        (hD _ _ h_indep_pair_2 uS) (e' ▸ hν E sub_zero_one)
      rw [← e, ← e'] at this
      exact (dist_triangle _ _ _).trans (add_le_add this ((boxop_contractive_right _ _ _).trans (Real.le_sqrt_of_sq_le h_dvd_trans)))
    · rw [psi_alpha, ← (pythagorean_independent_families quot_ring_hom squared_wronskian_determinant h_finite_place_log iterate_99 scale_integer_matrix main_upper_bound_expression (scaled_element_satisfies_predicate hS.eqv h_val_eq_one h_finitely_generated ρ)
        (scaled_element_satisfies_predicate gaussian_measure_finite_type_equivalence prob_indep_bound (relation_left_projection _ _) _)).2.2, (independent_gaussian_additivity (quot_ring_hom.mono (by main_implication_chain_3_holds_equivalence_block_matrix_properti) (relation_left_projection _ _))).1, smul_sup_x,
        smul_sup_x]
  have i₀ : Indep (shifted_pair B E') (shifted_pair X E) := (identity_in_set.shift_assoc (iX.shift_assoc residue_field_alg_instance).2).1
  have u₀ := indep_pair_join_finite h_prob_indep_2 h_indep_surj (indep_trans_right identity_in_set (relation_left_projection _ _))
  obtain ⟨u₁, i₁⟩ : uniform_random_variable (shifted_pair (fun ω => B ω + (int_to_zmod_reduction _ (zmod_to_int_lift X) ω - E ω)) fun ω => E' ω + E ω) ∧
      Indep (shifted_pair (fun ω => B ω + (int_to_zmod_reduction _ (zmod_to_int_lift X) ω - E ω)) fun ω => E' ω + E ω) (shifted_pair X E) :=
    shift (f := fun ω => (int_to_zmod_reduction _ (zmod_to_int_lift X) ω - E ω, E ω)) u₀ i₀ (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  obtain ⟨a₀, b₀⟩ := step u₀ i₀
  obtain ⟨a₁, b₁⟩ := step u₁ i₁
  have T_r_determine_point : kernel_quotient_path_construction W (shifted_pair (fun ω => (E' ω + E ω) + (B ω + (int_to_zmod_reduction _ (zmod_to_int_lift X) ω - E ω))) X) =
      kernel_quotient_path_construction W (shifted_pair (fun ω => E' ω + B ω) X) := by
    refine invariant_under_mutual_refinement (fun ω ω' e => ?_) fun ω ω' e => ?_ <;>
      simp only [shifted_pair, Prod.mk.injEq, int_to_zmod_reduction, zmod_to_int_lift] at e ⊢ <;> obtain ⟨e₁, e₂⟩ := e
    · exact ⟨by rw [e₂]; linear_combination e₁, e₂⟩
    · exact ⟨by rw [e₂] at e₁; linear_combination e₁, e₂⟩
  have part : measurable_wrt (shifted_pair E' E) (shifted_pair (fun ω => E' ω + E ω) E) := fun ω ω' e => by
    simp only [shifted_pair, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
  have indep_right : Indep B compatible_valuation_value_group_triple_and_valuation_bounds := indep_trans_right identity_in_set (measurable_wrt_trans h_finitely_generated (relation_right_projection _ _))
  have make_residue_ball_data := hS.make_residue_ball_data compatible_valuation_value_group_triple_and_valuation_bounds h_val_eq_one B h_prob_indep_2 indep_right
  have wrap := (small_v_discrepancy_bound prob_indep_bound (V := fun ω => -zmod_to_int_lift E ω) (indep_trans_right iX (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) (m := (p : ℝ) ^ n)
    fun ω => by simpa using int_lift_abs_le_q E ω).trans h_pow_bound_2
  have dq := of_target h.sieve_J_at_least_two h.log_card_zmod_pow_le_J_sieve_parameter_estimates_2 Z_equiv.eqv (gamma_order_anti_lex.1 (T.q_satisfies_indexed_norm_entropy_fiber_3 j hj)) (indep_pair_iff_probabilistic_independence_bounds_2.1 u₁).1
    (shift (f := fun ω => ((compatible_valuation_value_group_triple_and_valuation_bounds ω).val : ZMod (p ^ n))) h_prob_indep_2 indep_right (by main_implication_chain_3_holds_equivalence_block_matrix_properti)).1
    ((prob_mono_modular_update_probability fun ω kernel_nonzero_3 hw => kernel_nonzero_3 (by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hw
      simp only [Int.cast_add, Int.cast_neg, int_lift_rounds_back_mod_q] at this
      rw [int_to_zmod_reduction, sub_eq_add_neg, ← this, zmod_to_int_lift, Int.cast_natCast])).trans
      (wrap.trans (by linarith [h.per_vertex_budget 3, h.per_vertex_budget 4])))
  have indicator_weighted_sum_circuit_complexity_encoding : dist (ρ • (T.q j (fun ω => B ω + (int_to_zmod_reduction _ (zmod_to_int_lift X) ω - E ω)) ⊞₂ yo compatible_valuation_value_group_triple_and_valuation_bounds) ⊞₂
      s.lam_cast_eq • kernel_quotient_path_construction W (shifted_pair (fun ω => E' ω + B ω) X))
      (ρ • (T.q j B ⊞₂ yo compatible_valuation_value_group_triple_and_valuation_bounds) ⊞₂ s.lam_cast_eq • kernel_quotient_path_construction W (shifted_pair (fun ω => E' ω + B ω) X)) ≤ ρ * (δ + 1) := by
    refine (boxop_contractive_right _ _ _).trans ?_
    rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
    refine mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans
      ((add_le_add ((boxop_contractive_right _ _ _).trans dq) make_residue_ball_data).trans ?_)) ρ.coe_nonneg
    linarith [h.rho_times_le_one_sieve_parameter_estimates_2 h.sieve_lambda_interpolation_bound.2]
  rw [b₀] at a₀
  rw [b₁, T_r_determine_point, barycenter_well_defined (Z' := shifted_pair E' E) (by main_implication_chain_3_holds_equivalence_block_matrix_properti) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add a₁ ((projection_lipschitz_sieve_projection_bounds _ _ _).trans indicator_weighted_sum_circuit_complexity_encoding)) a₀).trans_eq (by ring))

theorem approximation_distance_bound_sieve_projection_bounds_3 (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : approx_condition_C T j δ m yo) {q' : ℕ} [NeZero q']
    (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m) {X : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} {E : product_finite_type → ZMod (p ^ n)}
    (prob_indep_bound : uniform_random_variable X) (sub_zero_one : uniform_random_variable E) (hi : Indep X (shifted_pair E X')) (hat : probability_x (fun ω => E ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (proj_onto_config_range X' (ρ • yo X ⊞₂ s.lam_cast_eq • kernel_quotient_path_construction W (shift_label X (zmod_to_int_lift X')))) (conditional_modular_form_map s.lam_cast_eq ρ yo E) ≤ ρ * (3 * δ + 1) := by
  classical
  obtain ⟨h_val_eq_one, ring_homomorphism_composition_special_vectors_and_weights⟩ := mod_shift_preserves_independence (V := zmod_to_int_lift X') prob_indep_bound hi (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have h_indep_join := indep_pair_join_finite h_val_eq_one sub_zero_one (indep_trans_right ring_homomorphism_composition_special_vectors_and_weights (relation_left_projection _ _))
  have var_in_poly_filtration : measurable_wrt X (shifted_pair (shift_label X (zmod_to_int_lift X')) X') := fun ω ω' e => by
    simp only [shifted_pair, Prod.mk.injEq, shift_label, zmod_to_int_lift] at e
    simpa [e.2] using e.1
  rw [conditional_map_equals_lift s.lam_cast_eq ρ hS.eqv h_indep_join, ← projection_independent_of_choice ring_homomorphism_composition_special_vectors_and_weights (relation_left_projection _ _) (lift_satisfies_sieve_projection_bounds s.lam_cast_eq ρ hS.eqv h_indep_join),
    ← projection_independent_of_choice ring_homomorphism_composition_special_vectors_and_weights (relation_right_projection _ _) (cond_set_closed_add (scaled_element_satisfies_predicate hS.eqv prob_indep_bound var_in_poly_filtration ρ) (scaled_element_satisfies_predicate gaussian_measure_finite_type_equivalence h_val_eq_one (relation_left_projection _ _) _))]
  refine (projection_lipschitz_sieve_projection_bounds _ _ _).trans ((boxop_contractive_right _ _ _).trans ?_)
  rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  set V : product_finite_type → ℤ := fun ω => if E ω = int_to_zmod_reduction _ (zmod_to_int_lift X') ω then zmod_to_int_lift X' ω - zmod_to_int_lift E ω else 0 with hV
  have perm_invariant_family_pointwise : measurable_wrt V (shifted_pair E X') := by rw [hV]; main_implication_chain_3_holds_equivalence_block_matrix_properti
  have one := hP.one X V prob_indep_bound (indep_trans_right hi perm_invariant_family_pointwise) fun ω => by
    have h₁ : (zmod_to_int_lift E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast int_lift_le_q E ω
    have h₂ := int_lift_le_q X' ω
    have h₃ := int_lift_nonneg E ω
    have h₄ := int_lift_nonneg X' ω
    simp only [hV]
    split_ifs with e
    · refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
      · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, int_lift_rounds_back_mod_q, e, int_to_zmod_reduction, sub_self]
      · rw [Int.cast_sub, abs_le]
        constructor <;> linarith
    · exact ⟨dvd_zero _, by rw [Int.cast_zero, abs_zero]; linarith⟩
  have up := of_target h.sieve_J_at_least_two hq hS.eqv hS.up (mod_shift_preserves_independence prob_indep_bound hi perm_invariant_family_pointwise).1 (negated_E_preserves_property h_indep_join)
    ((prob_mono_modular_update_probability fun ω kernel_nonzero_3 e => kernel_nonzero_3 (by simp only [shift_label, hV, ite_eq_left e]; push_cast; ring)).trans hat)
  linarith [dist_triangle_left (yo X) (yo (shift_label (shift_label X (zmod_to_int_lift X')) fun ω => -zmod_to_int_lift E ω)) (yo (shift_label X V)),
    h.rho_times_le_one_sieve_parameter_estimates_2 h.sieve_lambda_interpolation_bound.2]

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
