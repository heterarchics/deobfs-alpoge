import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.conjunction_fourteen_props
import Proofs.graded_partial_update

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice flow_update separates_points_by_algebra_maps indicator_nonneg_real nontrivial_weight_pair)
open bounded_height_framework.G (partition_block almost_commutes_with_matrix)

variable {ι : Type} [Finite ι] [DecidableEq ι]

private theorem bipartite_weighted_sum_lower_bound {n : ℕ} {dep : ι → ℕ} (not_indep_x : ∀ l, dep l ≤ n) (κ : ℝ)
    (hκ : 0 ≤ κ) (s t : partition_block dep → ℝ≥0) (β : partition_block dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * inner_product_of_up_maps_formula (almost_commutes_with_matrix dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * inner_product_of_up_maps_formula (almost_commutes_with_matrix dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ inner_product_of_up_maps_formula (almost_commutes_with_matrix dep) n κ x y := by
      unfold inner_product_of_up_maps_formula
      split_ifs <;> positivity
    positivity
  have hj : G.partition_block.snd_2 β < n := G.index_bounded_by_n_transference_main not_indep_x β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * inner_product_of_up_maps_formula (almost_commutes_with_matrix dep) n κ x y * G.wt dep s t y := by
    intro b u hu select_local_pick_structure
    set x₀ : almost_commutes_with_matrix dep × Fin n := ((β, b), ⟨G.partition_block.snd_2 β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, select_local_pick_structure]
    have hg : inner_product_of_up_maps_formula (almost_commutes_with_matrix dep) n κ x₀ x₀ = ((G.partition_block.snd_2 β : ℕ) + 1) * κ := by
      simp [inner_product_of_up_maps_formula, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    have hj1 : (1 : ℝ) ≤ (G.partition_block.snd_2 β : ℕ) + 1 := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.partition_block.snd_2 β : ℕ))]
    calc κ / 4 ≤ (u : ℝ) * (((G.partition_block.snd_2 β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.partition_block.snd_2 β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ hj1
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * inner_product_of_up_maps_formula (almost_commutes_with_matrix dep) n κ x₀ x₀ * G.wt dep s t x₀ := by
          rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * inner_product_of_up_maps_formula (almost_commutes_with_matrix dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) *
            inner_product_of_up_maps_formula (almost_commutes_with_matrix dep) n κ x y * G.wt dep s t y)
            (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
            (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

private theorem step_metric_bound {L : Type*} [valued_complete_lattice L] (w : step_function_structure_entropy_decomposition_determinant L) (x x' : ℝ) :
    valued_lattice.join_meet_val_diff (w.step x) (w.step x') ≤ |valued_lattice.val (w.step x) - valued_lattice.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [valued_lattice.dist_comm_modular_lattice_metric_2, valued_lattice.dist_eq_rank_sub (w.anti h)]
    exact le_abs_self _
  · rw [valued_lattice.dist_eq_rank_sub (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem prop_implication_chain_g_result : implication_chain_d_sieve_bilinear_intersection_axioms := by
  intro h_bound_46 _ _ h_intro_77 A n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_meet_step, strong_approximation, h_contradiction, -⟩ := bounded_height_framework.E.step_function_submodule_bounds.conjunction_of_fourteen_props_holds
  obtain ⟨h_dep_3, h_mem_5⟩ := hy
  obtain ⟨zero_le_w_mul_d, total_coeff_degree⟩ := (h_intro_77 K hK).step c y l h_dep_3
  have is_homogeneous_2 := hK.lam_pos_parameter_bounds_inequalities
  refine ⟨zero_le_w_mul_d, ?_, ?_⟩
  · have lam_ge_hundred : (100 : ℝ) ≤ K.D₀ := by
      have := hK.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.U36_one_plus_U_bound.trans hK.low.2.2.1)
    push_cast
    linarith
  refine (h_bound_46 K.S).mono h_mem_5 (by push_cast; nlinarith [hK.mu_one_nonneg_parameter_bounds_inequalities]) fun P hP hPR E hE => ?_
  obtain ⟨hF, hT⟩ := hPR
  have h_k_exists : good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) a.F E ((90 : ℕ) * K.π) := by exact_mod_cast hE
  have hdy := hT E h_k_exists
  have hU : uniform_random_variable (fun ω α => E α ω) := hE.1
  have left_kernel_of_one_minus_eps := (K.S.cont P hP).construct_jacket_instance
  set w := K.S.scaled_y0 (evaluate_z_on_dep K dep z) (G.wt dep s t) P E with h_w_def_2
  have aeval_homogeneous_scaling_span_integrality_transcendence : K.S.scaled_y0 (evaluate_z_on_dep K dep z) ((N : ℝ≥0) • G.wt dep s t) P E = (N : ℝ≥0) • w :=
    left_kernel_of_one_minus_eps.smul E _ _ _ hU hF
  have h_pos_n : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with h_y_def
  have hd : dist (A.fiber_map_x P y') w ≤ K.scaled_lambda 52 := by
    have hw' : w = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • w) := (inv_smul_smul₀ h_pos_n.ne' w).symm
    rw [h_y_def, masking_structure.proj_smul_x, hw', ← aeval_homogeneous_scaling_span_integrality_transcendence, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          dist (A.fiber_map_x P y) (K.S.scaled_y0 (evaluate_z_on_dep K dep z) ((N : ℝ≥0) • G.wt dep s t) P E)
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.scaled_lambda 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.scaled_lambda 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  have hnorm : w.C_measure_equals = ProbabilityTheory.gaussianReal 0 (poly_resultant w ^ 2).toNNReal :=
    left_kernel_of_one_minus_eps.normal E _ _ hU hF
  set v : ℝ≥0 := (poly_resultant w ^ 2).toNNReal with v_def_2
  have boolean_component_weight : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    have gram_det_result : poly_resultant w ^ 2 =
        ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * inner_product_of_up_maps_formula (almost_commutes_with_matrix dep) n K.S.κ x y * G.wt dep s t y := by
      rw [← normed_smul_metric_space.dist_self_eq_norm_sq]
      exact left_kernel_of_one_minus_eps.gram E _ _ _ hU hF
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := bipartite_weighted_sum_lower_bound (fun l => (hS.dep_pos_and_le_n l).2) K.S.κ K.S.kappa_nonneg s t β hβ
    rw [v_def_2, Real.coe_toNNReal _ (sq_nonneg _), gram_det_result]
    obtain ⟨ceiling_quotient_formula, -⟩ := hK.sum_lo_sq_times
    linarith
  have cons_le_sum_pairs : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) boolean_component_weight
  have h_v_pos : 0 < v := by exact_mod_cast cons_le_sum_pairs
  have hsq : K.lam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul cons_le_sum_pairs.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have hsq_sum : K.lam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul cons_le_sum_pairs.le]
    exact hsq
  have reduce_polynomial_identity_to_S : y'.step ((l : ℝ) / N) = y.step l := by
    rw [h_y_def, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (inv_ne_zero h_pos_n.ne')]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hr := hK.w_pos 35
  have hR := h_contradiction _ (A.fiber_map_x P y') w v (K.scaled_lambda 52) (K.scaled_lambda 35) ((l : ℝ) / N) h_v_pos hr hnorm hd
  rw [masking_structure.proj_step_commutes, reduce_polynomial_identity_to_S] at hR
  have hshift : valued_lattice.join_meet_val_diff (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (step_metric_bound w _ _).trans ?_
    rw [strong_approximation _ w v h_v_pos hnorm, strong_approximation _ w v h_v_pos hnorm]
    refine (h_meet_step _ _ _ (Real.sqrt_pos.2 cons_le_sum_pairs)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) is_homogeneous_2]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl is_homogeneous_2.le]
  have h_ratio_in_oval : K.scaled_lambda 52 / K.scaled_lambda 35 = 1 / (K.Q : ℝ) ^ 17 := by
    rw [div_eq_div_iff hr.ne' (hK.q_pow_pos 17).ne',
      ← hK.w_power_shift (a := 17) (i := 35) (j := 52) rfl]
    ring
  have h_norm_sq_bound_2 : 2 * (K.scaled_lambda 52 / K.scaled_lambda 35) ^ 2 = 2 / (K.Q : ℝ) ^ 34 := by
    rw [h_ratio_in_oval, div_pow, one_pow, ← pow_mul]
    ring
  have delta_bound_hypothesis : 2 * K.scaled_lambda 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq_sum) (hK.q_pow_pos 35)]
    have h1 := hK.w_power_shift (a := 35) (i := 0) (j := 35) rfl
    rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda] at h1
    linarith
  have h_j_bound_2 : 2 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.q_pow_pos 32
    have h_pow_split : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have h_pow_split_2 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have card_lower_bound_2 : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.q_at_least_100 hK.q_at_least_100 (by norm_num) hK.q_positive.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have h_quotient_prop : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul card_lower_bound_2 hK.q_at_least_100 (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [h_pow_split, h_pow_split_2, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 2 / (K.Q : ℝ) ^ 2 ≤ 2 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) card_lower_bound_2
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_quotient_prop
    linarith
  change valued_lattice.join_meet_val_diff (A.subgroup_map P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc valued_lattice.join_meet_val_diff (A.subgroup_map P (y.step l)) (w.step b)
      ≤ valued_lattice.join_meet_val_diff (A.subgroup_map P (y.step l)) (w.step ((l : ℝ) / N)) +
          valued_lattice.join_meet_val_diff (w.step ((l : ℝ) / N)) (w.step b) :=
        valued_lattice.triangle_inequality_relation _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
