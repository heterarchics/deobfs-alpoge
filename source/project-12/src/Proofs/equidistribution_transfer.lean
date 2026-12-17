import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity
import Proofs.graded_partial_update

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block solution_structure_valuation_derivation_core)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem equidistribution_transfer_main_implication_chain_2 (hH : encoding_preserved_under_surjective_homomorphism_approximation_framework) {dep : ι → ℕ} (N : ℕ) [NeZero N] (z : ι → ℤ) (F : solution_structure_valuation_derivation_core dep → integer_valued_function)
    (E : solution_structure_valuation_derivation_core dep → product_finite_type → ZMod N) (p : ℝ) (hE : good_polynomial_condition_approximation_framework N F E p) :
    good_polynomial_condition_approximation_framework N (G.step_update dep z F) (fun α ω => G.graded_piece_linear_map (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α) p :=
  hH N F E p (G.step_update dep z F) (G.graded_piece_linear_map fun l => (z l : ZMod N)) hE (G.step_additive_hom_surjective _) fun ω => by
    funext ⟨β, b⟩
    cases b <;> simp [G.graded_piece_linear_map, G.step_update]

theorem unit_scaling_identity_main_implication_chain_2 {dep : ι → ℕ} {N q : ℕ} (hq : IsUnit (q : ZMod N)) (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (z : ι → ℤ)
    (E : solution_structure_valuation_derivation_core dep → product_finite_type → ZMod N) :
    modified_evaluation_map q algebraic_structure_data_centralizer_adjoin_approximation z E = fun α ω => ((if α.2 then hq.unit ^ algebraic_structure_data_centralizer_adjoin_approximation (G.partition_block.fst_2 α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
      G.graded_piece_linear_map (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [modified_evaluation_map, G.graded_piece_linear_map, G.step_update]

theorem bipartite_weighted_sum_lower_bound {n : ℕ} {dep : ι → ℕ} (not_indep_x : ∀ l, dep l ≤ n) (κ : ℝ) (hκ : 0 ≤ κ)
    (s t : partition_block dep → ℝ≥0) (β : partition_block dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * inner_product_of_up_maps_formula (solution_structure_valuation_derivation_core dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * inner_product_of_up_maps_formula (solution_structure_valuation_derivation_core dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ inner_product_of_up_maps_formula (solution_structure_valuation_derivation_core dep) n κ x y := by
      unfold inner_product_of_up_maps_formula
      split_ifs <;> positivity
    positivity
  have hj : G.partition_block.snd_2 β < n := G.index_bounded_by_n_transference_main not_indep_x β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * inner_product_of_up_maps_formula (solution_structure_valuation_derivation_core dep) n κ x y * G.wt dep s t y := by
    intro b u hu select_local_pick_structure
    set x₀ : solution_structure_valuation_derivation_core dep × Fin n := ((β, b), ⟨G.partition_block.snd_2 β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, select_local_pick_structure]
    have hg : inner_product_of_up_maps_formula (solution_structure_valuation_derivation_core dep) n κ x₀ x₀ = ((G.partition_block.snd_2 β : ℕ) + 1) * κ := by
      simp [inner_product_of_up_maps_formula, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    calc κ / 4 ≤ (u : ℝ) * (((G.partition_block.snd_2 β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.partition_block.snd_2 β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.partition_block.snd_2 β : ℕ))])
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * inner_product_of_up_maps_formula (solution_structure_valuation_derivation_core dep) n κ x₀ x₀ * G.wt dep s t x₀ := by rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * inner_product_of_up_maps_formula (solution_structure_valuation_derivation_core dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) * inner_product_of_up_maps_formula (solution_structure_valuation_derivation_core dep) n κ x y *
            G.wt dep s t y) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y) (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

theorem step_val_distance_bound {L : Type*} [valued_complete_lattice L] (w : step_function_structure_entropy_decomposition_determinant L) (x x' : ℝ) :
    valued_lattice.join_meet_val_diff (w.step x) (w.step x') ≤ |valued_lattice.val (w.step x) - valued_lattice.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [valued_lattice.dist_comm_modular_lattice_metric_2, valued_lattice.dist_eq_rank_sub (w.anti h)]
    exact le_abs_self _
  · rw [valued_lattice.dist_eq_rank_sub (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem implication_chain_g_holds_main_implication_chain_2 : implication_chain_g_main_implication_chain_2 := by
  intro trivial_opaque_structure_instance determinant_product_formula_diophantine_bounded_representation h_intro_38 encoding_sum_construction A d n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := trivial_opaque_structure_instance.var
  obtain ⟨-, -, -, -, -, -, -, -, -, h_meet_step, strong_approximation, -, h_reduction_bound⟩ := trivial_opaque_structure_instance.steps
  have hM := h_intro_38 K hK
  have hG := determinant_product_formula_diophantine_bounded_representation K dep τ hK hS
  obtain ⟨h_dep_3, B, hB, hT⟩ := hy
  obtain ⟨zero_le_w_mul_d, total_coeff_degree⟩ := hM.step c y l h_dep_3
  have is_homogeneous := hK.sieve_lambda_positive
  have hQ := hK.Q_pos
  unfold main_data_bundle.growth_bounds_and_global_properties chain_threshold_structure.almost_every_def
  refine ⟨zero_le_w_mul_d, ?_, insert a.q B, ?_, fun P hP theta_in_nonunits => ?_⟩
  · have lam_ge_hundred : (100 : ℝ) ≤ K.D₀ := by
      have := hK.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.U36_one_plus_U_bound.trans hK.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [hK.mu_ge_one]
  rw [Finset.mem_insert, not_or] at theta_in_nonunits
  refine ⟨theta_in_nonunits.1, fun E hE => ?_⟩
  set E' : solution_structure_valuation_derivation_core dep → product_finite_type → ZMod ((P : ℕ) ^ n) := fun α ω => G.graded_piece_linear_map (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α with term_qbdnkt
  have h_k_exists : good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) (G.step_update dep z a.F) E' (90 * K.π) := equidistribution_transfer_main_implication_chain_2 hH _ z a.F E _ hE
  have hdy : dist (A.res_functorial_map P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.scaled_lambda 52 :=
    hT P hP theta_in_nonunits.2 E' (by exact_mod_cast h_k_exists)
  have kernel_nonzero_3 : (a.q : ℕ) ≠ (P : ℕ) := fun e => theta_in_nonunits.1 (Subtype.ext e.symm)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 kernel_nonzero_3))
  have neg_log_finite_place : uniform_random_variable fun ω α => modified_evaluation_map (a.q : ℕ) a.algebraic_structure_data_centralizer_adjoin_approximation z E α ω := (encoding_sum_construction _ _ a.algebraic_structure_data_centralizer_adjoin_approximation z E hq).1 hE.1
  have hunit : K.S.ζ P (modified_evaluation_map (a.q : ℕ) a.algebraic_structure_data_centralizer_adjoin_approximation z E) (G.wt dep s t) = K.S.ζ P E' (G.wt dep s t) := by
    rw [unit_scaling_identity_main_implication_chain_2 hq]
    exact K.S.unit P hP E' _ _ h_k_exists.1
  set w := K.S.ζ' P (modified_evaluation_map (a.q : ℕ) a.algebraic_structure_data_centralizer_adjoin_approximation z E) (G.wt dep s t) with h_w_def
  have box_extension_bound : dist w (K.S.ζ P E' (G.wt dep s t)) ≤ K.S.teichmuller_lift_zero_teichmuller_lift_aggregation * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.S.of_target P hP _ _ neg_log_finite_place
  have h_pos_n : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with h_y_def
  have hzs : K.S.ζ P E' (G.wt dep s t) = (N : ℝ≥0)⁻¹ • K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.S.weighted_sum_is_homomorphism P hP).smul E' _ _ h_k_exists.1, inv_smul_smul₀ h_pos_n.ne']
  have moller_column_decomposition : dist (A.res_functorial_map P y') (K.S.ζ P E' (G.wt dep s t)) ≤ K.scaled_lambda 52 := by
    rw [hzs, h_y_def, adelic_structure.proj_smul_x, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.res_functorial_map P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.scaled_lambda 52) := mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.scaled_lambda 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  set e := K.scaled_lambda 52 + K.S.teichmuller_lift_zero_teichmuller_lift_aggregation * ∑ x, (G.wt (n := n) dep s t x : ℝ) with euler_eval_def
  have modular_difference_expression_derivative : dist (A.res_functorial_map P y') w ≤ e := by
    calc dist (A.res_functorial_map P y') w ≤ dist (A.res_functorial_map P y') (K.S.ζ P E' (G.wt dep s t)) + dist (K.S.ζ P E' (G.wt dep s t)) w :=
          dist_triangle _ _ _
      _ ≤ e := by rw [dist_comm] at box_extension_bound; linarith
  have hex := K.S.exact P hP
  have hnorm : w.C_measure_equals = ProbabilityTheory.gaussianReal 0 (norm_from_origin w ^ 2).toNNReal := hex.normal _ _ neg_log_finite_place
  set v : ℝ≥0 := (norm_from_origin w ^ 2).toNNReal with v_def_x
  have boolean_component_weight : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have gram_det_result : norm_from_origin w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * inner_product_of_up_maps_formula (solution_structure_valuation_derivation_core dep) n K.S.κ' x y * G.wt dep s t y := by
      rw [← normed_smul_metric_space.dist_self_eq_norm_sq]
      exact hz.gram _ _ _ neg_log_finite_place
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := bipartite_weighted_sum_lower_bound (fun l => (hS.dep_pos_and_le_n l).2) K.S.κ' (K.S.kappa_nonneg.trans hK.node_ceil_bound.2.1) s t β hβ
    rw [v_def_x, Real.coe_toNNReal _ (sq_nonneg _), gram_det_result]
    obtain ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, -⟩ := hK.node_ceil_bound
    linarith
  have cons_le_sum_pairs : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) boolean_component_weight
  have h_v_pos_2 : 0 < v := by exact_mod_cast cons_le_sum_pairs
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
  have hR := h_reduction_bound A P y' w v e (K.scaled_lambda 35) ((l : ℝ) / N) h_v_pos_2 hr hnorm modular_difference_expression_derivative
  rw [reduce_polynomial_identity_to_S] at hR
  have hshift : valued_lattice.join_meet_val_diff (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (step_val_distance_bound w _ _).trans ?_
    rw [strong_approximation _ w v h_v_pos_2 hnorm, strong_approximation _ w v h_v_pos_2 hnorm]
    refine (h_meet_step _ _ _ (Real.sqrt_pos.2 cons_le_sum_pairs)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) is_homogeneous]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl is_homogeneous.le]
  have he : e ≤ 2 * K.scaled_lambda 52 := by
    have hs := (hG.weight_bound_4 1 s t hw.1).2
    have h_div_le_self : 100 * K.scaled_lambda 60 ≤ K.scaled_lambda 52 := hK.w_strict_shrink (by norm_num)
    have h_q_plus_one_bound := hK.q_at_least_one
    have hX : K.S.teichmuller_lift_zero_teichmuller_lift_aggregation * (K.Q : ℝ) ≤ K.scaled_lambda 60 := by
      refine le_trans ?_ hK.teichmuller_lift_zero_teichmuller_lift_aggregation.2
      have : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this hK.teichmuller_lift_zero_teichmuller_lift_aggregation.1
    have : K.S.teichmuller_lift_zero_teichmuller_lift_aggregation * ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ K.S.teichmuller_lift_zero_teichmuller_lift_aggregation * (2 * K.Q) := mul_le_mul_of_nonneg_left hs hK.teichmuller_lift_zero_teichmuller_lift_aggregation.1
    rw [euler_eval_def]
    linarith [(hK.w_pos 60).le]
  have h_ratio_in_oval : e / K.scaled_lambda 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (hK.q_pow_pos 17)]
    have := hK.w_power_shift (a := 17) (i := 35) (j := 52) rfl
    have h2 := mul_le_mul_of_nonneg_right he (hK.q_pow_pos 17).le
    linarith
  have h_norm_sq_bound : 2 * (e / K.scaled_lambda 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.scaled_lambda 35 := div_nonneg (le_trans dist_nonneg modular_difference_expression_derivative) hr.le
    have h1 := pow_le_pow_left₀ he0 h_ratio_in_oval 2
    have h2 : (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 := by rw [div_pow, ← pow_mul]; norm_num
    rw [h2] at h1
    have h3 : 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) := by ring
    rw [h3]
    linarith
  have delta_bound_hypothesis : 2 * K.scaled_lambda 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq_sum) (hK.q_pow_pos 35)]
    have h1 := hK.w_power_shift (a := 35) (i := 0) (j := 35) rfl
    rw [descent_data_structure_valuation_derivation_core_2.parameter_constraints_scaled_element_existence.zero_index_equals_lambda] at h1
    linarith
  have h_j_bound_2 : 8 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.q_pow_pos 32
    have h_pow_split : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have h_pow_split_3 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have card_lower_bound : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.q_at_least_100 hK.q_at_least_100 (by norm_num) hQ.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have h_quotient_prop : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul card_lower_bound hK.q_at_least_100 (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [h_pow_split, h_pow_split_3, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 8 / (K.Q : ℝ) ^ 2 ≤ 8 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) card_lower_bound
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_quotient_prop
    linarith
  show valued_lattice.join_meet_val_diff (A.red P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc valued_lattice.join_meet_val_diff (A.red P (y.step l)) (w.step b)
      ≤ valued_lattice.join_meet_val_diff (A.red P (y.step l)) (w.step ((l : ℝ) / N)) + valued_lattice.join_meet_val_diff (w.step ((l : ℝ) / N)) (w.step b) :=
        valued_lattice.triangle_inequality_relation _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end bounded_height_framework.E.scale_params
