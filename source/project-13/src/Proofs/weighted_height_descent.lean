import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity
import Proofs.conjunction_fourteen_props
import Proofs.graded_index_bound_transference

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice update_with_edge_contributions separates_points_by_algebra_maps indicator_at_offset pair_bounded_nontrivial)
open bounded_height_framework.G (partition_block is_norm_on_R2)

variable {ι : Type} [Finite ι] [DecidableEq ι]

private theorem weighted_sum_lower_bound_main_estimates_and_descent {n : ℕ} {dep : ι → ℕ} (not_indep_x : ∀ l, dep l ≤ n) (κ : ℝ)
    (hκ : 0 ≤ κ) (s t : partition_block dep → ℝ≥0) (β : partition_block dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * inner_product_of_up_maps_formula (is_norm_on_R2 dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * inner_product_of_up_maps_formula (is_norm_on_R2 dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ inner_product_of_up_maps_formula (is_norm_on_R2 dep) n κ x y := by
      unfold inner_product_of_up_maps_formula
      split_ifs <;> positivity
    positivity
  have hj : G.partition_block.snd_2 β < n := G.index_bounded_by_n_transference_main not_indep_x β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * inner_product_of_up_maps_formula (is_norm_on_R2 dep) n κ x y * G.wt dep s t y := by
    intro b u hu select_local_pick_structure
    set x₀ : is_norm_on_R2 dep × Fin n := ((β, b), ⟨G.partition_block.snd_2 β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, select_local_pick_structure]
    have hg : inner_product_of_up_maps_formula (is_norm_on_R2 dep) n κ x₀ x₀ = ((G.partition_block.snd_2 β : ℕ) + 1) * κ := by
      simp [inner_product_of_up_maps_formula, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    have hj1 : (1 : ℝ) ≤ (G.partition_block.snd_2 β : ℕ) + 1 := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.partition_block.snd_2 β : ℕ))]
    calc κ / 4 ≤ (u : ℝ) * (((G.partition_block.snd_2 β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.partition_block.snd_2 β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ hj1
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * inner_product_of_up_maps_formula (is_norm_on_R2 dep) n κ x₀ x₀ * G.wt dep s t x₀ := by
          rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * inner_product_of_up_maps_formula (is_norm_on_R2 dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) *
            inner_product_of_up_maps_formula (is_norm_on_R2 dep) n κ x y * G.wt dep s t y)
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
  intro h_bound_26 _ _ h_intro_42 A n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_meet_step, strong_approximation, h_contradiction, -⟩ := bounded_height_framework.E.step_function_submodule_bounds.conjunction_of_fourteen_props
  obtain ⟨h_dep_3, h_mem_4⟩ := hy
  obtain ⟨zero_le_w_mul_d, total_coeff_degree⟩ := (h_intro_42 K hK).step c y l h_dep_3
  have is_homogeneous := hK.sieve_lambda_positive
  refine ⟨zero_le_w_mul_d, ?_, ?_⟩
  · have lam_ge_hundred : (100 : ℝ) ≤ K.D₀ := by
      have := hK.hundred_times_pow_Q_le_pow_Q (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.U36_one_plus_U_bound.trans hK.low.2.2.1)
    push_cast
    linarith
  refine (h_bound_26 K.S).mono h_mem_4 (by push_cast; nlinarith [hK.lift_mu_nonneg]) fun P hP hPR E hE => ?_
  obtain ⟨hF, hT⟩ := hPR
  have h_k_exists : good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) a.F E ((90 : ℕ) * K.π) := by exact_mod_cast hE
  have hdy := hT E h_k_exists
  have hU : uniform_random_variable (fun ω α => E α ω) := hE.1
  have left_kernel_of_one_minus_eps := (K.S.cont P hP).construct_jacket_instance
  set w := K.S.scaled_y0 (module_element_from_integers K dep z) (G.wt dep s t) P E with h_w_def
  have aeval_homogeneous_scaling_span_integrality_transcendence : K.S.scaled_y0 (module_element_from_integers K dep z) ((N : ℝ≥0) • G.wt dep s t) P E = (N : ℝ≥0) • w :=
    left_kernel_of_one_minus_eps.smul E _ _ _ hU hF
  have h_pos_n : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with h_y_def
  have hd : dist (A.fiber_map_x P y') w ≤ K.scaled_lambda 52 := by
    have hw' : w = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • w) := (inv_smul_smul₀ h_pos_n.ne' w).symm
    rw [h_y_def, masking_structure.proj_smul_x, hw', ← aeval_homogeneous_scaling_span_integrality_transcendence, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          dist (A.fiber_map_x P y) (K.S.scaled_y0 (module_element_from_integers K dep z) ((N : ℝ≥0) • G.wt dep s t) P E)
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.scaled_lambda 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.scaled_lambda 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  have hnorm : w.C_measure_equals = ProbabilityTheory.gaussianReal 0 (norm_from_origin w ^ 2).toNNReal :=
    left_kernel_of_one_minus_eps.normal E _ _ hU hF
  set v : ℝ≥0 := (norm_from_origin w ^ 2).toNNReal with v_def_2
  have boolean_component_weight : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    have gram_det_result : norm_from_origin w ^ 2 =
        ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * inner_product_of_up_maps_formula (is_norm_on_R2 dep) n K.S.κ x y * G.wt dep s t y := by
      rw [← normed_smul_metric_space.dist_self_eq_norm_sq]
      exact left_kernel_of_one_minus_eps.gram E _ _ _ hU hF
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := weighted_sum_lower_bound_main_estimates_and_descent (fun l => (hS.dep_pos_and_le_n l).2) K.S.κ K.S.kappa_nonneg s t β hβ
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
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) is_homogeneous]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl is_homogeneous.le]
  have h_ratio_in_oval : K.scaled_lambda 52 / K.scaled_lambda 35 = 1 / (K.Q : ℝ) ^ 17 := by
    rw [div_eq_div_iff hr.ne' (hK.q_pow_pos 17).ne',
      ← hK.pow_Q_shift (a := 17) (i := 35) (j := 52) rfl]
    ring
  have h_norm_sq_bound_2 : 2 * (K.scaled_lambda 52 / K.scaled_lambda 35) ^ 2 = 2 / (K.Q : ℝ) ^ 34 := by
    rw [h_ratio_in_oval, div_pow, one_pow, ← pow_mul]
    ring
  have delta_bound_hypothesis : 2 * K.scaled_lambda 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq_sum) (hK.q_pow_pos 35)]
    have h1 := hK.pow_Q_shift (a := 35) (i := 0) (j := 35) rfl
    rw [growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda] at h1
    linarith
  have h_j_bound_2 : 2 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.q_pow_pos 32
    have h_pow_split : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have h_pow_split_2 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have card_lower_bound_2 : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.q_at_least_100 hK.q_at_least_100 (by norm_num) hK.Q_pos.le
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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system

private theorem distance_join_sup_subadditivity {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    valued_lattice.join_meet_val_diff (a ⊔ a') (b ⊔ b') ≤ valued_lattice.join_meet_val_diff a b + valued_lattice.join_meet_val_diff a' b' := by
  have right := valued_lattice.dist_sup_le_dist a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [valued_lattice.triangle_inequality_relation (a ⊔ a') (b ⊔ a') (b ⊔ b'), valued_lattice.dist_sup_le_dist a b a']

private theorem distance_meet_subadditivity {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    valued_lattice.join_meet_val_diff (a ⊓ a') (b ⊓ b') ≤ valued_lattice.join_meet_val_diff a b + valued_lattice.join_meet_val_diff a' b' := by
  have right := valued_lattice.dist_inf_le_dist a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [valued_lattice.triangle_inequality_relation (a ⊓ a') (b ⊓ a') (b ⊓ b'), valued_lattice.dist_inf_le_dist a b a']

private theorem scaled_x_le_mu_bound {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_bounds_structure) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have h_sum_bound_12 : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.D0_pos
  have hq := hK.q_pow_pos 60
  have h_sub_ne_zero := hK.hundred_times_pow_Q_le_pow_Q (i := 9) (j := 20) (by norm_num)
  have quad_form_nonneg := (hK.q_pow_pos 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.pow_Q20_D0_le_eta_mu
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.lift_mu_nonneg
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have eval_rename_sum_inr_eq_aeval_map : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have bounded_rational_projection_from_linear_map : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right eval_rename_sum_inr_eq_aeval_map hq.le).trans e2

theorem trivial_proposition_instance_main_estimates_and_descent : implication_chain_e_sieve_bilinear_intersection_axioms := by
  intro embedding_bounds_implies_sieve_2 A n ι _ _ K dep τ a hK _ T T' U U' ϱ bound_3 c c' hT
  have density_zero_filter := embedding_bounds_implies_sieve_2 K.S
  obtain ⟨formal_deriv_coeff, formal_derivative_coeffwise, image_in_domain⟩ := hT
  have hD := hK.D0_pos
  have hμ := hK.lift_mu_nonneg
  refine ⟨fun h_kernel_cond hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨formal_deriv_coeff, formal_derivative_coeffwise.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      density_zero_filter.mono image_in_domain (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans h_kernel_cond⟩
  obtain ⟨h_decompose, growth_condition, h_decomp⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, box_sup_bound⟩ := K.S.f_is_additive.box.sup T T' formal_deriv_coeff h_decompose
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.q_pow_pos 60
    positivity
  have hX : 4 - A.degree_2 T - A.degree_2 T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have h_factorization_4 := scaled_x_le_mu_bound hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.degree_2 T - A.degree_2 T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have h_density_filter_2 := density_zero_filter.and (density_zero_filter.and image_in_domain h_decomp) (density_zero_filter.ae_bound_2 bsup hsum hε)
  have h_density_filter := density_zero_filter.and (density_zero_filter.and image_in_domain h_decomp) (density_zero_filter.ae_bound_2 box_sup_bound hsum hε)
  refine ⟨⟨masking_structure.vanishing_sup formal_deriv_coeff h_decompose, ?_, density_zero_filter.mono h_density_filter_2 count fun P _ hP E hE => ?_⟩,
    ⟨masking_structure.vanishing_inter formal_deriv_coeff h_decompose, ?_, density_zero_filter.mono h_density_filter count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [distance_join_sup_subadditivity (A.subgroup_map P T) (A.subgroup_map P T') (U P E) (U' P E),
      valued_lattice.triangle_inequality_relation (A.subgroup_map P (T ⊔ T')) (A.subgroup_map P T ⊔ A.subgroup_map P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [distance_meet_subadditivity (A.subgroup_map P T) (A.subgroup_map P T') (U P E) (U' P E),
      valued_lattice.triangle_inequality_relation (A.subgroup_map P (T ⊓ T')) (A.subgroup_map P T ⊓ A.subgroup_map P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice pair_bounded_nontrivial)
open bounded_height_framework.G (partition_block is_norm_on_R2)

variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem bounded_height_estimate (hR : witt_relation_holds_for_all) (hF : scaled_phase_map_valuation_shift) {a : main_data_structure_sieve_bilinear_intersection_axioms_3 K dep τ} (hK : K.parameter_bounds_structure)
    (V : a.bounded_family_structure) {g : exists_renaming_subgroup} {z : ι → K.C → ℤ} {s t : partition_block dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : twisted_all_steps_in_complement (transformed_process g a.F) (canonical_choice (lift_z_with_pair K dep z) a.F) K.π) :
    K.circuit_decomposition_def a.F (module_element_from_integers K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.scaled_lambda 52)
      90 1 := by
  obtain ⟨h₀, -, -, pullback_pos_def_instance, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at pullback_pos_def_instance
  have h_y_bound : twisted_all_steps_in_complement (transformed_process g a.F) (canonical_choice (lift_z_with_pair K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.prodLift_x (is_norm_on_R2 dep))).carry a.F (lift_z_with_pair K dep z) (module_element_from_integers K dep z) g
    (G.wt dep s t) (V.x s t) (K.scaled_lambda 60) 99 1 1 a.indexed_family_indep.1 h_y_bound pullback_pos_def_instance (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (module_element_from_integers K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.w_antitone (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂

private theorem step_descent_estimate (hS : approximation_step_property_sieve_bilinear_intersection_axioms) {a : main_data_structure_sieve_bilinear_intersection_axioms_3 K dep τ} (hK : K.parameter_bounds_structure)
    (h_intro_48 : monomial_kind K dep τ) (V : a.bounded_family_structure) {g : exists_renaming_subgroup} {z : ι → K.C → ℤ} {s t : partition_block dep → ℝ≥0} (l : ℤ)
    (hw : pair_bounded_nontrivial s t)
    (h : K.circuit_decomposition_def a.F (module_element_from_integers K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.scaled_lambda 52) 90 1) :
    a.growth_bounds_and_global_properties (A.act_on_subgroup g ((V.x s t).step l)) (construct_submodule_family K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK h_intro_48 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem five_hypothesis_implication_chain_main : implication_chain_g_sieve_bilinear_intersection_axioms := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK h_intro_48 V
  have indicator_weighted_sum_circuit_complexity_encoding : ∀ (g : exists_renaming_subgroup) z s t (l : ℤ), pair_bounded_nontrivial s t →
      twisted_all_steps_in_complement (transformed_process g a.F) (canonical_choice (lift_z_with_pair K dep z) a.F) K.π →
      a.growth_bounds_and_global_properties (A.act_on_subgroup g ((V.x s t).step l)) (construct_submodule_family K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.growth_bounds_and_global_properties (A.act_on_subgroup g ((V.x s t).step l)) (construct_submodule_family K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := bounded_height_estimate hR hF hK V hw.1 hoff
    refine ⟨step_descent_estimate hS hK h_intro_48 V l hw hrp, fun hle => step_descent_estimate hS hK h_intro_48 V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.valid_encoding_structure_conditional_midpoint_protocol x → coefficient_growth_bound_sieve_bilinear_intersection_axioms K a.q a.algebraic_structure_data_centralizer_adjoin_approximation 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨indicator_weighted_sum_circuit_complexity_encoding, fun x hx => ⟨(indicator_weighted_sum_circuit_complexity_encoding (a.mv x.y) x.y x.s x.t _ hx.2 (a.twisted_step_bound x.y (hadm x hx))).1,
    ?_⟩⟩
  have hrp := bounded_height_estimate hR hF hK V hx.2.1 (a.twisted_step_bound x.y (hadm x hx))
  have h_ball_bound := V.shift_join x.s x.t x.β
  have hb : |((V.tag_of x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.scaled_lambda 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [h_ball_bound.1, h_ball_bound.2]
  have h₁ := hS a hK h_intro_48 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.scaled_lambda 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.w_def_as_lam_over_Q_pow]
    field_simp [hK.sieve_lambda_positive.ne', (hK.q_pow_pos 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.q_pow_pos 4) (hK.pow_Q_monotone (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.scaled_lambda 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK h_intro_48 _ (V.val x) _ (V.setoid_ker_on_subset x) _ _ _ _ h₁).1 hle le_rfl

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

namespace evaluation_bound_holds

theorem lattice_width_bound (A : masking_structure) (T : A.M.Sub Unit) : norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean ≤ 1 := by
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.top_val
  have h₁ := step_function_structure_entropy_decomposition_determinant.projective_height_bound hm (step_function_structure_entropy_decomposition_determinant.ite_one_zero T)
  have h₂ : norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero T) ^ 2 ≤ 1 := (step_function_structure_entropy_decomposition_determinant.norm_sq_of_L_eq_val T).trans_le ((step_function_structure_entropy_decomposition_determinant.val_le_top T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (norm_nonneg_normed_cone_structure_2 _)).1 h₂)

theorem condition_one_implies_condition_two {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : main_data_structure_sieve_bilinear_intersection_axioms_3 K dep τ) {z : ι → K.C → ℤ} (hz : a.good_sequence_properties z) :
    coefficient_growth_bound_sieve_bilinear_intersection_axioms K a.q a.algebraic_structure_data_centralizer_adjoin_approximation 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end evaluation_bound_holds

open evaluation_bound_holds

theorem prop_implication_chain_n_theorem : implication_chain_n_sieve_bilinear_intersection_axioms := by
  intro prop_chain_e_2 key_implies_structure_holds prop_e_bilinear chain_k A n ι _ _ K dep τ a hK hS V z x hz hx log_height_upper_bound_height_bounds_and_monotonicity
  have f_is_additive := key_implies_structure_holds K hK
  have regular_p_divisibility_factorization := prop_chain_e_2 K.S a.F
  obtain ⟨h_intro_32, total_coeff_degree, h_total_coeff⟩ := chain_k a hK hS V x hx log_height_upper_bound_height_bounds_and_monotonicity
  have approx_condition_d : K.approx_condition_D (((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero (x.eval V.val)) :=
    (f_is_additive.ind 1 _ 0 h_intro_32 total_coeff_degree hK.rho_ge_one (f_is_additive.mono 0 1 0 f_is_additive.zero zero_le_one)).1
  have alg_hom_result := f_is_additive.mv (a.mv z)⁻¹ _ approx_condition_d.1
  have hmid := alg_hom_result.2.2.2.2 approx_condition_d
  have hinv := ((prop_e_bilinear K).2 dep z 0).2.2.1
  have h_normal_form := ((prop_e_bilinear K).2 dep (-z) 0).2.2.2.1.1
  have uniform_independent_approx : K.S.symmetric_fixed_point_exists a.F (((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    regular_p_divisibility_factorization.mono _ _ _ _ _ _ _ (h_total_coeff 1) le_rfl (by linarith [hK.normalized_squared_norm.1])
      (mul_le_mul_of_nonneg_right (hK.pow_Q_monotone (by norm_num)) hK.lift_mu_nonneg)
  have h_approx_cond_2 := regular_p_divisibility_factorization.move (lift_z_with_pair K dep z) (lift_z_with_pair K dep (-z)) (a.mv z) _ _ _ _ _ a.indexed_family_indep.1
    (a.twisted_step_bound z (condition_one_implies_condition_two a hz)) h_normal_form hinv uniform_independent_approx
  have htop := a.top _ _ hmid (by positivity) h_approx_cond_2
  have hvol : (A.prime_subgroup a.q).atom_2 (a.mv z • a.Λ) = 0 := (A.degree_scalar_mult a.q (a.mv z) a.Λ).1.trans a.atom_2
  have h₃ := K.S.f_is_additive.twist.ind a.q (a.mv z • a.Λ) (x.eval V.val) ((1 : ℕ) : ℝ≥0) hvol
  have h₁ := (K.S.f_is_additive.twist.inv a.q (a.mv z) a.Λ).2 _ hmid.1
  rw [smul_inv_smul, h₃] at h₁
  have hΨ : a.relation_val z (x.eval V.val) =
      -A.dual_weighted_def a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero (x.eval V.val)) := by
    rw [← h₁]
    simp [main_data_structure_sieve_bilinear_intersection_axioms_3.relation_val]
  have hn : norm_from_origin ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero (x.eval V.val)).shift_by_neg_mean ≤ 1 := by
    rw [alg_hom_result.2.1, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_smul_normed_cone_structure]
    simpa using lattice_width_bound A (x.eval V.val)
  have left_kernel_of_one_minus_eps := hK.j_positive
  have e₁ : K.scaled_lambda 10 * K.J * norm_from_origin ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero (x.eval V.val)).shift_by_neg_mean ≤
      K.scaled_lambda 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.w_pos 10).le left_kernel_of_one_minus_eps.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.scaled_lambda 4 * K.J := by
    have := hK.q_pow_pos 15
    have := hK.q_pow_pos 4
    simp only [growth_data_sorting_network_permutation_bounds.scaled_lambda, growth_data_sorting_network_permutation_bounds.lam, Nat.cast_one]
    field_simp
  have e₃ : K.scaled_lambda 10 + K.scaled_lambda 4 + K.scaled_lambda 40 ≤ K.scaled_lambda 2 := by
    linarith [hK.w_antitone (i := 3) (j := 10) (by norm_num), hK.w_antitone (i := 3) (j := 4) (by norm_num),
      hK.w_antitone (i := 3) (j := 40) (by norm_num), hK.w_strict_shrink (i := 2) (j := 3) (by norm_num),
      hK.w_pos 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ left_kernel_of_one_minus_eps.le
  rw [hΨ]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
