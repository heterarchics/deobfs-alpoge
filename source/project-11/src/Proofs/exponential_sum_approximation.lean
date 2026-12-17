import Proofs.bilinear_form_bounds
import Proofs.step_function_degree_bounds
import Proofs.triangular_modular_transform
import Proofs.graded_module_morphism
import Proofs.combined_hypotheses_main

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

private theorem exponential_sum_expansion {ι : Type} {dep : ι → ℕ} {N q : ℕ}
    (hq : IsUnit (q : ZMod N)) (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (z : ι → ℤ) (E : is_norm_on_R2 dep → product_finite_type → ZMod N) :
    modular_transform q algebraic_structure_data_centralizer_adjoin_approximation z E = fun α ω =>
      ((if α.2 then hq.unit ^ algebraic_structure_data_centralizer_adjoin_approximation (G.partition_block.fst_2 α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
        G.graded_piece_linear_map (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [modular_transform, G.graded_piece_linear_map, G.step_update]

private theorem step_metric_bound {L : Type*} [valued_complete_lattice L] (w : step_function_structure_entropy_decomposition_determinant L) (x x' : ℝ) :
    valued_lattice.join_meet_val_diff (w.step x) (w.step x') ≤ |valued_lattice.val (w.step x) - valued_lattice.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [valued_lattice.dist_comm_modular_lattice_metric_2, valued_lattice.dist_eq_rank_sub (w.anti h)]
    exact le_abs_self _
  · rw [valued_lattice.dist_eq_rank_sub (w.anti h), abs_sub_comm]
    exact le_abs_self _

private theorem rational_power_inequality (Q : ℝ) (hQ : 100 ≤ Q) :
    8 / Q ^ 34 + 4 / Q ^ 35 ≤ 1 / Q ^ 32 := by
  have h0 : 0 < Q := by linarith
  have h_quotient_prop : 8 * Q + 4 ≤ Q ^ 3 := by nlinarith [mul_le_mul hQ hQ (by norm_num) h0.le]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  calc (8 * Q ^ 35 + Q ^ 34 * 4) * Q ^ 32 = (8 * Q + 4) * Q ^ 66 := by ring
    _ ≤ Q ^ 3 * Q ^ 66 := by gcongr
    _ = 1 * (Q ^ 34 * Q ^ 35) := by ring

namespace construction_data_diophantine_approximation_construction
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : construction_data_diophantine_approximation_construction K dep τ)

private theorem weighted_sum_lower_bound_step_approximation_galois (hs : valid_dependency_structure K dep τ) {κ : ℝ} (hκ : 0 ≤ κ)
    {s t : partition_block dep → ℝ≥0} (hw : nontrivial_scaling s t) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * inner_product_of_up_maps_formula (is_norm_on_R2 dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * inner_product_of_up_maps_formula (is_norm_on_R2 dep) n κ x y * G.wt dep s t y :=
    fun x y => by
      have : 0 ≤ inner_product_of_up_maps_formula (is_norm_on_R2 dep) n κ x y := by unfold inner_product_of_up_maps_formula; split_ifs <;> positivity
      positivity
  obtain ⟨β, hβ⟩ := hw.2
  have hj := G.index_bounded_by_n_transference_main (fun l => (hs.dep_pos_le_n l).2) β
  obtain ⟨x₀, hx₀, hg⟩ : ∃ x₀ : is_norm_on_R2 dep × Fin n, 1 / 2 ≤ G.wt (n := n) dep s t x₀ ∧
      κ ≤ inner_product_of_up_maps_formula (is_norm_on_R2 dep) n κ x₀ x₀ := by
    have hg : ∀ b, κ ≤ inner_product_of_up_maps_formula (is_norm_on_R2 dep) n κ ((β, b), ⟨_, hj⟩) ((β, b), ⟨_, hj⟩) := fun b => by
      simp [inner_product_of_up_maps_formula]; nlinarith
    rcases hβ with hβ | hβ
    exacts [⟨((β, false), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩,
      ⟨((β, true), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩]
  have hdiag := (Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ x₀)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, _) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
      (Finset.mem_univ x₀))
  have hx : (1 / 2 : ℝ) ≤ G.wt (n := n) dep s t x₀ := by exact_mod_cast hx₀
  nlinarith [mul_le_mul hx hx (by norm_num) (by linarith)]

theorem major_step_approximation (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (N c : ℕ) (z : ι → ℤ)
    (s t : partition_block dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b δ : ℝ) (hN : 0 < N) (hw : nontrivial_scaling s t)
    (hy : K.representative_condition (G.step_update dep z a.frame) ((N : ℝ≥0) • G.wt dep s t) y (N * K.decaying_lambda 52) 90 c)
    (hl : |(l : ℝ) / N - b| ≤ δ) :
    a.bounded_approximation_property_step_approximation_galois (y.step l) (a.build_step_family z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.lam_constant)
      (c + 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := main_hypothesis_holds_multivariate_polynomial_homogeneous_3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_meet_step, strong_approximation, -, h_reduction_bound⟩ := gaussian_prime_sum_bounds.combined_hypotheses_conjunction_implies_main
  obtain ⟨h_dep_2, B, hB, hT⟩ := hy
  obtain ⟨zero_le_w_mul_d, total_coeff_degree⟩ := h_dep_2.succ_construction h l
  have is_homogeneous_2 := h.lam_constant_positive
  refine ⟨zero_le_w_mul_d, ?_, insert a.q B, ?_, fun P hP theta_in_nonunits => ?_⟩
  · have lam_ge_hundred : (100 : ℝ) ≤ K.D₀ := by
      have := h.Q_pow_gap_exceeds_100 (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (h.U36_one_plus_U_bound.trans h.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [h.mu_at_least_one_constant_q_pow_bounds]
  rw [Finset.mem_insert, not_or] at theta_in_nonunits
  refine ⟨theta_in_nonunits.1, fun E hE => ?_⟩
  set E' : is_norm_on_R2 dep → product_finite_type → ZMod ((P : ℕ) ^ n) :=
    fun α ω => G.graded_piece_linear_map (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α
  have h_k_exists : approximation_by_modular_encoding ((P : ℕ) ^ n) (G.step_update dep z a.frame) E' (90 * K.π) :=
    hH _ a.frame E _ (G.step_update dep z a.frame) (G.graded_piece_linear_map fun l => (z l : ZMod ((P : ℕ) ^ n))) hE
      (G.surjective_morphism _) fun ω => by
        funext ⟨β, b⟩
        cases b <;> simp [G.graded_piece_linear_map, G.step_update]
  have hdy :
      dist (A.res_functorial_map P y) (K.level.construct_jacket_instance P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.decaying_lambda 52 :=
    hT P hP theta_in_nonunits.2 E' (by exact_mod_cast h_k_exists)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun e => theta_in_nonunits.1 (Subtype.ext e.symm)
  have neg_log_finite_place : uniform_random_variable fun ω α => modular_transform (a.q : ℕ) a.index_to_nat z E α ω :=
    preserves_independence_diophantine_approximation_construction _ z E hq hE.1
  have hunit : K.level.construct_jacket_instance P (modular_transform (a.q : ℕ) a.index_to_nat z E) (G.wt dep s t) =
      K.level.construct_jacket_instance P E' (G.wt dep s t) := by
    rw [exponential_sum_expansion hq]
    exact K.level.prime_factor_prop P hP E' _ _ h_k_exists.1
  set w := K.level.greedy_basis_prop P (modular_transform (a.q : ℕ) a.index_to_nat z E) (G.wt dep s t)
  have box_extension_bound : dist w (K.level.construct_jacket_instance P E' (G.wt dep s t)) ≤
      K.level.expr_c_sqrt_scale_product * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.level.prime_factor_property P hP _ _ neg_log_finite_place
  have valuation_bound_submodule_2 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h_pos_n : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with h_y_def
  have hzs : K.level.construct_jacket_instance P E' (G.wt dep s t) =
      (N : ℝ≥0)⁻¹ • K.level.construct_jacket_instance P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.level.minkowski_axiom P hP).smul E' _ _ h_k_exists.1, inv_smul_smul₀ h_pos_n.ne']
  have moller_column_decomposition : dist (A.res_functorial_map P y') (K.level.construct_jacket_instance P E' (G.wt dep s t)) ≤ K.decaying_lambda 52 := by
    rw [hzs, h_y_def, adelic_structure.proj_smul_x, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.res_functorial_map P y) (K.level.construct_jacket_instance P E' ((N : ℝ≥0) • G.wt dep s
        t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.decaying_lambda 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.decaying_lambda 52 := by push_cast; field_simp
  set e := K.decaying_lambda 52 + K.level.expr_c_sqrt_scale_product * ∑ x, (G.wt (n := n) dep s t x : ℝ) with euler_eval_def
  have modular_difference_expression_derivative : dist (A.res_functorial_map P y') w ≤ e := by
    linarith [dist_triangle (A.res_functorial_map P y') (K.level.construct_jacket_instance P E' (G.wt dep s t)) w, dist_comm w
      (K.level.construct_jacket_instance P E' (G.wt dep s t))]
  have hex := K.level.isExact P hP
  have hnorm : w.C_measure_equals = ProbabilityTheory.gaussianReal 0 (norm_from_origin w ^ 2).toNNReal :=
    hex.normal _ _ neg_log_finite_place
  set v : ℝ≥0 := (norm_from_origin w ^ 2).toNNReal with v_def_x
  obtain ⟨hκ₁, hκ₂, -⟩ := h.sqrt_three_tau_power_plus_tau_h
  have boolean_component_weight : K.lam_constant ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have gram_det_result : norm_from_origin w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) *
        inner_product_of_up_maps_formula (is_norm_on_R2 dep) n K.level.κ' x y * G.wt dep s t y := by
      rw [← normed_smul_metric_space.inner_self_eq_norm_sq_normed_cone_structure_2]
      exact hz.gram _ _ _ neg_log_finite_place
    rw [v_def_x, Real.coe_toNNReal _ (sq_nonneg _), gram_det_result]
    linarith [weighted_sum_lower_bound_step_approximation_galois hs (K.level.kappa_nonneg.trans hκ₂) hw]
  have cons_le_sum_pairs : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) boolean_component_weight
  have h_v_pos : 0 < v := by exact_mod_cast cons_le_sum_pairs
  have hsq : K.lam_constant / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul cons_le_sum_pairs.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  have hsq_sum : K.lam_constant / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rwa [mul_comm (2 * Real.pi), Real.sqrt_mul cons_le_sum_pairs.le]
  have reduce_polynomial_identity_to_S : y'.step ((l : ℝ) / N) = y.step l := by
    rw [h_y_def, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (inv_ne_zero h_pos_n.ne')]
    congr 1
    push_cast
    field_simp
  have hr := h.pos_constant_q_pow_bounds_2 35
  have hR := h_reduction_bound A P y' w v e (K.decaying_lambda 35) ((l : ℝ) / N) h_v_pos hr hnorm modular_difference_expression_derivative
  rw [reduce_polynomial_identity_to_S] at hR
  have hshift : valued_lattice.join_meet_val_diff (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * δ / K.lam_constant := by
    refine (step_metric_bound w _ _).trans ?_
    rw [strong_approximation _ w v h_v_pos hnorm, strong_approximation _ w v h_v_pos hnorm]
    refine (h_meet_step _ _ _ (Real.sqrt_pos.2 cons_le_sum_pairs)).trans ?_
    have hδ : 0 ≤ δ := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) is_homogeneous_2]
    nlinarith [mul_le_mul_of_nonneg_left hsq hδ, mul_le_mul_of_nonneg_right hl is_homogeneous_2.le]
  have he : e ≤ 2 * K.decaying_lambda 52 := by
    have top_val_eq := (level_count_and_weight_sum_bound h hs 1 s t hw.1).2
    have h_div_le_self : 100 * K.decaying_lambda 60 ≤ K.decaying_lambda 52 := h.gap_exceeds_100 (by norm_num)
    have hX : K.level.expr_c_sqrt_scale_product * (K.Q : ℝ) ≤ K.decaying_lambda 60 :=
      le_trans (mul_le_mul_of_nonneg_left (by nlinarith [h.Q_lower_bound_1]) h.sqrt_scale_product.1) h.sqrt_scale_product.2
    have := mul_le_mul_of_nonneg_left top_val_eq h.sqrt_scale_product.1
    rw [euler_eval_def]
    linarith [(h.pos_constant_q_pow_bounds_2 60).le]
  have h_ratio_in_oval : e / K.decaying_lambda 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (h.Q_pow_positive 17)]
    have := h.Q_pow_mul_cancel (a := 17) (i := 35) (j := 52) rfl
    linarith [mul_le_mul_of_nonneg_right he (h.Q_pow_positive 17).le]
  have h_norm_sq_bound_2 : 2 * (e / K.decaying_lambda 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.decaying_lambda 35 := div_nonneg (dist_nonneg.trans modular_difference_expression_derivative) hr.le
    have h1 := pow_le_pow_left₀ he0 h_ratio_in_oval 2
    rw [show (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 by rw [div_pow, ← pow_mul]; norm_num]
      at h1
    rw [show 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) by ring]
    linarith
  have delta_bound_hypothesis : 2 * K.decaying_lambda 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq_sum) (h.Q_pow_positive 35)]
    have := h.Q_pow_mul_cancel (a := 35) (i := 0) (j := 35) rfl
    rw [parameter_data_structure.sequence_at_zero] at this
    linarith
  have h_j_bound_2 := rational_power_inequality (K.Q : ℝ) h.Q_lower_bound_100
  calc valued_lattice.join_meet_val_diff (A.red P (y.step l)) (w.step b)
      ≤ valued_lattice.join_meet_val_diff (A.red P (y.step l)) (w.step ((l : ℝ) / N)) +
          valued_lattice.join_meet_val_diff (w.step ((l : ℝ) / N)) (w.step b) := valued_lattice.triangle_inequality_relation _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.lam_constant := by linarith

end construction_data_diophantine_approximation_construction

end multivariate_polynomial_homogeneous.scale_params
