import Proofs.diophantine_approx_lattice
import Proofs.triangular_modular_transform
import Proofs.diophantine_tower_projection
import Proofs.normed_cone_structure_laws
import Proofs.step_indicator_integral
import Proofs.submodule_vanishing_filter
import Proofs.admissible_group_action
import Proofs.orthogonal_pair_projection
import Proofs.step_function_structure
import Proofs.shift_measure_integrability

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

private theorem fixed_submodule_action_preserves_generator {F' : Type} [Field F'] (B : admissible_structure_entropy_decomposition_determinant F') (g : exists_renaming_subgroup)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.map_scalar_mult g (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) = step_function_structure_entropy_decomposition_determinant.ite_one_zero S := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun c => ?_)
  rw [admissible_structure_entropy_decomposition_determinant.admissible_smul_step_commutes, step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]
  split_ifs
  · simp
  · exact hS
  · simp

private theorem real_power_inequality_q_ge_two {q w : ℝ} (hq : 2 ≤ q) (hw : w ≤ q) :
    w * (1 / q ^ 32 + 1 / q ^ 60) ≤ (1 / q ^ 15) ^ 2 := by
  have hq₀ : 0 < q := by linarith
  have h₁ : 1 / q ^ 60 ≤ 1 / q ^ 32 :=
    one_div_pow_le_one_div_pow_of_le (by linarith) (by norm_num)
  have h₂ : q * (2 / q ^ 32) = 2 / q ^ 31 := by field_simp
  have h₃ : (1 / q ^ 15) ^ 2 = q / q ^ 31 := by field_simp
  calc w * (1 / q ^ 32 + 1 / q ^ 60) ≤ q * (2 / q ^ 32) :=
        mul_le_mul hw (by linarith [show 2 / q ^ 32 = 1 / q ^ 32 + 1 / q ^ 32 by ring])
          (by positivity) hq₀.le
    _ ≤ (1 / q ^ 15) ^ 2 := by
        rw [h₂, h₃]
        gcongr

private theorem add_op_commutes_with_projection {L : Type*} [valued_complete_lattice L] (u v : step_function_structure_entropy_decomposition_determinant L) :
    u.shift_by_neg_mean ⊞₂ v.shift_by_neg_mean = (u ⊞₂ v).shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_join_commute,
    normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

private theorem norm_bound_scaled_submodule {A : adelic_structure} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    norm_from_origin (y ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean ≤ norm_from_origin y.shift_by_neg_mean + k := by
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.mass
  have h₁ : norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero T) ≤ 1 := by
    have h₂ := (step_function_structure_entropy_decomposition_determinant.val_le_top T).trans_eq hm
    rw [← step_function_structure_entropy_decomposition_determinant.norm_sq_of_L_eq_val] at h₂
    nlinarith [norm_nonneg_normed_cone_structure_2 (step_function_structure_entropy_decomposition_determinant.ite_one_zero T)]
  have h₃ := (step_function_structure_entropy_decomposition_determinant.proj_norm_le_norm_orthogonal_pair_lattice_steps_2 hm (step_function_structure_entropy_decomposition_determinant.ite_one_zero T)).trans h₁
  rw [← add_op_commutes_with_projection, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps]
  have h₄ : norm_from_origin (y.shift_by_neg_mean ⊞₂ (k : ℝ≥0) • (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean) ≤
      norm_from_origin y.shift_by_neg_mean + norm_from_origin ((k : ℝ≥0) • (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean) := by
    simpa [normed_smul_metric_space.norm_from_origin] using normed_smul_metric_space.shift_isometry y.shift_by_neg_mean ((k : ℝ≥0) • (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean) 0 0
  rw [norm_smul_normed_cone_structure, NNReal.coe_natCast] at h₄
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

namespace construction_data_diophantine_approximation_construction.representation_data_step_approximation_galois
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : construction_data_diophantine_approximation_construction K dep τ}
  (V : a.representation_data_step_approximation_galois)

private theorem key_polynomial_inequality_prime_approximation_evaluation (h : K.parameter_constraints_decaying_lambda_parameters) (k iterate_99 ny : ℝ) (hk₁ : K.decaying_lambda 4 ≤ k)
    (hk₂ : k ≤ 2 * K.decaying_lambda 4) (hnx : iterate_99 ≤ K.Q * K.lam_constant) (hny : ny ≤ iterate_99 + k) :
    K.decaying_lambda 10 * ny +
        (K.Q : ℝ) ^ 11 * K.lam_constant * (K.decaying_lambda 60 + k / (K.Q : ℝ) ^ 15 + K.level.beta_real_definition)
            +
        K.decaying_lambda 40 + 2 * K.decaying_lambda 9 * K.lam_constant + k ^ 2 / 2 +
        K.decaying_lambda 10 * (2 * iterate_99 + k) + 1 / (K.Q : ℝ) ^ 60 ≤
      k * K.decaying_lambda 3 := by
  have h_pos_zero_two := h.lam_constant_positive
  have hk₀ : 0 ≤ k := (h.pos_constant_q_pow_bounds_2 4).le.trans hk₁
  have e₁ : (K.Q : ℝ) ^ 11 * K.decaying_lambda 60 = K.decaying_lambda 49 := h.Q_pow_mul_cancel rfl
  have e₂ : (K.Q : ℝ) ^ 11 * K.decaying_lambda 19 = K.decaying_lambda 8 := h.Q_pow_mul_cancel rfl
  have e₃ : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.decaying_lambda 19 := by
    rw [div_le_iff₀ (h.Q_pow_positive 15)]
    have : (K.Q : ℝ) ^ 15 * K.decaying_lambda 19 = K.decaying_lambda 4 := h.Q_pow_mul_cancel rfl
    linarith
  have e₄ : K.lam_constant * K.level.beta_real_definition ≤ K.decaying_lambda 60 := by
    rw [parameter_data_structure.sequence_formula, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left h.trace.1 h_pos_zero_two.le
  have f₁ := mul_le_mul_of_nonneg_left e₃ (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lam_constant)
  have f₂ := mul_le_mul_of_nonneg_left e₄ (h.Q_pow_positive 11).le
  have f₃ : (K.Q : ℝ) ^ 11 * K.lam_constant * (2 * K.decaying_lambda 19) =
      2 * K.lam_constant * K.decaying_lambda 8 := by
    rw [← e₂]; ring
  have f₄ : (K.Q : ℝ) ^ 11 * K.lam_constant * (K.decaying_lambda 60 + k / (K.Q : ℝ) ^ 15 +
      K.level.beta_real_definition) =
      K.lam_constant * ((K.Q : ℝ) ^ 11 * K.decaying_lambda 60) +
        (K.Q : ℝ) ^ 11 * K.lam_constant * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lam_constant * K.level.beta_real_definition) := by ring
  have h_reduced_eq_holds := (h.pos_constant_q_pow_bounds_2 10).le
  have a₁ := mul_le_mul_of_nonneg_left hny h_reduced_eq_holds
  have a₂ := mul_le_mul_of_nonneg_left hnx h_reduced_eq_holds
  have a₃ : K.decaying_lambda 10 * (K.Q * K.lam_constant) = K.decaying_lambda 9 * K.lam_constant := by
    rw [← h.Q_mul_succ_constant_q_pow_bounds 9]; ring
  have a₄ := mul_le_mul_of_nonneg_left hk₂ hk₀
  have b₁ : 1 / (K.Q : ℝ) ^ 60 ≤ K.decaying_lambda 60 := by
    rw [parameter_data_structure.sequence_formula]; gcongr; exact h.lam_constant_at_least_one
  have c₁ := mul_le_mul_of_nonneg_left (h.gap_exceeds_100 (show 3 < 4 by norm_num)) hk₀
  have c₂ := mul_le_mul_of_nonneg_left (h.gap_exceeds_100 (show 3 < 10 by norm_num)) hk₀
  have c₃ := mul_le_mul_of_nonneg_left (h.gap_exceeds_100 (by norm_num : 8 < 9)) h_pos_zero_two.le
  have c₄ := mul_le_mul_of_nonneg_left (h.gap_exceeds_100 (by norm_num : 7 < 8)) h_pos_zero_two.le
  have h_witness_17 := mul_le_mul_of_nonneg_left (h.gap_exceeds_100 (by norm_num : 7 < 49)) h_pos_zero_two.le
  have c₆ := h.gap_exceeds_100 (show 7 < 40 by norm_num)
  have c7_nonneg := h.gap_exceeds_100 (show 7 < 49 by norm_num)
  have h_gap_exceeds := h.gap_exceeds_100 (show 7 < 60 by norm_num)
  have h_c_2 : K.decaying_lambda 7 ≤ K.lam_constant * K.decaying_lambda 7 :=
    le_mul_of_one_le_left (h.pos_constant_q_pow_bounds_2 7).le h.lam_constant_at_least_one
  have p₁ : K.decaying_lambda 4 * K.decaying_lambda 3 = K.decaying_lambda 7 * K.lam_constant :=
    K.sequence_multiplicative_property 4 3
  have p₂ := mul_le_mul_of_nonneg_right hk₁ (h.pos_constant_q_pow_bounds_2 3).le
  have lam_times_minkowski_nonneg : 0 ≤ K.lam_constant * K.decaying_lambda 7 := mul_nonneg h_pos_zero_two.le (h.pos_constant_q_pow_bounds_2 7).le
  rw [f₄, e₁]
  linarith

theorem eval_of_support_subset (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (x : boolean_formula (G.step_data_module_map_teichmuller dep (ι → ℤ)))
    (hx : x.holds_free_lattice_evaluation a.valid_pair_condition_step_approximation_galois) (hw : expression_node_count x ≤ K.Q) :
    A.sub_module_closure_inductive (x.eval V.sub_from) ∧ -d.deg (x.eval V.sub_from) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧
      ∀ N : ℕ, group_action_approximation.uniform_approx_condition K.level a.frame ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero (x.eval V.sub_from))
        (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ) := by
  have hc : expression_node_count x * (3 + 1) ≤ K.Q ^ 9 := by
    have := h.Q_pow_gap_exceeds_100_nat (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at this
    nlinarith
  have hc' : ((expression_node_count x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨h_intro_18, total_coeff_degree, B, hB, h_ae_nonsingular⟩ := construction_data_diophantine_approximation_construction.bounded_approximation_property_step_approximation_galois.eval h hs V.sub_from V.family_from _ _ x
    (hx.mono fun i hi => (V.representation_evaluation_approximation h hs i hi).1) hc
  have hfix := a.predicate_preserved_under_eval V.family_from x fun i =>
    a.predicate_holds_for_constructed_object i.y i.s i.t (V.level i.s i.t i.β)
  refine ⟨h_intro_18, ?_, fun N => ⟨B, hB.trans (by gcongr; exact h.lattice_mu_nonneg), fun P hP theta_in_nonunits E hE => ?_⟩⟩
  · nlinarith [h.D0_pos]
  obtain ⟨h_pow_bound_3, hd⟩ := h_ae_nonsingular P hP theta_in_nonunits
  refine ⟨(N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero (x.eval fun i => V.family_from i P E), fun g hg => ?_, ?_⟩
  · change (A.res P).map_scalar_mult g _ = _
    rw [admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul, fixed_submodule_action_preserves_generator _ g (hfix P hP h_pow_bound_3 E hE.1 g hg)]
  · rw [adelic_structure.proj_smul_x, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, adelic_structure.commutes_with_submodule_elimination_and_entropy, NNReal.coe_natCast, div_eq_mul_one_div]
    gcongr
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.squared_distance_equals_bilinear_form]
    exact (hd E hE).trans (real_power_inequality_q_ge_two (by linarith [h.Q_lower_bound_100])
      (by exact_mod_cast hw))

theorem evaluation_bound_with_weights (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (ω : ι → ℝ≥0)
    (p : A.X a.q) (x : boolean_formula (G.step_data_module_map_teichmuller dep (ι → ℤ))) (hω : ∀ l, ω l ≤ 1) (hp : (A.pl a.q).atom_2 p = 0)
    (ball_bounded_prop : point_optimality K a.q a.Λ a.frame ω p) (hx : x.holds_free_lattice_evaluation a.valid_pair_condition_step_approximation_galois) (hw : expression_node_count x ≤ K.Q) :
    bilinear_lipschitz_energy.phi_function d a.q p (x.eval V.sub_from) ≤
      K.J * inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero (x.eval V.sub_from)).shift_by_neg_mean (V.rep 0 fun β => ω (G.partition_block.fst_2 β)).shift_by_neg_mean +
        K.decaying_lambda 3 * K.J := by
  obtain ⟨-, hrp, -, hnx, rep_zero_witness⟩ := V.rep_spec 0 (fun β => ω (G.partition_block.fst_2 β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.finite_step_range 0 (fun β => ω (G.partition_block.fst_2 β))
  generalize V.rep 0 (fun β => ω (G.partition_block.fst_2 β)) = y at hrp hnx rep_zero_witness hfin ⊢
  obtain ⟨height_bound_witness, height_bound_result, h_log_height_bound⟩ := V.eval_of_support_subset h hs x hx hw
  generalize x.eval V.sub_from = T at height_bound_witness height_bound_result h_log_height_bound ⊢
  obtain ⟨hk₁, hk₂, hk₀, h_ceil_bound_4⟩ := h.ceil_4_bounds_constant_q_pow_bounds
  generalize ⌈K.decaying_lambda 4⌉₊ = k at hk₁ hk₂ hk₀ h_ceil_bound_4
  have hQ : 1 ≤ K.Q ^ 10 := h.Q_pow_nat_ge_one 10
  have ideal_restriction_norm_bound : K.level.is_meet_generated y := (hrp.1.implies_decaying_lambda_parameters h hQ).low h
  have hind := parameter_data_structure.truncation_and_sum_have_property h k height_bound_witness height_bound_result h_ceil_bound_4 hrp.1
  have h_main_arith : K.level.is_meet_generated ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) := hind.1.low h
  obtain ⟨hdist, hb⟩ := ball_bounded_prop y (hrp.mono h (h.antitone_constant_q_pow_bounds (by norm_num)) (by norm_num) hQ)
  obtain ⟨-, -, -, -, -, -, -, -, -, mid_bound, -, -, h_approx_monotone, -⟩ :=
    group_action_approximation.auxiliary_result_from_hypothesis_bundle main_hypothesis_holds_multivariate_polynomial_homogeneous_3 hypotheses_bundle_holds lattice_approximation.main_conjunction_holds_lattice_approximation
  have hπ : 0 ≤ K.π := h.normalized_squared_norm.1.le
  have hμ := h.lattice_mu_nonneg
  have h_mono_scaled := h_approx_monotone K.level a.frame y _ _ _ (K.decaying_lambda 60) (10 * K.π) K.μ (hrp.scaled_level_bound_from_approximation h) le_rfl
    (by push_cast; linarith) (by simp)
  have mono_applied := h_approx_monotone K.level a.frame _ _ _ _ (k / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (h_log_height_bound k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.level.alpha_real_definition ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (h.Q_pow_gap_exceeds_100 (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (h.Q_pow_ge_one 9) hμ
    linarith [h.sieve_constant.2.1]
  have h_approx_cond := h_approx_monotone K.level a.frame _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (mid_bound K.level a.frame y _ _ _ _ _ _ h_mono_scaled mono_applied ideal_restriction_norm_bound h_main_arith) le_rfl le_rfl hm
  have htop := a.top _ _ hind.2
    (add_nonneg (add_nonneg (h.pos_constant_q_pow_bounds_2 60).le (by positivity)) (Real.sqrt_nonneg _)) h_approx_cond
  have h_k_le_d : k ≤ K.level.sum_abs_finset :=
    h_ceil_bound_4.trans ((Nat.le_mul_of_pos_left _ (h.Q_pow_nat_ge_one 60)).trans h.low.1)
  have select_local_pick_structure := main_distance_inequality d K.level.height_basic_properties_hold.box K.level.sum_abs_ge_one h_k_le_d hfin ideal_restriction_norm_bound.2.1
      height_bound_witness a.atom_2 hp
    h.j_positive.le (h.pos_constant_q_pow_bounds_2 10).le hdist (hb y) htop rep_zero_witness
  have hC : K.level.degree_bound_formula_smooth_frame_approximation_height_bounds * (K.level.sum_abs_finset : ℝ) * Real.log (2 * K.level.sum_abs_finset) ≤
      K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR : (1 : ℝ) ≤ K.level.sum_abs_finset := by exact_mod_cast K.level.sum_abs_ge_one
    have nonvanishing_log_representation : Real.log (2 * K.level.sum_abs_finset) ≤ 2 * K.level.sum_abs_finset :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.level.degree_bound_formula_smooth_frame_approximation_height_bounds * (K.level.sum_abs_finset : ℝ) * Real.log (2 * K.level.sum_abs_finset)
        ≤ K.level.degree_bound_formula_smooth_frame_approximation_height_bounds * K.level.sum_abs_finset * (2 * K.level.sum_abs_finset) :=
          mul_le_mul_of_nonneg_left nonvanishing_log_representation (mul_nonneg K.level.height_basic_properties_hold.nonneg (by linarith))
      _ = 2 * K.level.degree_bound_formula_smooth_frame_approximation_height_bounds * (K.level.sum_abs_finset : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.error_term_def
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (key_polynomial_inequality_prime_approximation_evaluation h k _ _ hk₁ hk₂ hnx
    (norm_bound_scaled_submodule y T k)) h.j_positive.le
  have pred_trace : √(8 * (K.level.sum_abs_finset : ℝ) * K.level.η) = K.level.beta_real_definition := rfl
  rw [pred_trace] at select_local_pick_structure
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hk₀ : (0 : ℝ) < k)
  linarith

end construction_data_diophantine_approximation_construction.representation_data_step_approximation_galois

end multivariate_polynomial_homogeneous.scale_params
