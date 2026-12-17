import Proofs.decaying_lambda_sequence
import Proofs.color_move_energy_invariance

open scoped NNReal
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

section
variable {A : adelic_structure} {d : entropy_structure A}

private theorem unit_degree_one (U : A.M.Sub Unit) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (step_function_structure_entropy_decomposition_determinant.ite_one_zero U : A.M.F) 1 := by
  refine ⟨fun a => ?_, step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos U (by norm_num),
    step_function_structure_entropy_decomposition_determinant.scaling_step_eq_bot_gt_one U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_nonpos
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite, h₀, h₁]

private theorem degree_scalar_mul_nat_diophantine_approximation_construction (N : ℕ) (y : A.M.F) :
    d.D ((N : ℝ≥0) • y) = N * d.D y := by
  simpa using d.depth_scalar_mul_exact (N : ℝ≥0) 0 y

private theorem step_degree_lower_bound {y : A.M.F} {R : ℕ} (successor_x : A.finite_step_range_condition y) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R)
    (l : ℤ) : -d.deg (y.step l) ≤ d.D y := by
  have hsum := d.defect_as_finite_sum (adelic_structure.geometric_data.triv A) successor_x hy
  simp only [d.trivial_defect_eq_D, d.trivial_degree_eq_deg] at hsum
  have nonneg : ∀ i : ℤ, 0 ≤ -d.deg (y.step i) := fun i => neg_nonneg.2 (d.nonpos _ (successor_x.2 _))
  rw [hsum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (fun i _ => nonneg i) hl
  · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun i _ => nonneg i)
    rcases le_or_gt l (-(R : ℤ)) with hle | hgt
    · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
      rw [hy.2.1, top_le_iff] at mono
      rw [mono, d.degree_top_eq_zero_height_and_prime_bounds_2, neg_zero]
    · have hR : (R : ℤ) + 1 ≤ l := by
        by_contra hc
        exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
      have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
      rw [hy.2.2, le_bot_iff] at mono
      rw [mono, d.degree_bot_eq_zero_height_and_prime_bounds_2, neg_zero]

private theorem degree_add_le_diophantine_approximation_construction {C : ℝ} (hC : d.joint_deficiency_lower_bound C) {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  simpa only [d.trivial_defect_eq_D] using d.defect_subadditivity_bound (adelic_structure.geometric_data.triv A) hC one_pos
    (by exact_mod_cast hR) successor_x cubic_polynomial_log_height_main_inequality (bounded_iff.2 hy) (bounded_iff.2 hz)

end

namespace parameter_data_structure
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {K : parameter_data_structure d n}

namespace parameter_constraints_decaying_lambda_parameters
variable (h : K.parameter_constraints_decaying_lambda_parameters)
include h

private theorem level_params_log_bound :
    K.level.degree_bound_formula_smooth_frame_approximation_height_bounds * K.level.sum_abs_finset * Real.log (2 * K.level.sum_abs_finset / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.level.degree_bound_formula_smooth_frame_approximation_height_bounds := K.level.height_basic_properties_hold.nonneg
  have geometric_fiber_pullbacks : (1 : ℝ) ≤ K.level.sum_abs_finset := by exact_mod_cast K.level.sum_abs_ge_one
  have log_cubed_bound : Real.log (2 * K.level.sum_abs_finset / 1) ≤ 2 * K.level.sum_abs_finset := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc K.level.degree_bound_formula_smooth_frame_approximation_height_bounds * K.level.sum_abs_finset * Real.log (2 * K.level.sum_abs_finset / 1)
      ≤ K.level.degree_bound_formula_smooth_frame_approximation_height_bounds * K.level.sum_abs_finset * (2 * K.level.sum_abs_finset) := by gcongr
    _ = 2 * K.level.degree_bound_formula_smooth_frame_approximation_height_bounds * (K.level.sum_abs_finset : ℝ) ^ 2 := by ring
    _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.error_term_def
    _ ≤ K.J := div_le_self h.j_positive.le (h.Q_pow_ge_one 60)
    _ ≤ K.D₀ := h.low.2.2.1

private theorem level_2 {y : A.M.F} {c : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (c * K.ρ))
    (hc : c ≤ K.Q ^ 60) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y K.level.sum_abs_finset :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

private theorem scale_D0_bound {c : ℝ} {i : ℕ} (hc : c ≤ (K.Q : ℝ) ^ i) :
    c * K.D₀ ≤ (K.Q : ℝ) ^ i * K.ρ * K.D₀ := by
  have product_triple_le : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_at_least_one
  exact mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_right (h.Q_pow_positive i).le product_triple_le))
    h.D0_pos.le

private theorem power_rho_D0_mono {i j : ℕ} (hij : i ≤ j) :
    (K.Q : ℝ) ^ i * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ j * K.ρ * K.D₀ := by
  have := h.D0_pos
  gcongr
  exact h.Q_lower_bound_1

end parameter_constraints_decaying_lambda_parameters

theorem good_point_scaled.low (h : K.parameter_constraints_decaying_lambda_parameters) {c : ℕ} {y : A.M.F} (hy : K.good_point_scaled c y)
    (hc : c ≤ K.Q ^ 60) : K.level.is_meet_generated y :=
  ⟨hy.1, h.level_2 hy.2.1 hc,
    hy.2.2.trans ((h.scale_D0_bound (by exact_mod_cast hc)).trans h.low.2.1)⟩

theorem good_point_scaled.implies_decaying_lambda_parameters (h : K.parameter_constraints_decaying_lambda_parameters) {c : ℕ} {y : A.M.F} (hy : K.good_point_scaled c y)
    (hc : c ≤ K.Q ^ 10) : K.Q_power_good_point y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (h.scale_D0_bound (by exact_mod_cast hc))⟩

theorem Q_power_good_point.low (h : K.parameter_constraints_decaying_lambda_parameters) {y : A.M.F} (hy : K.Q_power_good_point y) : K.level.is_meet_generated y :=
  ⟨hy.1, h.level_2 hy.2.1 (Nat.pow_le_pow_right (by have := h.q_lower_bound; omega) (by norm_num)),
    hy.2.2.trans ((h.power_rho_D0_mono (by norm_num : 10 ≤ 60)).trans h.low.2.1)⟩

theorem good_point_scaled.mono (h : K.parameter_constraints_decaying_lambda_parameters) {c c' : ℕ} {y : A.M.F} (hy : K.good_point_scaled c y)
    (hc : c ≤ c') : K.good_point_scaled c' y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.D0_pos.le)⟩

theorem degree_invariant_under_group_action (g : exists_renaming_subgroup) {y : A.M.F} (hy : A.finite_step_range_condition y) : d.D (g • y) = d.D y :=
  d.degree_invariant_under_torsor g hy

theorem norm_invariant_under_group_action_decaying_lambda_parameters (g : exists_renaming_subgroup) {y : A.M.F} (hy : A.finite_step_range_condition y) : norm_from_origin (g • y).shift_by_neg_mean = norm_from_origin y.shift_by_neg_mean :=
  partition_degree_bounds.invariant_under_move_energy_approximation_bounds g y

theorem good_point_scaled.smul (h : K.parameter_constraints_decaying_lambda_parameters) (g : exists_renaming_subgroup) {c : ℕ} {y : A.M.F} (hy : K.good_point_scaled c y) :
    K.good_point_scaled c (g • y) :=
  ⟨hy.1.map_scalar_mult g, asymptotic_bounds_and_scaling.group_action_preserves_predicate hy.2.1 g, (d.degree_invariant_under_torsor g hy.1).trans_le hy.2.2⟩

theorem base_good_point.smul (h : K.parameter_constraints_decaying_lambda_parameters) (g : exists_renaming_subgroup) {y : A.M.F} (hf : A.finite_step_range_condition y) (hy : K.base_good_point y) :
    K.base_good_point (g • y) :=
  ⟨asymptotic_bounds_and_scaling.group_action_preserves_predicate hy.1 g, (d.degree_invariant_under_torsor g hf).trans_le hy.2⟩

theorem Q_power_good_point.smul (h : K.parameter_constraints_decaying_lambda_parameters) (g : exists_renaming_subgroup) {y : A.M.F} (hy : K.Q_power_good_point y) :
    K.Q_power_good_point (g • y) :=
  ⟨hy.1.map_scalar_mult g, asymptotic_bounds_and_scaling.group_action_preserves_predicate hy.2.1 g, (d.degree_invariant_under_torsor g hy.1).trans_le hy.2.2⟩

theorem good_point_scaled.partial_sum_in_set (h : K.parameter_constraints_decaying_lambda_parameters) {c c' : ℕ} {y y' : A.M.F} (hy : K.good_point_scaled c y)
    (hy' : K.good_point_scaled c' y') (hc : c + c' ≤ K.Q ^ 60) : K.good_point_scaled (c + c' + 1) (y ⊞₂ y') := by
  obtain ⟨successor_x, hI, hD⟩ := hy
  obtain ⟨h_exists_3, hI', hD'⟩ := hy'
  have hB := degree_add_le_diophantine_approximation_construction K.level.height_basic_properties_hold.box K.level.sum_abs_ge_one successor_x h_exists_3
    (h.level_2 hI ((Nat.le_add_right _ _).trans hc))
    (h.level_2 hI' ((Nat.le_add_left _ _).trans hc))
  have entropy_bound_m := h.level_params_log_bound
  have hR : c * K.ρ + c' * K.ρ ≤ (c + c' + 1) * K.ρ := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨successor_x.box h_exists_3, (hI.box hI').mono hR, ?_⟩
  push_cast
  linarith

theorem good_point_scaled.le_integer_shift (h : K.parameter_constraints_decaying_lambda_parameters) (N : ℕ) {c : ℕ} {y : A.M.F} (hy : K.good_point_scaled c y) :
    K.good_point_scaled (N * c) ((N : ℝ≥0) • y) := by
  refine ⟨hy.1.smul _, by rw [mul_assoc]; exact hy.2.1.smul N, ?_⟩
  rw [degree_scalar_mul_nat_diophantine_approximation_construction, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hy.2.2 (Nat.cast_nonneg N)

theorem base_good_point.scaled_element_has_small_height_one (h : K.parameter_constraints_decaying_lambda_parameters) {y : A.M.F} (hf : A.finite_step_range_condition y)
    (hy : K.base_good_point y) : K.good_point_scaled 1 ((K.k : ℝ≥0) • y) := by
  refine ⟨hf.smul _, (hy.1.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
  rw [Nat.cast_one, one_mul, degree_scalar_mul_nat_diophantine_approximation_construction]
  exact (mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg _)).trans h.nodes.2.2

theorem good_point_scaled.succ_construction (h : K.parameter_constraints_decaying_lambda_parameters) {c : ℕ} {y : A.M.F} (hy : K.good_point_scaled c y) (l : ℤ) :
    A.sub_module_closure_inductive (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀ :=
  ⟨hy.1.2 l, (step_degree_lower_bound hy.1 hy.2.1 l).trans hy.2.2⟩

theorem truncation_and_sum_have_property (h : K.parameter_constraints_decaying_lambda_parameters) (N : ℕ) {T : A.M.Sub Unit} {x : A.M.F}
    (hT : A.sub_module_closure_inductive T) (total_coeff_degree : -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀) (hN : N ≤ K.ρ) (hx : K.good_point_scaled 1 x) :
    K.Q_power_good_point ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) ∧ K.Q_power_good_point (x ⊞₂ (N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) := by
  obtain ⟨fx, h_fx, rep_zero_witness⟩ := hx
  have norm_quotient_bound := h.D0_pos
  have product_triple_le : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_at_least_one
  have triple_y_one_one_y_inv : A.finite_step_range_condition ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) := (adelic_structure.finite_step_range_condition.ite_one_zero hT).smul _
  have smul_is_unit_submodule : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T : A.M.F) (N * 1) := (unit_degree_one T).smul N
  have h_dual_deriv : d.D ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have := h.Q_pow_positive 9
    have := neg_nonneg.2 (d.nonpos _ hT)
    rw [degree_scalar_mul_nat_diophantine_approximation_construction, d.degree_of_dual_sub]
    calc (N : ℝ) * -d.deg T ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
  have aeval_ne_zero_3 : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (h.Q_pow_gap_exceeds_100_nat (i := 0) (j := 10) (by norm_num))
  have rho_le_mul_bound : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨⟨triple_y_one_one_y_inv, smul_is_unit_submodule.mono (by rw [mul_one]; exact hN.trans rho_le_mul_bound),
    h_dual_deriv.trans (h.power_rho_D0_mono (by norm_num))⟩, ?_⟩
  have h_rho_le_s : K.ρ ≤ K.level.sum_abs_finset :=
    (Nat.le_mul_of_pos_left _ (h.Q_pow_nat_ge_one 60)).trans h.low.1
  have hB := degree_add_le_diophantine_approximation_construction K.level.height_basic_properties_hold.box K.level.sum_abs_ge_one fx triple_y_one_one_y_inv
    (h_fx.mono (by rw [one_mul]; exact h_rho_le_s)) (smul_is_unit_submodule.mono (by rw [mul_one]; exact hN.trans h_rho_le_s))
  have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ aeval_ne_zero_3
  refine ⟨fx.box triple_y_one_one_y_inv, (h_fx.box smul_is_unit_submodule).mono (by omega), ?_⟩
  have entropy_bound_m := h.level_params_log_bound
  have valuation_subring_matrix_transfer : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left norm_quotient_bound.le (one_le_mul_of_one_le_of_one_le (h.Q_pow_ge_one 9) product_triple_le)
  have h_100_le_pow10 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
    have e := h.Q_pow_gap_exceeds_100 (i := 9) (j := 10) (by norm_num)
    calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by gcongr
  rw [Nat.cast_one, one_mul] at rep_zero_witness
  linarith

theorem zero_has_small_height_zero (h : K.parameter_constraints_decaying_lambda_parameters) : K.good_point_scaled 0 0 :=
  ⟨adelic_structure.finite_step_range_condition.zero_2, by rw [zero_mul]; exact matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2,
    by rw [d.diameter_zero, Nat.cast_zero, zero_mul]⟩

end parameter_data_structure

end multivariate_polynomial_homogeneous.scale_params
