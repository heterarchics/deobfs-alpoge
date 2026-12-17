module
public import Proofs.projection_norm_quasirandom
public import Proofs.quasirandom_projection_norm
public import Proofs.lambda_power_bounds
public import Proofs.schanuel_growth_parameters
public import Proofs.coefficient_asymptotic_bound
public import Proofs.rat_approximation_projection_2

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_reduction_relation
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space lattice_element_bounds_and_evaluations
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {C₀ : ℕ}
structure _root_.bounded_height_framework.schanuel_constants_2.is_rat_approximation_projection_norm_quasirandom_bounds (d : entropy_structure A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ) (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ≤ r * s.coefficient_true_branch 16
  high : (r : ℝ) * s.coefficient_true_branch 16 ≤ R + 3 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + s.sc_inv_lam_pow_c 16
  fin : A.finite_step_range_condition z₀
  eta_decay_rate : step_function_periodic_bounded z₀ (s.coefficient_true_branch 16) (r * s.coefficient_true_branch 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.step_mean| ≤ 2 * s.sc_inv_lam_pow_c 16
  Z_satisfies_relation : dist z₀ (y ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • G) ≤ 3 * s.sc_inv_lam_pow_c 16
  red : weight_exception_sum_bound (s.sc_inv_lam_pow_c 16) fun p : product_dimension_structure C₀ s.J =>
    dist (A.field_map p.1 z₀) (A.field_map p.1 y ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • A.field_map p.1 G) ≤ 3 * s.sc_inv_lam_pow_c 16
theorem _root_.bounded_height_framework.schanuel_constants_2.rat_approx_existence (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] (h_shift_bound_3 : c + 2 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be) : ∃ C₁ : ℕ, C₁ = c + 52 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G ((bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, bounded_height_framework.schanuel_constants_2.is_rat_approximation_projection_norm_quasirandom_bounds d C₀ s y G R (D + s.lam ^ C₁) r z₀) := by
  obtain ⟨C', normalized_approx, box⟩ := bounded_height_framework.schanuel_constants_2.binary_sum_rational_existence hA h₀ 16 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨c + C' + 2, by omega, ?_⟩
  filter_upwards [box,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_t 5 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.aeval_bind1_substitution_eq 2 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 4 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.lam_pow_a_le_j_eventually 2 (c + 1) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_J 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.g_and_w_positive_antitone]
    with s box ht hl hypothesis_14 left_kernel_of_one_minus_eps hJ₁ anti y G R D hy hG hR hD
  clear h_shift_bound_3 normalized_approx
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := bounded_height_framework.schanuel_constants_2.bound_by_lam (zero_le_one.trans l₁) (by linarith)
  have nat_poly_bound_growth_bound_predicates : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have linear_combination_problem_instance_parameters : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam : ℝ) * ((bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + 1) ≤ 2 * s.lam * ((bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + 1) := by gcongr
  have uniform_ball : 2 * s.lam * ((bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * ((bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, Z_satisfies_relation, red⟩ := box y _ R _ D _ hy (hG.smul hA (epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam)) (hR.trans (nat_poly_bound_growth_bound_predicates (by norm_num)))
    (range.trans (uniform_ball.trans (nat_poly_bound_growth_bound_predicates (by norm_num)))) (hD.trans linear_combination_problem_instance_parameters) (height.trans (left_kernel_of_one_minus_eps.trans linear_combination_problem_instance_parameters))
  have pos : 0 < s.sc_inv_lam_pow_c 16 := anti.2.2.1 16
  have one : s.sc_inv_lam_pow_c 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.is_rat_radius_nonneg_projection_norm_quasirandom_bounds_3 hy
  have top : 0 ≤ R + 3 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := by positivity
  set r := ⌈(R + 3 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) / s.sc_inv_lam_pow_c 16⌉₊
  have low : R + 3 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ≤ r * s.sc_inv_lam_pow_c 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.sc_inv_lam_pow_c 16 ≤ R + 3 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + s.sc_inv_lam_pow_c 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, eta_decay_rate, ht', mk_derivative_from_leibniz, mean⟩ := hw.quantize_step hA pos (R' := r * s.sc_inv_lam_pow_c 16) (by nlinarith)
  rw [← nat_cast_eq (zero_le_one.trans l₁)] at low eta_decay_rate
  refine ⟨r, z₀, low, (nat_cast_eq (zero_le_one.trans l₁) 16).symm ▸ high, fin, eta_decay_rate, ht'.trans ?_, mean, ?_,
    red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [nat_poly_bound_growth_bound_predicates (show c + 1 ≤ c + C' + 1 by omega), nat_poly_bound_growth_bound_predicates (show C' ≤ c + C' + 1 by omega),
      pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w (y ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • G)]
  · rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x] at hp
    linarith [dist_triangle (A.field_map p.1 z₀) (A.field_map p.1 w) (A.field_map p.1 y ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • A.field_map p.1 G),
      map_is_lipschitz_one_lattice_configuration_box_element p.1 z₀ w]
theorem _root_.bounded_height_framework.schanuel_constants_2.mass_distribution_injective (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (C₀ : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.sc_J_pow_floor C₀ + 1) → equiv_relabeling_as_monodromy_matrix) (σ : Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1)), A.finite_step_range_condition z₀ →
    step_function_periodic_bounded z₀ (s.coefficient_true_branch 16) (r * s.coefficient_true_branch 16) → (r : ℝ) * s.coefficient_true_branch 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (fin_succ_cast_to_field ℚ ∘ σ) →
    A.finite_step_range_condition (scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    weight_exception_sum_bound (s.sc_inv_lam_pow_c 21) fun p : product_dimension_structure C₀ s.J => Function.Injective (fin_succ_cast_to_field (algebraic_closure_zmod p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : algebraic_closure_zmod p.1) ≠ fin_succ_cast_to_field _ (σ v)) →
      dist (A.field_map p.1 (scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r (fun i => g i • z₀) σ x))
        (scaled_frame_vector_probabilistic_independence_bounds_3 (A.res p.1).mass (fin_succ_cast_to_field _) (s.coefficient_true_branch 16) r (fun i => g i • A.field_map p.1 z₀) σ x) ≤ s.sc_inv_lam_pow_c 21 := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.elliptic_curve_point_approximation_probabilistic_independence_bounds_5 hA h₀ 21 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.asymptotic_event_properties h₀,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam (4 * C) (bounded_height_framework.schanuel_constants_2.four_x_le_threshold_T C),
    bounded_height_framework.schanuel_constants_2.lam_pow_a_le_j_eventually 1 16 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_J 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.g_and_w_positive_antitone]
    with s fib sizes hl hC left_kernel_of_one_minus_eps hJ₁ anti r z₀ g σ fin eta_decay_rate hr hD h
  obtain ⟨count, log, -, -⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have pos : 0 < s.coefficient_true_branch 16 := by rw [← NNReal.coe_pos, nat_cast_eq l₀.le]; exact anti.2.2.1 16
  have one : (s.coefficient_true_branch 16 : ℝ) ≤ 1 := by rw [nat_cast_eq l₀.le]; exact anti.2.2.2 (Nat.zero_le 16)
  obtain ⟨iterate_set_finite, ht⟩ := averaging_weight_upper_bound g hA pos fin eta_decay_rate h
  refine ⟨iterate_set_finite, ht.trans (add_le_add_right ?_ _), ?_⟩
  · have C₀ := hA.nonneg
    calc _ ≤ s.coefficient_true_branch 16 * (C * (2 * r) ^ 2 * s.lam) := by gcongr
      _ ≤ 1 * (C * (2 * s.lam ^ 20) ^ 2 * s.lam) := by gcongr
      _ = 4 * C * s.lam ^ 41 := by ring
      _ ≤ s.lam * s.lam ^ 41 := by gcongr
      _ = s.lam ^ 42 := by ring
  obtain ⟨h₁, h₂⟩ := averaging_preserves_membership_and_weight g (σ := σ) hA pos fin eta_decay_rate
  obtain ⟨E, hE, hH, hg⟩ := exists_extension_with_constraints h h₁
  have is_real_vector : E.is_real_vector = 2 * r := by simp [hE, matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, build_frame_data_probabilistic_independence_bounds_3]
  have sum : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := by
    have e : ∑ v, d.D (E.z v) = d.D z₀ * s.lam ^ 16 := by
      have inv : (s.coefficient_true_branch 16 : ℝ) * s.lam ^ 16 = 1 := by rw [nat_cast_eq l₀.le]; exact lambda_power_shift_identity l₀ 0 16
      rw [← h₂, mul_right_comm, inv, one_mul, hE]
      rfl
    calc _ = d.D z₀ * s.lam ^ 16 := e
      _ ≤ s.J ^ 2 * s.J := by gcongr; linarith
      _ ≤ s.J ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ hJ₁ (by norm_num)
  refine (fib E ?_ ?_ sum).mono le_rfl fun p hp h' x hx => (reduction_distance_bound_projection_norm_quasirandom_bounds g p.1 h h' hE hg hp x hx).trans ?_
  · rw [is_real_vector, pow_succ']
    push_cast
    gcongr
  · rw [is_real_vector, hH]
    push_cast
    exact log.trans (le_self_pow₀ (by linarith) (by norm_num))
  · exact mul_le_of_le_one_left (anti.2.2.1 21).le one
end entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_reduction_relation
