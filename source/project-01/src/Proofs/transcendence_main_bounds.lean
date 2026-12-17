import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

namespace all_kernels_are_good

variable {A : masking_structure} {n : ℕ}

theorem unit_sub_singleton_bound (U : A.M.Sub Unit) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U : A.M.F) 1 := by
  refine ⟨fun a => ?_, step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos U (by norm_num),
    step_function_structure_entropy_decomposition_determinant.scaling_step_eq_bot_gt_one U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite, h₀, h₁]

theorem degree_smul_nat (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.D_smul_scaling (N : ℝ≥0) 0 y
  rw [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] at e
  rw [e, NNReal.coe_natCast]

theorem approx_map_preserves_norm (g : exists_renaming_subgroup) (y : A.M.F) : hermitian_norm (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y).shift_by_neg_mean = hermitian_norm y.shift_by_neg_mean := by
  have e : (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y).shift_by_neg_mean = A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y.shift_by_neg_mean := by
    rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action]; rfl
  rw [e, normed_smul_metric_space.hermitian_norm, normed_smul_metric_space.hermitian_norm, ← (A.toadmissible_structure_entropy_decomposition_determinant.action_isometry_admissible_group_action g).dist_eq y.shift_by_neg_mean 0,
    A.toadmissible_structure_entropy_decomposition_determinant.action_fixes_zero]

end all_kernels_are_good

namespace growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence
variable {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (h : K.parameter_constraints_scaled_element_existence)
include h

private theorem s_le_d_zero : K.S.entropy_bound_m ≤ K.D₀ :=
  h.entropy_bound_m.trans ((div_le_self h.j_positive.le (h.q_pow_ge_one 60)).trans h.low.2.2.1)

private theorem bounded_height_implies_s_bound {c : ℕ} {y : A.M.F} (hy : K.good_sequence_condition_witness_weighted_valuation c y) (hc : c ≤ K.Q ^ 200) :
    K.S.main_arithmetic_geometry_results y := by
  obtain ⟨fin_rank_congruence, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have product_triple_le : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_ge_one
  refine ⟨fin_rank_congruence, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.D0_pos.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.q_pow_pos 200).le product_triple_le) h.D0_pos.le
    _ ≤ K.S.data_structure_height_bounds_and_theta_series_approximation := h.low.2.1

private theorem implies_s_bound {y : A.M.F} (hy : K.approx_condition_D y) : K.S.main_arithmetic_geometry_results y := by
  obtain ⟨fin_rank_congruence, hI, hD⟩ := hy
  have product_triple_homomorphism : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.q_lower_bound; omega) (by norm_num)
  refine ⟨fin_rank_congruence, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.q_pow_monotone (by norm_num)) product_triple_homomorphism)
          h.D0_pos.le
    _ ≤ K.S.data_structure_height_bounds_and_theta_series_approximation := h.low.2.1

private theorem key_structure_holds_for_K (transfer : transcendence_height_bounds) : good_kernel_structure_sieve_bilinear_intersection_axioms K := by
  have norm_quotient_bound := h.D0_pos
  have product_triple_homomorphism : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have product_triple_le : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_ge_one
  have entropy_bound_m := h.s_le_d_zero
  refine ⟨fun c y hy hc => h.bounded_height_implies_s_bound hy hc, ?mid, fun y hy => h.implies_s_bound hy, ?mono, ?mv, ?box,
    ?smul, ?card_is_finite, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨fin_rank_congruence, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨fin_rank_congruence, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' norm_quotient_bound.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.q_pow_pos 10).le product_triple_le) norm_quotient_bound.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨fin_rank_congruence, hI, hD⟩ := hy
    exact ⟨fin_rank_congruence, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) norm_quotient_bound.le)⟩
  case mv =>
    intro g y fin_rank_congruence
    have hD : A.D (g • y) = A.D y := A.degree_invariant_under_torsor g fin_rank_congruence
    refine ⟨hD, all_kernels_are_good.approx_map_preserves_norm g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, h_d_eq_eval⟩ := hy
      exact ⟨fin_rank_congruence.sigma_fst_is_type_fn g, asymptotic_bounds_and_scaling.group_action_preserves_predicate hI g, hD ▸ h_d_eq_eval⟩
    · obtain ⟨-, hI, h_d_eq_eval⟩ := hy
      exact ⟨fin_rank_congruence.sigma_fst_is_type_fn g, asymptotic_bounds_and_scaling.group_action_preserves_predicate hI g, hD ▸ h_d_eq_eval⟩
    · obtain ⟨-, hI, h_d_eq_eval⟩ := hy
      exact ⟨fin_rank_congruence.sigma_fst_is_type_fn g, asymptotic_bounds_and_scaling.group_action_preserves_predicate hI g, hD ▸ h_d_eq_eval⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.q_lower_bound; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.bounded_height_implies_s_bound hy hc) (h.bounded_height_implies_s_bound hy' hc')).1
    obtain ⟨fin_rank_congruence, hI, hD⟩ := hy
    obtain ⟨h_exists_6, hI', hD'⟩ := hy'
    refine ⟨fin_rank_congruence.box h_exists_6, (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨fin_rank_congruence, hI, hD⟩ := hy
    refine ⟨fin_rank_congruence.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [all_kernels_are_good.degree_smul_nat, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case card_is_finite =>
    intro y hy
    obtain ⟨fin_rank_congruence, hI, hD⟩ := hy
    refine ⟨fin_rank_congruence.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, all_kernels_are_good.degree_smul_nat]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨fin_rank_congruence, hI, hD⟩ := hy
    exact ⟨fin_rank_congruence.2 l, (K.S.f_is_additive.box.step y _ l fin_rank_congruence hI).trans hD⟩
  case ind =>
    intro N T x hT total_coeff_degree hN hx
    have l_x_prime_eq := h.bounded_height_implies_s_bound hx (h.q_pow_ge_one_nat 200)
    obtain ⟨fx, h_fx, rep_zero_witness⟩ := hx
    have cross_product_pair_polynomial_degree_height_tower : A.finite_step_range_condition ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) := (masking_structure.finite_step_range_condition.is_unit_of_is_unit_submodule hT).smul _
    have smul_is_unit_submodule : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T : A.M.F) (N * 1) :=
      (all_kernels_are_good.unit_sub_singleton_bound T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have h_nonneg_product_2 : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.q_pow_pos 9).le norm_quotient_bound.le
    have h_dual_deriv_2 : A.D ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [all_kernels_are_good.degree_smul_nat, A.D_of_lifted_sub]
      calc (N : ℝ) * -A.degree_2 T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left total_coeff_degree (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' h_nonneg_product_2
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have h_recurrence_step : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.q_pow_monotone (by norm_num)) product_triple_homomorphism) norm_quotient_bound.le
    have aeval_ne_zero_4 : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 10) (by norm_num))
    have rho_le_mul_bound : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have h_mul_vec_zero : K.approx_condition_D ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) :=
      ⟨cross_product_pair_polynomial_degree_height_tower, smul_is_unit_submodule.mono (by rw [mul_one]; exact hN.trans rho_le_mul_bound), h_dual_deriv_2.trans h_recurrence_step⟩
    refine ⟨h_mul_vec_zero, ?_⟩
    have hB := (transfer K.S x _ l_x_prime_eq (h.implies_s_bound h_mul_vec_zero)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ aeval_ne_zero_4
    refine ⟨fx.box cross_product_pair_polynomial_degree_height_tower, (h_fx.box smul_is_unit_submodule).mono (by omega), ?_⟩
    have poly_q : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left norm_quotient_bound.le (one_le_mul_of_one_le_of_one_le (h.q_pow_ge_one 9) product_triple_le)
    have h_100_le_pow10 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.hundred_q_pow_i_le_q_pow_j (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e product_triple_homomorphism) norm_quotient_bound.le
    rw [Nat.cast_one, one_mul] at rep_zero_witness
    linarith
  case zero =>
    refine ⟨masking_structure.finite_step_range_condition.zero_2, by rw [zero_mul]; exact matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2, ?_⟩
    rw [A.D_zero, Nat.cast_zero, zero_mul]

end growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence

theorem prop_c_holds_main_implication_chain_2 : transcendence_to_key_structure_implication := fun transfer _ _ _ h => h.key_structure_holds_for_K transfer

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
