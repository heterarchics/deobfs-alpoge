import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ}

theorem unit_submodule_degree_one (U : A.M.Sub Unit) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (step_function_structure_entropy_decomposition_determinant.ite_one_zero U : A.M.F) 1 := by
  refine ⟨fun a => ?_, step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos U (by norm_num), step_function_structure_entropy_decomposition_determinant.scaling_step_eq_bot_gt_one U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite, h₀, h₁]

theorem degree_scalar_mul_nat_main_implication_chain_2 (N : ℕ) (y : A.M.F) : d.D ((N : ℝ≥0) • y) = N * d.D y := by
  have e := d.depth_scalar_mul_exact (N : ℝ≥0) 0 y
  rw [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] at e
  rw [e, NNReal.coe_natCast]

theorem degree_step_lower_bound {y : A.M.F} {R : ℕ} (successor_x : A.finite_step_range_condition y) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (l : ℤ) :
    -d.deg (y.step l) ≤ d.D y := by
  have sum := d.defect_as_finite_sum (adelic_structure.geometric_data.triv A) successor_x hy
  simp only [d.trivial_defect_eq_D, d.trivial_degree_eq_deg] at sum
  rw [sum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (f := fun i : ℤ => -d.deg (y.step i))
      (fun i _ => neg_nonneg.2 (d.nonpos _ (successor_x.2 _))) hl
  · have zero : -d.deg (y.step l) = 0 := by
      rcases le_or_gt l (-(R : ℤ)) with hle | hgt
      · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
        rw [hy.2.1] at mono
        rw [top_le_iff.1 mono, d.degree_top_eq_zero_height_and_prime_bounds_2, neg_zero]
      · have hR : (R : ℤ) + 1 ≤ l := by
          by_contra hc
          exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
        have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
        rw [hy.2.2] at mono
        rw [le_bot_iff.1 mono, d.degree_bot_eq_zero_height_and_prime_bounds_2, neg_zero]
    rw [zero]
    exact Finset.sum_nonneg fun i _ => neg_nonneg.2 (d.nonpos _ (successor_x.2 _))

theorem dimension_sum_bound {C : ℝ} (hC : d.joint_deficiency_lower_bound C) {y z : A.M.F} {R : ℕ} (hR : 1 ≤ R) (successor_x : A.finite_step_range_condition y) (tsum_of_false_is_zero : A.finite_step_range_condition z)
    (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  have h := d.defect_subadditivity_bound (adelic_structure.geometric_data.triv A) hC one_pos (by exact_mod_cast hR) successor_x tsum_of_false_is_zero (bounded_iff.2 hy)
    (bounded_iff.2 hz)
  simpa only [d.trivial_defect_eq_D] using h

namespace growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence
variable {K : growth_data_sorting_network_permutation_bounds d n} (h : K.parameter_constraints_scaled_element_existence)
include h

theorem constant_inequality_D0 : K.S.c₀ * K.S.cubic_rational_function_identity * Real.log (2 * K.S.cubic_rational_function_identity / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.S.c₀ := K.S.hA.nonneg
  have local_term_lattice_bound : (1 : ℝ) ≤ K.S.cubic_rational_function_identity := by exact_mod_cast K.S.one_le
  have log_cubed_bound : Real.log (2 * K.S.cubic_rational_function_identity / 1) ≤ 2 * K.S.cubic_rational_function_identity := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have div_le_self_j : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self h.j_positive.le (h.q_pow_ge_one 60)
  calc K.S.c₀ * K.S.cubic_rational_function_identity * Real.log (2 * K.S.cubic_rational_function_identity / 1) ≤ K.S.c₀ * K.S.cubic_rational_function_identity * (2 * K.S.cubic_rational_function_identity) :=
        mul_le_mul_of_nonneg_left log_cubed_bound (mul_nonneg c0 (Nat.cast_nonneg _))
    _ = 2 * K.S.c₀ * (K.S.cubic_rational_function_identity : ℝ) ^ 2 := by ring
    _ ≤ K.D₀ := h.entropy_bound_m.trans (div_le_self_j.trans h.low.2.2.1)

theorem degree_bound_from_power {y : A.M.F} {c : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (c * K.ρ)) (hc : c ≤ K.Q ^ 60) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y K.S.cubic_rational_function_identity :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

theorem scaled_D0_bound {c : ℕ} (hc : c ≤ K.Q ^ 60) : (c : ℝ) * K.D₀ ≤ K.S.hensel_lift_main := by
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 60 := by exact_mod_cast hc
  have product_triple_le : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_ge_one
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.D0_pos.le
    _ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.q_pow_pos 60).le product_triple_le) h.D0_pos.le
    _ ≤ K.S.hensel_lift_main := h.low.2.1

theorem key_structure_holds_for_K : key_structure_main_implication_chain_2 K := by
  have norm_quotient_bound := h.D0_pos
  have product_triple_homomorphism : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have product_triple_le : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_ge_one
  refine ⟨?low, ?mid, ?goal_upper_bound, ?mono, ?mv, ?box, ?smul, ?card_is_finite, ?step, ?ind, ?zero⟩
  case low =>
    intro c y hy hc
    obtain ⟨successor_x, hI, hD⟩ := hy
    exact ⟨successor_x, h.degree_bound_from_power hI hc, hD.trans (h.scaled_D0_bound hc)⟩
  case mid =>
    intro c y hy hc
    obtain ⟨successor_x, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨successor_x, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' norm_quotient_bound.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.q_pow_pos 10).le product_triple_le) norm_quotient_bound.le
  case goal_upper_bound =>
    intro y hy
    obtain ⟨successor_x, hI, hD⟩ := hy
    have q : K.Q ^ 10 ≤ K.Q ^ 60 := Nat.pow_le_pow_right (by have := h.q_lower_bound; omega) (by norm_num)
    refine ⟨successor_x, h.degree_bound_from_power hI q, hD.trans ?_⟩
    calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.q_pow_monotone (by norm_num)) product_triple_homomorphism) norm_quotient_bound.le
      _ ≤ K.S.hensel_lift_main := h.low.2.1
  case mono =>
    intro c c' y hy hcc
    obtain ⟨successor_x, hI, hD⟩ := hy
    exact ⟨successor_x, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) norm_quotient_bound.le)⟩
  case mv =>
    intro g y successor_x
    have hD : d.D (g • y) = d.D y := d.degree_invariant_under_torsor g successor_x
    refine ⟨hD, partition_degree_bounds.invariant_under_move_energy_approximation_bounds g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, h_d_eq_eval⟩ := hy
      exact ⟨successor_x.to_mv_poly_unit g, asymptotic_bounds_and_scaling.group_action_preserves_predicate hI g, hD ▸ h_d_eq_eval⟩
    · obtain ⟨hI, h_d_eq_eval⟩ := hy
      exact ⟨asymptotic_bounds_and_scaling.group_action_preserves_predicate hI g, hD ▸ h_d_eq_eval⟩
    · obtain ⟨-, hI, h_d_eq_eval⟩ := hy
      exact ⟨successor_x.to_mv_poly_unit g, asymptotic_bounds_and_scaling.group_action_preserves_predicate hI g, hD ▸ h_d_eq_eval⟩
  case box =>
    intro c c' y y' hy hy' hcc
    obtain ⟨successor_x, hI, hD⟩ := hy
    obtain ⟨h_exists_5, hI', hD'⟩ := hy'
    have hc : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right _ _) hcc
    have hc' : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left _ _) hcc
    have hB := dimension_sum_bound K.S.hA.box K.S.one_le successor_x h_exists_5 (h.degree_bound_from_power hI hc) (h.degree_bound_from_power hI' hc')
    refine ⟨successor_x.box h_exists_5, (hI.box hI').mono (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
    have entropy_bound_m := h.constant_inequality_D0
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨successor_x, hI, hD⟩ := hy
    refine ⟨successor_x.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [degree_scalar_mul_nat_main_implication_chain_2, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case card_is_finite =>
    intro y successor_x hy
    obtain ⟨hI, hD⟩ := hy
    refine ⟨successor_x.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, degree_scalar_mul_nat_main_implication_chain_2]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2
  case step =>
    intro c y l hy
    obtain ⟨successor_x, hI, hD⟩ := hy
    exact ⟨successor_x.2 l, (degree_step_lower_bound successor_x hI l).trans hD⟩
  case ind =>
    intro N T x hT total_coeff_degree hN hx
    obtain ⟨fx, h_fx, rep_zero_witness⟩ := hx
    have triple_y_one_one_y_inv : A.finite_step_range_condition ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) := (adelic_structure.finite_step_range_condition.ite_one_zero hT).smul _
    have smul_is_unit_submodule : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T : A.M.F) (N * 1) := (unit_submodule_degree_one T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have h_nonneg_product : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.q_pow_pos 9).le norm_quotient_bound.le
    have h_dual_deriv_3 : d.D ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [degree_scalar_mul_nat_main_implication_chain_2, d.degree_of_dual_sub]
      calc (N : ℝ) * -d.deg T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_left total_coeff_degree (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' h_nonneg_product
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have h_recurrence_step : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.q_pow_monotone (by norm_num)) product_triple_homomorphism) norm_quotient_bound.le
    have aeval_ne_zero_4 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (h.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 10) (by norm_num))
    have rho_le_mul_bound : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨⟨triple_y_one_one_y_inv, smul_is_unit_submodule.mono (by rw [mul_one]; exact hN.trans rho_le_mul_bound), h_dual_deriv_3.trans h_recurrence_step⟩, ?_⟩
    have hq : (1 : ℕ) ≤ K.Q ^ 60 := h.q_pow_ge_one_nat 60
    have h_rho_le_s : K.ρ ≤ K.S.cubic_rational_function_identity := le_trans (Nat.le_mul_of_pos_left _ hq) h.low.1
    have hB := dimension_sum_bound K.S.hA.box K.S.one_le fx triple_y_one_one_y_inv (h_fx.mono (by rw [one_mul]; exact h_rho_le_s))
      (smul_is_unit_submodule.mono (by rw [mul_one]; exact hN.trans h_rho_le_s))
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ aeval_ne_zero_4
    refine ⟨fx.box triple_y_one_one_y_inv, (h_fx.box smul_is_unit_submodule).mono (by omega), ?_⟩
    have entropy_bound_m := h.constant_inequality_D0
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
    refine ⟨adelic_structure.finite_step_range_condition.zero_2, by rw [zero_mul]; exact matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2, ?_⟩
    rw [d.diameter_zero, Nat.cast_zero, zero_mul]

end growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence

theorem key_implies_structure_holds : key_implies_structure := by
  intro A d n K h
  exact h.key_structure_holds_for_K

theorem prop_c_holds_main_implication_chain_2 : prop_c_main_implication_chain_2 := fun _ => key_implies_structure_holds

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
