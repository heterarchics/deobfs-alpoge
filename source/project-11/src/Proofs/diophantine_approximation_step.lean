import Proofs.bilinear_form_bounds
import Proofs.ring_hom_instances
import Proofs.hypothesis_bundle_conjunction

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)

namespace construction_data_diophantine_approximation_construction
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : construction_data_diophantine_approximation_construction K dep τ)

theorem diophantine_approximation_bound_step_approximation_galois (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (N : ℕ)
    (s t : partition_block dep → ℝ≥0) (y : A.M.F) (hN : 0 < N) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hy : K.representative_condition a.frame ((N : ℝ≥0) • G.wt dep s t) y (N * K.decaying_lambda 50) 10 (K.Q ^ 10)) :
    N * (K.weighted_sum_decaying_lambda_parameters a.tower_bound_b (G.wt dep s t) - 3 * K.decaying_lambda 9 * K.lam_constant * K.J) ≤
      d.D y := by
  have cl_plus_aj_bound := a.power_param N s t y hN hst hy
  have h_total_coeff : group_action_approximation.uniform_approx_condition K.level a.frame y (N * K.decaying_lambda 50) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    simpa using hy.scaled_level_bound_from_approximation h
  have htop := a.top y _ (hy.1.implies_decaying_lambda_parameters h le_rfl)
    (mul_nonneg N.cast_nonneg (h.pos_constant_q_pow_bounds_2 50).le) h_total_coeff
  unfold bilinear_lipschitz_energy.dual_function at htop
  have weighted_monomial_function := (parameter_data_structure.level_bound_and_transfer_existence (Z' := a.frame) h 1 a.indexed_family_indep (fun α => (a.size α).2)
    (card_bound_Q15 h hs).2.2).2.1
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.Q_pow_gap_exceeds_100_nat (show 10 < 59 by norm_num)
    omega
  have h_red := (abs_le.1 (hy.approximation_distance_estimates h weighted_monomial_function hy le_rfl le_rfl hc).2.2.1).2
  have hgd := (level_count_and_weight_sum_bound h hs N s t hst).1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have left_kernel_of_one_minus_eps := h.j_positive
  have is_homogeneous_2 := h.lam_constant_at_least_one
  have hP : 0 ≤ (N : ℝ) * K.J * K.lam_constant := by positivity
  have bilinear_vanishing_main_implication : K.Q * K.decaying_lambda 10 = K.decaying_lambda 9 := h.Q_mul_succ_constant_q_pow_bounds 9
  have h_pow_cancel := h.Q_pow_mul_cancel (a := 11) (i := 39) (j := 50) rfl
  have h_antitone_le : K.decaying_lambda 50 ≤ K.lam_constant := h.antitone_constant_q_pow_bounds (Nat.zero_le 50) |>.trans_eq
    K.sequence_at_zero
  have weight_bound_via_dp_holds := h.gap_exceeds_100 (show 9 < 10 by norm_num)
  have strict_shrink := h.gap_exceeds_100 (show 9 < 39 by norm_num)
  have h_strict_shrink := h.gap_exceeds_100 (show 9 < 40 by norm_num)
  have h_w_pos_2 := h.pos_constant_q_pow_bounds_2 10
  have hk_w_pos := h.pos_constant_q_pow_bounds_2 40
  have a1 : K.decaying_lambda 10 * K.J * norm_from_origin y.shift_by_neg_mean ≤
      9 / 10 * K.decaying_lambda 9 * (N * K.J * K.lam_constant) +
        K.decaying_lambda 10 * (N * K.J * K.lam_constant) :=
    calc K.decaying_lambda 10 * K.J * norm_from_origin y.shift_by_neg_mean
        ≤ K.decaying_lambda 10 * K.J * (N * (9 / 10 * K.Q * K.lam_constant) + N * K.lam_constant) := by
          gcongr
          linarith [mul_le_mul_of_nonneg_left h_antitone_le (N.cast_nonneg (α := ℝ))]
      _ = 9 / 10 * (K.Q * K.decaying_lambda 10) * (N * K.J * K.lam_constant) +
          K.decaying_lambda 10 * (N * K.J * K.lam_constant) := by ring
      _ = _ := by rw [bilinear_vanishing_main_implication]
  have a2 : (K.Q : ℝ) ^ 11 * K.lam_constant * K.J * (N * K.decaying_lambda 50) =
      K.decaying_lambda 39 * (N * K.J * K.lam_constant) := by
    rw [← h_pow_cancel]; ring
  have a3 : K.decaying_lambda 40 * K.J ≤ K.decaying_lambda 40 * (N * K.J * K.lam_constant) :=
    mul_le_mul_of_nonneg_left (by nlinarith [one_le_mul_of_one_le_of_one_le hN1 is_homogeneous_2]) hk_w_pos.le
  nlinarith [mul_le_mul_of_nonneg_right weight_bound_via_dp_holds hP, mul_le_mul_of_nonneg_right strict_shrink hP,
    mul_le_mul_of_nonneg_right h_strict_shrink hP, mul_nonneg (h.pos_constant_q_pow_bounds_2 9).le hP]

theorem step_existence_in_approximation (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ)
    (w : is_norm_on_R2 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ)
    (hx : K.representative_condition a.frame w x (K.decaying_lambda 60) 100 1) (hn : norm_from_origin x.shift_by_neg_mean ≤ K.Q * K.lam_constant)
    (hD : bilinear_lipschitz_energy.dual_function d a.q a.Λ x ≤ 2 * K.decaying_lambda 9 * K.lam_constant * K.J) :
    ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.decaying_lambda 4 ∧
      -(K.decaying_lambda 4 * K.J) ≤ bilinear_lipschitz_energy.phi_function d a.q a.Λ (x.step l) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_approx_monotone, hComp⟩ :=
    group_action_approximation.auxiliary_result_from_hypothesis_bundle main_hypothesis_holds_multivariate_polynomial_homogeneous_3 hypotheses_bundle_holds lattice_approximation.main_conjunction_holds_lattice_approximation
  obtain ⟨h_measure_bound_3, hL2, h_pow_pos_3, h_ceil_bound⟩ := h.ceil_4_bounds_constant_q_pow_bounds
  set L : ℕ := ⌈K.decaying_lambda 4⌉₊
  obtain ⟨hfin, almost_every, rep_zero_witness⟩ := hx.1
  obtain ⟨hrf, lead_neq_r, ball_in_set, hrn, -, c, hc1, norm_inv_two_complex_le_one, h_k_g_snd⟩ :=
    bilinear_lipschitz_energy.all_hypotheses_bundle_holds.step_extension_bound_holds A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.atom_2 hfin almost_every h_pow_pos_3
  set r := parameter_conditions.lower_step_map ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr : K.good_point_scaled 2 r :=
    ⟨hrf, lead_neq_r.mono (by omega), by push_cast at rep_zero_witness ⊢; linarith [h.D0_pos]⟩
  have h_total_coeff : group_action_approximation.uniform_approx_condition K.level a.frame r (K.decaying_lambda 60) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine h_approx_monotone K.level a.frame r _ _ _ _ _ _ (hComp K.level a.frame x _ _ _ _
      (parameter_conditions.clamp_below_monotone _ _) (parameter_conditions.clamp_below_is_lipschitz _ _) (hx.scaled_level_bound_from_approximation h)) le_rfl ?_ ?_
    · push_cast; linarith [h.normalized_squared_norm.1]
    · push_cast; nlinarith [h.lattice_mu_nonneg, h.Q_pow_ge_one 10]
  have htop := a.top r _ (hr.implies_decaying_lambda_parameters h
    (le_trans (by norm_num) (h.q_lower_bound.trans (Nat.le_self_pow (by norm_num) _))))
    (h.pos_constant_q_pow_bounds_2 60).le h_total_coeff
  have left_kernel_of_one_minus_eps := h.j_positive
  have is_homogeneous_2 := h.lam_constant_at_least_one
  have hP : 0 ≤ K.lam_constant * K.J := by positivity
  have bilinear_vanishing_main_implication : K.Q * K.decaying_lambda 10 = K.decaying_lambda 9 := h.Q_mul_succ_constant_q_pow_bounds 9
  have h_power_shift_3 := h.Q_pow_mul_cancel (a := 11) (i := 49) (j := 60) rfl
  have opaque_ten_hypothesis_implication_chain : K.decaying_lambda 4 * K.decaying_lambda 4 = K.decaying_lambda 8 * K.lam_constant :=
    K.sequence_multiplicative_property 4 4
  have t1 : K.decaying_lambda 10 * K.J * norm_from_origin r.shift_by_neg_mean ≤ K.decaying_lambda 9 * (K.lam_constant * K.J) :=
    calc K.decaying_lambda 10 * K.J * norm_from_origin r.shift_by_neg_mean ≤ K.decaying_lambda 10 * K.J * (K.Q * K.lam_constant) := by
          gcongr
          · exact mul_nonneg (h.pos_constant_q_pow_bounds_2 10).le left_kernel_of_one_minus_eps.le
          · exact hrn.trans hn
      _ = K.decaying_lambda 9 * (K.lam_constant * K.J) := by rw [← bilinear_vanishing_main_implication]; ring
  have t2 : (K.Q : ℝ) ^ 11 * K.lam_constant * K.J * K.decaying_lambda 60 =
      K.decaying_lambda 49 * (K.lam_constant * K.J) := by
    rw [← h_power_shift_3]; ring
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : K.decaying_lambda 40 * K.J ≤ K.decaying_lambda 40 * (K.lam_constant * K.J) := by
    nlinarith [mul_le_mul_of_nonneg_left is_homogeneous_2 (mul_nonneg (h.pos_constant_q_pow_bounds_2 40).le left_kernel_of_one_minus_eps.le)]
  have symplectic_action_implies_matrix_en := mul_le_mul_of_nonneg_right (h.gap_exceeds_100 (show 9 < 49 by norm_num)) hP
  have height_decrease_and_nor_bound_conclusion := mul_le_mul_of_nonneg_right (h.gap_exceeds_100 (show 9 < 40 by norm_num)) hP
  have relation_implies_algebraicity_lie_lattice_entry_bounds := mul_le_mul_of_nonneg_right (h.gap_exceeds_100 (show 8 < 9 by norm_num)) hP
  refine ⟨c, ?_, ?_, ?_⟩
  · have : (⌊b⌋ : ℝ) + 1 ≤ c := by exact_mod_cast hc1
    linarith [Int.lt_floor_add_one b]
  · have : (c : ℝ) ≤ ⌊b⌋ + L := by exact_mod_cast norm_inv_two_complex_le_one
    linarith [Int.floor_le b]
  · by_contra hlt
    push Not at hlt
    have l_pos : (0 : ℝ) < L := by exact_mod_cast h_pow_pos_3
    have h1 : (L : ℝ) * bilinear_lipschitz_energy.phi_function d a.q a.Λ (x.step c) ≤ -(K.decaying_lambda 8 * (K.lam_constant
        * K.J)) :=
      calc (L : ℝ) * bilinear_lipschitz_energy.phi_function d a.q a.Λ (x.step c) ≤ L * -(K.decaying_lambda 4 * K.J) :=
          by gcongr
        _ ≤ K.decaying_lambda 4 * -(K.decaying_lambda 4 * K.J) :=
          mul_le_mul_of_nonpos_right h_measure_bound_3 (by nlinarith [h.pos_constant_q_pow_bounds_2 4])
        _ = -(K.decaying_lambda 4 * K.decaying_lambda 4 * K.J) := by ring
        _ = _ := by rw [opaque_ten_hypothesis_implication_chain]; ring
    unfold bilinear_lipschitz_energy.dual_function at htop hD h_k_g_snd
    linarith [mul_pos (h.pos_constant_q_pow_bounds_2 9) (mul_pos h.lam_constant_positive left_kernel_of_one_minus_eps)]

private theorem Lp_has_measurable_rep (h : K.all_hypotheses_bundle_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (s t : partition_block dep → ℝ≥0) :
    ∃ y : A.M.F, A.finite_step_range_condition y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.base_good_point y ∧
      K.representative_condition a.frame (G.wt dep s t) y (K.decaying_lambda 60) 100 1 ∧
      d.D y ≤ K.weighted_sum_decaying_lambda_parameters a.tower_bound_b (G.wt dep s t) + K.decaying_lambda 60 * K.lam_constant * K.J ∧
      norm_from_origin y.shift_by_neg_mean ≤ K.Q * K.lam_constant ∧
      bilinear_lipschitz_energy.dual_function d a.q a.Λ y ≤ 2 * K.decaying_lambda 9 * K.lam_constant * K.J) := by
  have hK := h.from_parameter_inequality_bounds_2
  by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
  swap
  · exact ⟨0, (parameter_data_structure.zero_has_small_height_zero hK).1, fun h' => absurd h' hst⟩
  have hw := level_count_and_weight_sum_bound hK hs 1 s t hst
  have top_val_eq : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have := hK.Q_pow_gap_exceeds_100 (show 1 < 28 by norm_num)
    rw [pow_one] at this
    linarith [hw.2, hK.Q_pos]
  have hcard := (card_bound_Q15 hK hs).2.2
  obtain ⟨y, y_exists, hy, hD⟩ := h.predicate_implies_property a.frame a.tower_bound_b (G.wt dep s t)
    (fun α => ⟨(a.size α).1, main_hypothesis_holds_multivariate_polynomial_homogeneous_3.2.1 a.frame a.tower_bound_b 0 a.indexed_family_indep α⟩) hcard top_val_eq
  have weighted_monomial_function := (parameter_data_structure.level_bound_and_transfer_existence (Z' := a.frame) hK 1 a.indexed_family_indep (fun α => (a.size α).2)
    hcard).2.1
  have hc : 1 + 1 ≤ K.Q ^ 59 := by
    have := hK.Q_pow_gap_exceeds_100_nat (show 0 < 59 by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have h_red := (abs_le.1 (hy.approximation_distance_estimates hK weighted_monomial_function hy (by norm_num) (by norm_num) hc).2.2.1).2
  have hgd : lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level (G.wt dep s t) 0 ≤ 9 / 10 * K.Q * K.lam_constant :=
      by simpa using hw.1
  have hy' : K.representative_condition a.frame (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.decaying_lambda 50) 10
      (K.Q ^ 10) := by
    simpa using hy.mono hK (hK.antitone_constant_q_pow_bounds (show 50 ≤ 60 by norm_num)) (by norm_num)
      (hK.Q_pow_nat_ge_one 10)
  have cl_plus_aj_bound := a.power_param 1 s t y one_pos hst hy'
  simp only [Nat.cast_one, one_mul] at cl_plus_aj_bound
  have antitone_bound : K.decaying_lambda 60 ≤ K.lam_constant :=
    (hK.antitone_constant_q_pow_bounds (Nat.zero_le 60)).trans_eq K.sequence_at_zero
  have h_height_bound_9 : K.decaying_lambda 60 * K.lam_constant * K.J ≤ K.decaying_lambda 9 * K.lam_constant * K.J := by
    gcongr
    · exact hK.j_positive.le
    · exact hK.lam_constant_positive.le
    · exact hK.antitone_constant_q_pow_bounds (by norm_num)
  refine ⟨y, hy.1.1, fun _ => ⟨y_exists, hy, hD, ?_, ?_⟩⟩
  · nlinarith [hK.Q_lower_bound_100, hK.lam_constant_positive]
  · unfold bilinear_lipschitz_energy.dual_function
    linarith

theorem nonempty_solution_set_step_approximation_galois (h : K.all_hypotheses_bundle_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) : Nonempty a.representation_data_step_approximation_galois := by
  choose x hxf hxr using a.Lp_has_measurable_rep h hs
  have hl : ∀ s t (b : ℝ), ∃ l : ℤ, b * K.sqrt_kappa_prime ≤ l ∧
      l ≤ b * K.sqrt_kappa_prime + 2 * K.decaying_lambda 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.decaying_lambda 4 * K.J) ≤ bilinear_lipschitz_energy.phi_function d a.q a.Λ ((x s
          t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hy, -, hn, hD⟩ := hxr s t hst
      obtain ⟨l, hl⟩ := a.step_existence_in_approximation h.from_parameter_inequality_bounds_2 hs _ _ (b * K.sqrt_kappa_prime) hy hn hD
      exact ⟨l, hl.1, hl.2.1, fun _ => hl.2.2⟩
    · refine ⟨⌈b * K.sqrt_kappa_prime⌉, Int.le_ceil _, ?_, fun h' => absurd h' hst⟩
      linarith [Int.ceil_lt_add_one (b * K.sqrt_kappa_prime),
        h.from_parameter_inequality_bounds_2.ge_one_bounded (show 4 ≤ 60 by norm_num)]
  choose level h_level h_level_bound_2 lin_form_lower_bnd using hl
  exact ⟨⟨x, level, hxf, hxr, fun s t b => ⟨h_level s t b, h_level_bound_2 s t b⟩, lin_form_lower_bnd⟩⟩

end construction_data_diophantine_approximation_construction

end multivariate_polynomial_homogeneous.scale_params
