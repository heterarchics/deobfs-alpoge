import Proofs.sieve_height_bounds
import Proofs.q_power_monotonicity_3

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

namespace iterative_bound

private theorem sup_norm_additivity {L : Type*} [valued_complete_lattice L] (u v : step_function_structure_entropy_decomposition_determinant L) :
    u.shift_by_neg_mean ⊞₂ v.shift_by_neg_mean = (u ⊞₂ v).shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm,
    step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

private theorem scalar_shift_norm_bound {A : masking_structure} (g : exists_renaming_subgroup) (y : A.M.F) :
    normed_smul_metric_space.hermitian_norm (y ⊞₂ g • y).shift_by_neg_mean ≤ 2 * normed_smul_metric_space.hermitian_norm y.shift_by_neg_mean := by
  have hg : dist (g • y).shift_by_neg_mean 0 = dist y.shift_by_neg_mean 0 := by
    change dist (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y).shift_by_neg_mean 0 = _
    rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action]
    change dist (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g (y.is_unit_translation (-y.step_mean))) 0 = _
    calc _ = dist (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g (y.is_unit_translation (-y.step_mean))) (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g 0) := by
          rw [A.toadmissible_structure_entropy_decomposition_determinant.action_fixes_zero]
      _ = _ := (A.toadmissible_structure_entropy_decomposition_determinant.action_isometry_admissible_group_action g).dist_eq _ _
  have hb := normed_smul_metric_space.shift_isometry y.shift_by_neg_mean (g • y).shift_by_neg_mean 0 0
  rw [normed_smul_metric_space.infop_zero_right] at hb
  unfold normed_smul_metric_space.hermitian_norm
  rw [← sup_norm_additivity]
  linarith

private theorem sqrt_two_power_identity (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring

end iterative_bound

open iterative_bound in
theorem transcendence_to_iterative_bound : implication_chain_to_sieve_bilinear_intersection_axioms_3 := by
  intro hT h_weighted_bound_5 A n S I Φ j₀ h a₀ a₁ a' μ hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.f_is_additive.nonneg
  have reduction_implies_bound : 0 ≤ S.entropy_bound_m := by unfold algebraic_cocycle_data.entropy_bound_m; positivity
  have trace_in_valuation_subring : 0 ≤ S.sqrt_eight_lambda_eta := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨fin_rank_congruence, ly, dyadic_divisibility⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.main_arithmetic_geometry_results y := ⟨fin_rank_congruence, ly.mono hρ, by linarith⟩
    have homogeneous_component_preserved_under_move := (h_weighted_bound_5 S I y δ e m low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.sqrt_eight_lambda_eta := by linarith
    have hle := hΦ.le y _ low hε fun l => homogeneous_component_preserved_under_move (h l)
    have nat_index_eq : a₁ * (2 * δ + 2 * e + S.sqrt_eight_lambda_eta) ≤ a₁ * (2 * δ + 2 * (e + S.sqrt_eight_lambda_eta)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨fin_rank_congruence, ly, dyadic_divisibility⟩ := hy
    have norm_quotient_bound : 0 ≤ A.D y := A.depth_nonnegative fin_rank_congruence
    have h_rho_bound_6 : ρ ≤ S.quadratic_fourier_condition := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h_pow_bound_6 : 2 ^ j * (2 * ρ) ≤ S.quadratic_fourier_condition := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have local_cont_diff_congruence : 2 ^ j * ((2 * D + S.entropy_bound_m) + S.entropy_bound_m) ≤ S.data_structure_height_bounds_and_theta_series_approximation := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.entropy_bound_m) + S.entropy_bound_m) = 2 ^ (j + 1) * (D + S.entropy_bound_m) := by ring
      rw [e2]; exact hD
    have h_sum_le_height : D + S.entropy_bound_m ≤ S.data_structure_height_bounds_and_theta_series_approximation := by nlinarith
    have low : S.main_arithmetic_geometry_results y := ⟨fin_rank_congruence, ly.mono h_rho_bound_6, by linarith⟩
    obtain ⟨⟨g, hoff, tau_is_symm⟩, -⟩ := h_weighted_bound_5 S I y δ e m low hsym
    have fg : A.finite_step_range_condition (g • y) := fin_rank_congruence.sigma_fst_is_type_fn g
    have r_log_bound : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • y) ρ := measure_minkowski_constructions.asymptotic_bounds_and_scaling.group_action_preserves_predicate ly g
    have Dg : A.D (g • y) = A.D y := A.degree_invariant_under_torsor g fin_rank_congruence
    have main_arith_result : S.main_arithmetic_geometry_results (g • y) := ⟨fg, r_log_bound.mono h_rho_bound_6, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low main_arith_result
    have hb := hΦ.box y (g • y) low main_arith_result
    have hi := hΦ.inv g y hoff low
    have binomial_gap_polynomial : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box r_log_bound
    have h_structure : A.D (y ⊞₂ g • y) ≤ 2 * D + S.entropy_bound_m := by linarith
    have coroot_commutes_with_other_e : 0 ≤ 2 * e + S.sqrt_eight_lambda_eta := by linarith
    have h_delta_prime_bound : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.sieve_constant + ((j : ℝ) + 1) * S.sieve_constant < S.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + S.entropy_bound_m) (√2 * δ) (2 * e + S.sqrt_eight_lambda_eta) (m + S.sieve_constant)
      ⟨fin_rank_congruence.box fg, binomial_gap_polynomial, h_structure⟩ h_pow_bound_6 local_cont_diff_congruence tau_is_symm h_delta_prime_bound coroot_commutes_with_other_e hm'
    rw [sqrt_two_power_identity] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := normed_smul_metric_space.hermitian_norm y.shift_by_neg_mean
    have hY : 0 ≤ Y := normed_smul_metric_space.sup_det_nonneg _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have nat_index_eq : (a₀ + j * a') * normed_smul_metric_space.hermitian_norm (y ⊞₂ g • y).shift_by_neg_mean ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (scalar_shift_norm_bound g y) hc
    have pair_two_eq_add : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
