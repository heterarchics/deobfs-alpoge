import Proofs.padic_height_step_bounds
import Proofs.lattice_measure_bounds

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

theorem b_of_eq_x {A : matroid_structure_entropy_decomposition_determinant_3} (q : Nat.Primes) (T : A.M.Sub Unit) {n : A.X q} (hn : (A.pl q).atom_2 n = 0) :
    (A.pl q).b (step_function_structure_entropy_decomposition_determinant.lift_equiv T) n = A.prime_eval_at_point q T n := by
  have e : (fun a => A.prime_eval_at_point q ((step_function_structure_entropy_decomposition_determinant.lift_equiv T).step a) n) = (Set.Ioc 0 1).indicator fun _ => A.prime_eval_at_point q T n := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [step_function_structure_entropy_decomposition_determinant.step_eq_top_when_a_nonpos T h₀, valuation_annihilator_element_zero q hn, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [step_function_structure_entropy_decomposition_determinant.step_eq_self_when_a_in_zero_one T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [step_function_structure_entropy_decomposition_determinant.step_eq_bot_when_a_gt_one T h₁, b_trivial_submodule_zero q n, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  have fin : (Set.range (step_function_structure_entropy_decomposition_determinant.lift_equiv T).step).Finite := by
    refine (Set.toFinite ({⊤, T, ⊥} : Set (A.M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rcases le_or_gt a 0 with h₀ | h₀
    · simp [step_function_structure_entropy_decomposition_determinant.step_eq_top_when_a_nonpos T h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · simp [step_function_structure_entropy_decomposition_determinant.step_eq_self_when_a_in_zero_one T h₀ h₁]
    · simp [step_function_structure_entropy_decomposition_determinant.step_eq_bot_when_a_gt_one T h₁]
  rw [eval_integral_formula q fin hn, e, integral_indicator_const _ measurableSet_Ioc]
  simp

theorem prime_pl_coeff_zero {A : matroid_structure_entropy_decomposition_determinant_3} (q : Nat.Primes) (n : A.X q) : (A.pl q).b 0 n = 0 := by
  have h := (A.pl q).b_scales_linearly 0 0 (0 : A.M.F) n
  rwa [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, normed_smul_metric_space.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem analytic_cohomological_bound_assertion : iterated_tower_bounds := by
  intro A d q n n' hn hn'
  have nonvanishing_log_representation : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T => ?_, fun y => ?_, fun S T => ?_, fun y hy => ?_, fun y w => ?_⟩
  · have h := ring_like_structure_on_relation.pure_filter_structure.lipschitz_bound_on_points (T := (A.pl q).T) (A.approx_dual_basis q T).1 n n'
    simp only [epsilon_lift, prime_eval_at_point]
    rw [show d.deg T + Real.log q * (A.pl q).T.limit_under_at_top_def (A.conjugate_tau q T) n.pt.1 -
        (d.deg T + Real.log q * (A.pl q).T.limit_under_at_top_def (A.conjugate_tau q T) n'.pt.1) =
        Real.log q * ((A.pl q).T.limit_under_at_top_def (A.conjugate_tau q T) n.pt.1 - (A.pl q).T.limit_under_at_top_def (A.conjugate_tau q T) n'.pt.1) by ring,
      abs_mul, abs_of_nonneg nonvanishing_log_representation]
    exact mul_le_mul_of_nonneg_left h nonvanishing_log_representation
  · have h := ((A.pl q).g_lipschitz_and_bilinear_bound y 0).2.2.2.2 n n' hn hn'
    rw [prime_pl_coeff_zero, prime_pl_coeff_zero, sub_zero, sub_zero, step_function_structure_entropy_decomposition_determinant.norm_zero_orthogonal_pair_lattice_steps] at h
    simp only [dual_weighted_def]
    rw [show d.D y - Real.log q * (A.pl q).b y n - (d.D y - Real.log q * (A.pl q).b y n') =
        -(Real.log q * ((A.pl q).b y n - (A.pl q).b y n')) by ring, abs_neg, abs_mul, abs_of_nonneg nonvanishing_log_representation]
    exact mul_le_mul_of_nonneg_left h nonvanishing_log_representation
  · have h := ((A.pl q).g_lipschitz_and_bilinear_bound (step_function_structure_entropy_decomposition_determinant.lift_equiv S) (step_function_structure_entropy_decomposition_determinant.lift_equiv T)).2.2.2.2 n chain_of_boxes.o hn (A.pl q).rank_zero_eq_zero
    rw [(A.pl q).b_at_origin_is_zero, (A.pl q).b_at_origin_is_zero, sub_zero, sub_zero, b_of_eq_x q S hn, b_of_eq_x q T hn] at h
    have hc : dist (step_function_structure_entropy_decomposition_determinant.lift_equiv S).is_rat_of (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of ≤ √(valued_lattice.D1_lt_d S T) := by
      refine (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (A.pl q).sub_unit_trivial _ _).trans_eq ?_
      rw [← step_function_structure_entropy_decomposition_determinant.dist_sq_eq_inner, Real.sqrt_sq dist_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  · have h₁ := d.D_nonneg_witness_weighted_valuation hy
    have h₂ := (le_abs_self _).trans ((A.pl q).bilinear_form_bounded_by_norm_times_distance y n)
    have h₃ := mul_le_mul_of_nonneg_left h₂ nonvanishing_log_representation
    simp only [dual_weighted_def]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ((A.pl q).inner_product_and_distance_inequality y w).1 nonvanishing_log_representation
    simp only [dual_weighted_def]
    linarith

theorem coefficient_vanishing_assertion : irreducible_triple_structure := by
  intro A d q n hn
  have nonvanishing_log_representation : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T c => ?_, fun C y z R hC hR successor_x frobenius_lift_degree_bound_result hy hz => ?_⟩
  · have hD := d.D_smul_eq c 0 (step_function_structure_entropy_decomposition_determinant.lift_equiv T)
    have hb := (A.pl q).b_scales_linearly c 0 (step_function_structure_entropy_decomposition_determinant.lift_equiv T) n
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at hD hb
    simp only [dual_weighted_def, epsilon_lift, hD, hb, d.D_of_lifted_sub, b_of_eq_x q T hn]
    ring
  · have hy' : step_function_is_staircase y 1 R := bounded_at_one_iff.2 hy
    have hz' : step_function_is_staircase z 1 R := bounded_at_one_iff.2 hz
    have box := hC y z 1 R one_pos (by exact_mod_cast hR) successor_x frobenius_lift_degree_bound_result hy' hz'
    rw [div_one] at box
    have col := mul_le_mul_of_nonneg_left (d.bilinear_form_subadditivity_height_and_prime_bounds one_pos successor_x frobenius_lift_degree_bound_result hy' hz' q n hn) nonvanishing_log_representation
    have part := (d.summable_log_bilinear one_pos successor_x frobenius_lift_degree_bound_result hy' hz').sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (nonneg_three_step_matrix_construction_2 ℓ y z)
    rw [Finset.sum_singleton] at part
    simp only [entropy_structure.joint_deficiency] at box
    simp only [mul_add, mul_sub] at col
    simp only [dual_weighted_def]
    linarith

end bounded_height_framework.E.global_zeta_properties
