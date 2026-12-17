import Proofs.bilinear_energy_pairing
import Proofs.rank_lipschitz_modularity
import Proofs.matrix_det_submodule_weight

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.bilinear_lipschitz_energy
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space

private theorem pl_b_eq_when_zero {A : adelic_structure} (q : Nat.Primes) (T : A.M.Sub Unit) {n : A.X q}
    (hn : (A.pl q).atom_2 n = 0) : (A.pl q).b (step_function_structure_entropy_decomposition_determinant.ite_one_zero T) n = A.local_weight_at_prime q T n := by
  have e : (fun a => A.local_weight_at_prime q ((step_function_structure_entropy_decomposition_determinant.ite_one_zero T).step a) n) =
      (Set.Ioc 0 1).indicator fun _ => A.local_weight_at_prime q T n := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos T h₀, eval_top_submodule_zero_when_pl_zero q hn,
        Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [step_function_structure_entropy_decomposition_determinant.scaling_step_eq_self_unit T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [step_function_structure_entropy_decomposition_determinant.scaling_step_eq_bot_gt_one T h₁, eval_bottom_submodule_zero q n,
        Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  have fin : (Set.range (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).step).Finite := by
    refine (Set.toFinite ({⊤, T, ⊥} : Set (A.M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rcases le_or_gt a 0 with h₀ | h₀
    · simp [step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos T h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · simp [step_function_structure_entropy_decomposition_determinant.scaling_step_eq_self_unit T h₀ h₁]
    · simp [step_function_structure_entropy_decomposition_determinant.scaling_step_eq_bot_gt_one T h₁]
  rw [bilinear_form_as_integral_of_step q fin hn, e, integral_indicator_const _ measurableSet_Ioc]
  simp

private theorem pl_b_at_zero_is_zero {A : adelic_structure} (q : Nat.Primes) (n : A.X q) : (A.pl q).b 0 n = 0 := by
  have h := (A.pl q).b_scalar_linearity 0 0 (0 : A.M.F) n
  rwa [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps, normed_smul_metric_space.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem lipschitz_conditions_equivalence : lipschitz_bound_adelic := by
  intro A d q n n' hn hn'
  have nonvanishing_log_representation : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T => ?_, fun y => ?_, fun S T => ?_, fun y hy => ?_, fun y w => ?_⟩
  · have h := ring_like_structure_on_relation.pure_filter_structure.weighted_rank_lipschitz (T := (A.pl q).T) (A.approx_dual_basis q T).1 n n'
    simp only [phi_function, local_weight_at_prime]
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg nonvanishing_log_representation]
    exact mul_le_mul_of_nonneg_left h nonvanishing_log_representation
  · have h := ((A.pl q).norm_map_lipschitz_and_bilinear_bounds y 0).2.2.2.2 n n' hn hn'
    rw [pl_b_at_zero_is_zero, pl_b_at_zero_is_zero, sub_zero, sub_zero, step_function_structure_entropy_decomposition_determinant.zero_eq_zero_orthogonal_pair_lattice_steps] at h
    simp only [dual_function]
    rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_nonneg nonvanishing_log_representation, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h nonvanishing_log_representation
  · have h := ((A.pl q).norm_map_lipschitz_and_bilinear_bounds (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) (step_function_structure_entropy_decomposition_determinant.ite_one_zero T)).2.2.2.2 n chain_of_boxes.o hn (A.pl q).rank_of_zero_is_zero
    rw [(A.pl q).bilinear_form_at_zero, (A.pl q).bilinear_form_at_zero, sub_zero, sub_zero, pl_b_eq_when_zero q S hn,
      pl_b_eq_when_zero q T hn] at h
    have hc : dist (step_function_structure_entropy_decomposition_determinant.ite_one_zero S).shift_by_neg_mean (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean ≤ √(valued_lattice.join_meet_val_diff S T) := by
      refine (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (A.pl q).sub_unit_has_trivial_valuation _ _).trans_eq ?_
      rw [← step_function_structure_entropy_decomposition_determinant.squared_distance_equals_bilinear_form, Real.sqrt_sq dist_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  · have h₁ := d.depth_nonnegative hy
    have h₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((A.pl q).busemann_b_abs_bound y n)) nonvanishing_log_representation
    simp only [dual_function]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ((A.pl q).parallelogram_and_inner_product_inequality y w).1 nonvanishing_log_representation
    simp only [dual_function]
    linarith

theorem subadditivity_linearity_equivalence : subadditivity_and_linearity := by
  intro A d q n hn
  have nonvanishing_log_representation : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T c => ?_, fun C y z R hC hR successor_x cubic_polynomial_log_height_main_inequality hy hz => ?_⟩
  · have hD := d.depth_scalar_mul_exact c 0 (step_function_structure_entropy_decomposition_determinant.ite_one_zero T)
    have hb := (A.pl q).b_scalar_linearity c 0 (step_function_structure_entropy_decomposition_determinant.ite_one_zero T) n
    rw [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] at hD hb
    simp only [dual_function, phi_function, hD, hb, d.degree_of_dual_sub, pl_b_eq_when_zero q T hn]
    ring
  · have hy' : step_function_is_staircase y 1 R := bounded_iff.2 hy
    have hz' : step_function_is_staircase z 1 R := bounded_iff.2 hz
    have box := hC y z 1 R one_pos (by exact_mod_cast hR) successor_x cubic_polynomial_log_height_main_inequality hy' hz'
    rw [div_one] at box
    have col := mul_le_mul_of_nonneg_left (d.bilinear_bound_sum one_pos successor_x cubic_polynomial_log_height_main_inequality hy' hz' q n hn) nonvanishing_log_representation
    have part := (d.summable_log_times one_pos successor_x cubic_polynomial_log_height_main_inequality hy' hz').sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (nonneg_three_step_matrix_construction_2 ℓ y z)
    rw [Finset.sum_singleton] at part
    simp only [entropy_structure.joint_deficiency] at box
    simp only [mul_add, mul_sub] at col
    simp only [dual_function]
    linarith

end multivariate_polynomial_homogeneous.bilinear_lipschitz_energy
