import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.compatible_shift_sequences

theorem log_linear_bound_by_quadratic {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have nonvanishing_log_representation : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left nonvanishing_log_representation hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

theorem main_result_81 : implication_j_prop := by
  intro trivial_opaque_structure_instance lattice A d n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, hlip⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.pl q).atom_2 (R.frame_point_map q m) = 0 := ((A.pl q).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1
  have t1 := trivial_opaque_structure_instance.exact.t1
  have t2 := trivial_opaque_structure_instance.exact.t2
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := trivial_opaque_structure_instance.exact.bound_on_bind_one_pow_lie_lattice_entry_bounds
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := (bound_on_bind_one_pow_lie_lattice_entry_bounds A d q (R.frame_point_map q m) hvol).2 K.S.c₀ y z K.S.cubic_rational_function_identity K.S.hA.box K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := log_linear_bound_by_quadratic K.S.hA.nonneg K.S.one_le
    have filter_eval_clear_denominator := hK.entropy_bound_m
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, h_aeval_eq_10⟩ := hg
    have morphism_evaluation_at_points : transformed_process g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl :=
      funext fun x => probabilistic_independence_bounds.Renaming.renaming_fixes_disjoint h_aeval_eq_10 hdisj.symm (R.depends_on_inl x)
    have h_weyl_norm : exists_nonvanishing_homogeneous (transformed_process g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [morphism_evaluation_at_points]
      have h0 : exists_nonvanishing_homogeneous (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 := by simp [exists_nonvanishing_homogeneous, probabilistic_independence_bounds.probability_x]
      exact h0.trans hK.normalized_squared_norm.1.le
    have hd := hfix g h_weyl_norm
    have e1 := (t1 A d q g (g⁻¹ • R.frame_point_map q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (t2 A d q (g⁻¹ • R.frame_point_map q m) (R.frame_point_map q m) ((A.degree_scalar_mult q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.frame_point_map q m) (R.frame_point_map q m) = dist (g • R.frame_point_map q m) (R.frame_point_map q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have h_log_inverse_eq : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ norm_from_origin y.shift_by_neg_mean := dist_nonneg
    have positive_definite_lattice_reduction_holds : 0 ≤ K.scaled_lambda 60 := (hK.w_pos 60).le
    have m_ge_three : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hK.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 13) (by norm_num)
      have hL := hK.q_pow_thirteen_times_l_equals_j
      have hLp := hK.L_pos
      have h_three_kl_le : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.root_in_subfield.1]
    have reduce_polynomial_identity_to_S : Real.log ((q : ℕ) : ℝ) * (norm_from_origin y.shift_by_neg_mean * dist (g⁻¹ • R.frame_point_map q m) (R.frame_point_map q m)) ≤
        K.scaled_lambda 60 * K.J * norm_from_origin y.shift_by_neg_mean := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (norm_from_origin y.shift_by_neg_mean * dist (g • R.frame_point_map q m) (R.frame_point_map q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (norm_from_origin y.shift_by_neg_mean * (m * (3 * K.scaled_lambda 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) h_log_inverse_eq
        _ = K.scaled_lambda 60 * norm_from_origin y.shift_by_neg_mean * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.scaled_lambda 60 * norm_from_origin y.shift_by_neg_mean * K.J := mul_le_mul_of_nonneg_left m_ge_three (mul_nonneg positive_definite_lattice_reduction_holds hn)
        _ = K.scaled_lambda 60 * K.J * norm_from_origin y.shift_by_neg_mean := by ring
    have aeval_homogeneous_scaling_span_integrality_transcendence : g • y = A.toadmissible_structure_entropy_decomposition_determinant.to_mv_poly_unit g y := rfl
    rw [aeval_homogeneous_scaling_span_integrality_transcendence, e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y hy
    have h4 := (t2 A d q (R.frame_point_map q m) (R.frame_point_map q m) hvol hvol).2.2.2.1 y hy.1
    have hn : 0 ≤ norm_from_origin y.shift_by_neg_mean := dist_nonneg
    calc -dual_weighted_def d q (R.frame_point_map q m) y ≤ Real.log ((q : ℕ) : ℝ) * dist (R.frame_point_map q m) chain_of_boxes.o * norm_from_origin y.shift_by_neg_mean := h4
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J * norm_from_origin y.shift_by_neg_mean := mul_le_mul_of_nonneg_right hlip hn

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
