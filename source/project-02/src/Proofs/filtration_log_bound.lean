import Proofs.sieve_bilinear_axioms
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.E (twisted_all_steps_in_complement transformed_process)

namespace main_filtration_bound_sieve_bilinear_intersection_axioms

theorem log_linear_bound_by_quadratic {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have nonvanishing_log_representation : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left nonvanishing_log_representation hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

end main_filtration_bound_sieve_bilinear_intersection_axioms

theorem main_result_216 : implication_j := by
  intro lattice logarithmic_height_inequality_diophantine_approximation_main_5 A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.prime_subgroup q).atom_2 (R.scaled_y0 q m) = 0 := ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1
  have level_weight := K.S.f_is_additive.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := level_weight.box q (R.scaled_y0 q m) y z K.S.quadratic_fourier_condition hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := main_filtration_bound_sieve_bilinear_intersection_axioms.log_linear_bound_by_quadratic K.S.f_is_additive.nonneg K.S.one_le
    have filter_eval_clear_denominator := hK.entropy_bound_m
    simp only [algebraic_cocycle_data.entropy_bound_m] at filter_eval_clear_denominator
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, h_aeval_eq_20⟩ := hg
    have morphism_evaluation_at_points : transformed_process g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => probabilistic_independence_bounds.Renaming.renaming_fixes_disjoint h_aeval_eq_20 hdisj.symm (R.depends_on_inl x.1 x.2)
    have h_weyl_norm : twisted_all_steps_in_complement (transformed_process g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [morphism_evaluation_at_points]
      have h0 : twisted_all_steps_in_complement (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [twisted_all_steps_in_complement, probabilistic_independence_bounds.probability_x]
      exact h0.trans hK.normalized_squared_norm.1.le
    have hd := hfix g h_weyl_norm
    have e1 := (level_weight.inv q g (g⁻¹ • R.scaled_y0 q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (level_weight.realized_L_lipschitz q (g⁻¹ • R.scaled_y0 q m) (R.scaled_y0 q m) ((A.degree_scalar_mult q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.scaled_y0 q m) (R.scaled_y0 q m) = dist (g • R.scaled_y0 q m) (R.scaled_y0 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have h_log_inverse_eq : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ norm_from_origin y.shift_by_neg_mean := dist_nonneg
    have positive_definite_lattice_reduction_holds : 0 ≤ K.scaled_lambda 60 := (hK.w_pos 60).le
    have m_ge_three : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 13) (by norm_num)
      have hL := hK.q_pow_thirteen_times_l_equals_j
      have hLp := hK.L_pos
      have h_three_kl_le_2 : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.root_in_subfield.1]
    have reduce_polynomial_identity_to_S : Real.log ((q : ℕ) : ℝ) * (norm_from_origin y.shift_by_neg_mean * dist (g⁻¹ • R.scaled_y0 q m) (R.scaled_y0 q m)) ≤
        K.scaled_lambda 60 * K.J * norm_from_origin y.shift_by_neg_mean := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (norm_from_origin y.shift_by_neg_mean * dist (g • R.scaled_y0 q m) (R.scaled_y0 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (norm_from_origin y.shift_by_neg_mean * (m * (3 * K.scaled_lambda 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) h_log_inverse_eq
        _ = K.scaled_lambda 60 * norm_from_origin y.shift_by_neg_mean * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.scaled_lambda 60 * norm_from_origin y.shift_by_neg_mean * K.J := mul_le_mul_of_nonneg_left m_ge_three (mul_nonneg positive_definite_lattice_reduction_holds hn)
        _ = K.scaled_lambda 60 * K.J * norm_from_origin y.shift_by_neg_mean := by ring
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := logarithmic_height_inequality_diophantine_approximation_main_5 K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.depth_nonnegative hy.1
    simp only [masking_structure.dual_weighted_def]
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
