import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.E (bounded_prime_predicate transformed_process)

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

theorem main_result_81 : implication_j := by
  intro lattice logarithmic_height_inequality_diophantine_approximation_main_5 A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.filter_add_step q).atom_2 (R.scaled_y0 q m) = 0 := ((A.filter_add_step q).g_lipschitz_and_bilinear_bound _ 0).2.1
  have iterated_power_tower_bounded_height_finiteness := K.S.f_prime_additive.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := iterated_power_tower_bounded_height_finiteness.box q (R.scaled_y0 q m) y z K.S.cubic_rational_function_identity hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := main_filtration_bound_sieve_bilinear_intersection_axioms.log_linear_bound_by_quadratic K.S.f_prime_additive.nonneg K.S.one_le
    have filter_eval_clear_denominator := hK.entropy_bound_m
    simp only [algebraic_cocycle_data.entropy_bound_m] at filter_eval_clear_denominator
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, h_aeval_eq_13⟩ := hg
    have one_point_weighted_sum_probabilistic_independence_bounds : transformed_process g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => probabilistic_independence_bounds.Renaming.renaming_fixes_independent_probabilistic_independence_bounds h_aeval_eq_13 hdisj.symm (R.depends_on_inl x.1 x.2)
    have h_weyl_norm : bounded_prime_predicate (transformed_process g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [one_point_weighted_sum_probabilistic_independence_bounds]
      have h0 : bounded_prime_predicate (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [bounded_prime_predicate, probabilistic_independence_bounds.probability_x]
      exact h0.trans hK.normalized_squared_norm.1.le
    have hd := hfix g h_weyl_norm
    have e1 := (iterated_power_tower_bounded_height_finiteness.inv q g (g⁻¹ • R.scaled_y0 q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (iterated_power_tower_bounded_height_finiteness.minimizer_stability q (g⁻¹ • R.scaled_y0 q m) (R.scaled_y0 q m) ((A.degree_scalar_mul_add_log q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.scaled_y0 q m) (R.scaled_y0 q m) = dist (g • R.scaled_y0 q m) (R.scaled_y0 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have h_log_inverse_eq : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ p_adic_norm_formula y.is_rat_of := dist_nonneg
    have positive_definite_lattice_reduction_holds : 0 ≤ K.scaled_lambda 60 := (hK.w_pos 60).le
    have m_ge_three : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 13) (by norm_num)
      have hL := hK.q_pow_thirteen_times_l_equals_j
      have hLp := hK.L_pos
      have h_three_kl_le : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.span_inclusion.1]
    have reduce_polynomial_identity_to_S : Real.log ((q : ℕ) : ℝ) * (p_adic_norm_formula y.is_rat_of * dist (g⁻¹ • R.scaled_y0 q m) (R.scaled_y0 q m)) ≤
        K.scaled_lambda 60 * K.J * p_adic_norm_formula y.is_rat_of := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (p_adic_norm_formula y.is_rat_of * dist (g • R.scaled_y0 q m) (R.scaled_y0 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (p_adic_norm_formula y.is_rat_of * (m * (3 * K.scaled_lambda 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) h_log_inverse_eq
        _ = K.scaled_lambda 60 * p_adic_norm_formula y.is_rat_of * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.scaled_lambda 60 * p_adic_norm_formula y.is_rat_of * K.J := mul_le_mul_of_nonneg_left m_ge_three (mul_nonneg positive_definite_lattice_reduction_holds hn)
        _ = K.scaled_lambda 60 * K.J * p_adic_norm_formula y.is_rat_of := by ring
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := logarithmic_height_inequality_diophantine_approximation_main_5 K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.D_nonneg_witness_weighted_valuation hy.1
    simp only [masking_structure.dual_weighted_def]
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
