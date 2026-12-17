import Proofs.holomorphic_nonvanishing_bounds
import Proofs.holder_condition_properties
import Proofs.ball_volume_growth_bound

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

theorem modular_form_hypotheses_implication : prop_implication_chain_m := by
  intro mk_pair_from_group_elem sh distance_p1X_2L valuation_scalar_bound n X _ U ι _ B hU hB
  obtain ⟨a, ha, h_span_eq⟩ := holder_condition_and_growth.holder_condition_on_span valuation_scalar_bound hU hB
  refine ⟨a * n, (U.Δ.totalDegree + 1) * (a * n * 2), fun φ hφ f hf => ?_⟩
  obtain ⟨c, hc, M, hM⟩ := h_span_eq φ hφ
  obtain ⟨c₀, hc₀, _, -, sieve_nonzero_cond⟩ := mv_polynomial_nonvanishing_and_norm_bound distance_p1X_2L U.Δ
  obtain ⟨K, hK, house_pow_le_pow_house⟩ := normalized_eval_pow_dominated U.Δ ha
  obtain ⟨C, -, hC⟩ := holder_condition_and_growth.holomorphic_function_growth_bound mk_pair_from_group_elem hf M
  have hK₀ : 0 < K := one_pos.trans_le hK
  have hb : 0 < min c (c₀ / K) := lt_min hc (div_pos hc₀ hK₀)
  refine ⟨analytic_on_mul (holomorphic_pow (analytic_on_mvpolynomial_eval _) _) hf.1, fun x hx => by simp [hf.2.1 x hx],
    C / min c (c₀ / K) ^ (2 * n), fun x hx => ?_⟩
  have hρ := (normalized_eval_pos_iff U.Δ (U.p x)).2 (hU.2.1 x hx)
  have hr : 0 < min c (c₀ / K) * ratio_def U.Δ (U.p x) ^ a := mul_pos hb (pow_pos hρ a)
  have hle : min c (c₀ / K) * ratio_def U.Δ (U.p x) ^ a ≤ c₀ * ratio_def U.Δ (U.p x) :=
    calc _ ≤ c₀ / K * (K * ratio_def U.Δ (U.p x) ^ 1) :=
          mul_le_mul (min_le_right _ _) (house_pow_le_pow_house _) (pow_pos hρ a).le (div_pos hc₀ hK₀).le
      _ = _ := by field_simp
  obtain ⟨σ, hσ, e⟩ := section_extension_over_convex_open_set sh hU isOpen_ball (convex_ball _ _)
    (fun ζ hζ => (sieve_nonzero_cond _ ζ (ball_subset_ball hle hζ)).1) hx (mem_ball_self hr)
  have h := hC _ _ σ hr hσ fun ζ hζ => by
    have := hM _ _ σ hσ (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos hρ a).le) ζ hζ
    linarith [(abs_le.1 this).2]
  rw [e] at h
  have hw := pow_pos (one_plus_sum_sq_norms_pos (U.p x)) ((U.Δ.totalDegree + 1) * (a * n * 2))
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add, exp_m_alpha_eq_one_plus_p_pow_m, norm_mul, norm_pow,
    norm_eq_normalized_eval_mul, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb _), ← mul_assoc]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h hw.le)
  generalize 1 + squared_norm_sum_main_multivariable_approximation (U.p x) = w
  ring

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
