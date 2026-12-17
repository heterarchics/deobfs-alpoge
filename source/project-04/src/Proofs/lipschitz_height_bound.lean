import Proofs.sum_sq_norms_properties

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace height_bound_lipschitz

private theorem height_bound_on_ball {n : ℕ} {ξ w : complex_vector_main_multivariable_approximation n} (hw : w ∈ ball ξ 2) :
    1 + squared_norm_sum_main_multivariable_approximation w ≤ (8 * n + 2) * (1 + squared_norm_sum_main_multivariable_approximation ξ) := by
  have h1 := variance_triangle_inequality ξ (w - ξ)
  have h2 := quadratic_form_le_card_norm_sq (w - ξ)
  have h3 : ‖w - ξ‖ ^ 2 ≤ 2 ^ 2 := by
    gcongr
    exact (mem_ball_iff_norm.1 hw).le
  rw [add_sub_cancel] at h1
  rw [Fintype.card_fin] at h2
  have h4 : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [cone_squared_norm_nonnegativity ξ, mul_nonneg h4 (cone_squared_norm_nonnegativity ξ), mul_le_mul_of_nonneg_left h3 h4]

theorem mv_polynomial_lipschitz_height {n : ℕ} (Δ : MvPolynomial (Fin n) ℂ) : ∃ K > (0 : ℝ), ∀ ξ ζ : complex_vector_main_multivariable_approximation n, ‖ζ - ξ‖ ≤ 1 →
    ‖MvPolynomial.eval ζ Δ - MvPolynomial.eval ξ Δ‖ ≤ K * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ Δ.totalDegree * ‖ζ - ξ‖ := by
  obtain ⟨C, hC, hb⟩ := polynomial_eval_growth_bound_discriminant_height_main Δ
  refine ⟨C * (8 * n + 2) ^ Δ.totalDegree, by positivity, fun ξ ζ hζ => ?_⟩
  have key : ∀ w ∈ ball ξ 2,
      ‖MvPolynomial.eval w Δ‖ ≤ C * (8 * n + 2) ^ Δ.totalDegree * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ Δ.totalDegree := by
    intro w hw
    rw [mul_assoc, ← mul_pow]
    refine (hb w).trans ?_
    have h0 := one_plus_sum_sq_norms_pos w
    gcongr
    exact height_bound_on_ball hw
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (c := ξ) (z := ζ) (R₁ := 2)
    (R₂ := 2 * (C * (8 * n + 2) ^ Δ.totalDegree * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ Δ.totalDegree))
    (multivariate_polynomial_differentiable Δ).differentiableOn (fun w hw => by
      rw [mem_closedBall_iff_norm]
      linarith [norm_sub_le (MvPolynomial.eval w Δ) (MvPolynomial.eval ξ Δ), key w hw,
        key ξ (mem_ball_self two_pos)]) (mem_ball_iff_norm.2 (by linarith))
  simpa [dist_eq_norm] using h

end height_bound_lipschitz

theorem main_result_45 : exp_dominance_condition := by
  intro n Δ
  obtain ⟨C, hC, hb⟩ := polynomial_eval_growth_bound_discriminant_height_main Δ
  obtain ⟨K, hK, hL⟩ := height_bound_lipschitz.mv_polynomial_lipschitz_height Δ
  refine ⟨min C⁻¹ (2 * K)⁻¹, by positivity, fun ξ => ?_⟩
  have hN : 0 < (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ Δ.totalDegree := pow_pos (one_plus_sum_sq_norms_pos ξ) _
  have h1 : min C⁻¹ (2 * K)⁻¹ * ‖MvPolynomial.eval ξ Δ‖ ≤ (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ Δ.totalDegree :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans ((inv_mul_le_iff₀ hC).2 (hb ξ))
  refine ⟨h1, fun ζ hζ => ?_⟩
  rw [mem_closedBall_iff_norm] at hζ
  have h2 := hL ξ ζ (hζ.trans ((div_le_one hN).2 h1))
  have h3 := ((le_div_iff₀ hN).1 hζ).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  rw [le_inv_mul_iff₀ (by positivity)] at h3
  linarith

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
