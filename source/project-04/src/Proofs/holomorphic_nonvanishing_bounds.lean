import Proofs.discriminant_local_sections
import Proofs.normalized_eval_bounded

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {n : ℕ}

theorem mv_polynomial_nonvanishing_and_norm_bound (distance_p1X_2L : exp_dominance_condition) (Δ : MvPolynomial (Fin n) ℂ) : ∃ c > (0 : ℝ), ∃ K > (0 : ℝ),
    ∀ ξ, ∀ ζ ∈ ball ξ (c * ratio_def Δ ξ), MvPolynomial.eval ζ Δ ≠ 0 ∧ ratio_def Δ ξ ≤ K * ratio_def Δ ζ := by
  obtain ⟨c, hc, h⟩ := distance_p1X_2L n Δ
  refine ⟨c, hc, 2 * (2 * Fintype.card (Fin n) + 2) ^ (Δ.totalDegree + 1), by positivity, fun ξ ζ hζ => ?_⟩
  obtain ⟨h₁, h₂⟩ := h ξ
  have hξ := one_plus_sum_sq_norms_pos ξ
  have hζ' := one_plus_sum_sq_norms_pos ζ
  have hpos : 0 < ratio_def Δ ξ := (mul_pos_iff_of_pos_left hc).1 (pos_of_mem_ball hζ)
  have hΔ : 0 < ‖MvPolynomial.eval ξ Δ‖ := norm_pos_iff.2 ((normalized_eval_pos_iff Δ ξ).1 hpos)
  have hr : c * ratio_def Δ ξ ≤ c * ‖MvPolynomial.eval ξ Δ‖ / (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ Δ.totalDegree := by
    rw [mul_div_assoc, ratio_def]
    gcongr
    · exact one_le_one_plus_norm_bound ξ
    · exact Nat.le_succ _
  have house_one_le_one_house_function_and_theta_polynomials : ‖ζ - ξ‖ ≤ 1 :=
    ((mem_ball_iff_norm.1 hζ).le.trans hr).trans ((div_le_one (by positivity)).2 h₁)
  have half_r_s_eq : ‖MvPolynomial.eval ξ Δ‖ ≤ 2 * ‖MvPolynomial.eval ζ Δ‖ := by
    have h₃ := h₂ ζ (ball_subset_closedBall (ball_subset_ball hr hζ))
    have h₄ := norm_sub_norm_le (MvPolynomial.eval ξ Δ) (MvPolynomial.eval ζ Δ)
    rw [norm_sub_rev] at h₄
    linarith
  refine ⟨norm_pos_iff.1 (by linarith), ?_⟩
  have hw := pow_le_pow_left₀ hζ'.le (weight_close_points_bound house_one_le_one_house_function_and_theta_polynomials) (Δ.totalDegree + 1)
  rw [mul_pow] at hw
  rw [ratio_def, ratio_def, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ 2 * ‖MvPolynomial.eval ζ Δ‖ * ((2 * Fintype.card (Fin n) + 2) ^ (Δ.totalDegree + 1) *
        (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (Δ.totalDegree + 1)) := by gcongr
    _ = _ := by ring

theorem holomorphic_family_lipschitz_bound (sh : covering_basic_properties) (distance_p1X_2L : exp_dominance_condition) {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X n}
    (hU : U.valid_branch_chart) {ι : Type*} [Finite ι] {F : ι → X → ℂ} (hF : ∀ i, U.polynomial_growth_holomorphic (F i)) :
    ∃ a : ℕ, ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ξ r σ, U.local_section (ball ξ r) σ → r ≤ c * ratio_def U.Δ ξ →
      ∀ i, ∀ ζ ∈ ball ξ r, ratio_def U.Δ ξ ^ a * ‖F i (σ ζ) - F i (σ ξ)‖ ≤ C * ‖ζ - ξ‖ := by
  obtain ⟨c, hc, K, hK, h_alg_map_in_e⟩ := mv_polynomial_nonvanishing_and_norm_bound distance_p1X_2L U.Δ
  obtain ⟨b, C, hC, hb⟩ := finite_family_uniform_bound_covering_map_analytic_foundations hF
  refine ⟨b + 1, c, hc, 2 * (K ^ b * C) / c, by positivity, fun ξ r σ hσ hr i ζ hζ => ?_⟩
  have hξ : ξ ∈ ball ξ r := mem_ball_self (pos_of_mem_ball hζ)
  have hs : ball ξ r ⊆ ball ξ (c * ratio_def U.Δ ξ) := ball_subset_ball hr
  have hρ : 0 < ratio_def U.Δ ξ := (mul_pos_iff_of_pos_left hc).1 (pos_of_mem_ball (hs hζ))
  obtain ⟨h_sigma_property, hpq_result⟩ := hσ.2.2 ξ hξ
  obtain ⟨τ, hτ, e⟩ := section_extension_over_convex_open_set sh hU isOpen_ball (convex_ball ξ (c * ratio_def U.Δ ξ))
    (fun z hz => (h_alg_map_in_e ξ z hz).1) h_sigma_property (hpq_result.symm ▸ hs hξ)
  rw [hpq_result] at e
  have heq : EqOn τ σ (ball ξ r) :=
    sections_agree_on_preconnected_set sh hU (analytic_on_subset_covering_map_analytic_foundations hτ isOpen_ball hs) hσ (convex_ball ξ r).isPreconnected hξ e
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ z ∈ ball ξ (c * ratio_def U.Δ ξ), ratio_def U.Δ ξ ^ b * ‖F i (τ z)‖ ≤ K ^ b * C := fun z hz => by
    have h₁ := hb i (τ z) (hτ.2.2 z hz).1
    rw [(hτ.2.2 z hz).2] at h₁
    calc _ ≤ (K * ratio_def U.Δ z) ^ b * ‖F i (τ z)‖ := by gcongr; exact (h_alg_map_in_e ξ z hz).2
      _ = K ^ b * (ratio_def U.Δ z ^ b * ‖F i (τ z)‖) := by ring
      _ ≤ _ := by gcongr
  have hmaps : MapsTo (F i ∘ τ) (ball ξ (c * ratio_def U.Δ ξ))
      (closedBall ((F i ∘ τ) ξ) (2 * (K ^ b * C) / ratio_def U.Δ ξ ^ b)) := fun z hz => by
    rw [mem_closedBall_iff_norm, le_div_iff₀' (by positivity)]
    calc _ ≤ ratio_def U.Δ ξ ^ b * (‖F i (τ z)‖ + ‖F i (τ ξ)‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith [homogeneous_poly_eval_bound_galois_valuation_analytic_structure z hz, homogeneous_poly_eval_bound_galois_valuation_analytic_structure ξ (hs hξ)]
  have key := Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hF i).1 _ _ hτ) hmaps (hs hζ)
  simp only [Function.comp_apply, dist_eq_norm, heq hζ, e] at key
  calc _ ≤ ratio_def U.Δ ξ ^ (b + 1) * (2 * (K ^ b * C) / ratio_def U.Δ ξ ^ b / (c * ratio_def U.Δ ξ) * ‖ζ - ξ‖) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
