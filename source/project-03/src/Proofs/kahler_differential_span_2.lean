module
public import Proofs.valuation_weight_link

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_height_one_bounds

theorem kaehler_differential_exterior_power_span_valuation_height_one_bounds_3 : kaehler_differential_exterior_power_span_valuation_height_one_bounds_2 := by
  intro L K _ _ _ g O T h_deformation h_intro_var_30 c ω ⟨n, a, u, ha, hω⟩
  classical
  have h_unit_decomposition : ∀ v : Kˣ, ∃ b : Fin g → K, (∀ i, b i ∈ O) ∧
      (v : K)⁻¹ • KaehlerDifferential.D L K (v : K) = ∑ i, b i • KaehlerDifferential.D L K (T i) := by
    intro v
    obtain ⟨c₀, hc₀, h1, h2⟩ := h_intro_var_30 v v.ne_zero
    obtain ⟨b, hb, hD⟩ := h_deformation _ h1
    refine ⟨fun i => algebraMap L K c₀ / v * b i, fun i => mul_mem h2 (hb i), ?_⟩
    have boolean_component_weight : (v : K) = algebraMap L K c₀ * ((v : K) / algebraMap L K c₀) := (mul_div_cancel₀ _ hc₀).symm
    have h_etale_chart : KaehlerDifferential.D L K (v : K) =
        algebraMap L K c₀ • KaehlerDifferential.D L K ((v : K) / algebraMap L K c₀) := by
      conv_lhs => rw [boolean_component_weight]
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
    rw [h_etale_chart, hD, smul_smul, Finset.smul_sum]
    simp only [smul_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, mul_comm (algebraMap L K c₀)]
  choose B hB h_bound_exponent_eq using fun j i => h_unit_decomposition (u j i)
  have det_bound_divisibility : ∀ j, (Matrix.of (B j)).det ∈ O := by
    intro j
    rw [Matrix.det_apply]
    exact sum_mem fun σ _ => by
      rw [Units.smul_def]
      exact zsmul_mem (prod_mem fun i _ => hB j (σ i) i) _
  refine ⟨∑ j, a j * (Matrix.of (B j)).det, sum_mem fun j _ => mul_mem (ha j) (det_bound_divisibility j), ?_⟩
  rw [hω]
  congr 1
  simp_rw [h_bound_exponent_eq, exterior_power_matrix_det, smul_smul, Finset.sum_smul]

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_height_one_bounds
