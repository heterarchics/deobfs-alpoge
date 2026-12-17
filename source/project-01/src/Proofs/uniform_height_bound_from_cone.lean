module
public import Proofs.cone_height_transfer
public import Proofs.gaussian_theta_height_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial NumberField Height Module

private lemma nat_real_cast_identity (g : ℕ) (hg : 2 ≤ g) :
    ((g * dimension_formula_g g - 2 : ℕ) : ℝ) = (g : ℝ) * dimension_formula_g g - 2 := by
  have h2 : 2 ≤ g * dimension_formula_g g := by
    have : 1 ≤ dimension_formula_g g := by unfold dimension_formula_g; omega
    nlinarith
  push_cast [h2]
  ring

theorem uniform_height_bound_from_cone_hypotheses (hθ : cone_main_hypothesis) (hS : cone_has_uniform_linear_bound)
    (hA : cone_transfer_property_gaussian_theta_transformations) (hR : spans_equal_under_embedding_gaussian_theta_transformations_2) : uniform_height_bound_existence_gaussian_theta_transformations_3 := by
  intro g hg
  obtain ⟨M₀, h_continuous_bound, sum_in_module⟩ := hθ g hg
  refine ⟨M₀, h_continuous_bound, fun M hM hdvd ε hε => ?_⟩
  obtain ⟨𝒞, b, height_product_bound, h_witness_22⟩ := sum_in_module M hM hdvd
  obtain ⟨D, hD⟩ := hA 𝒞 g M height_product_bound
  have hg0 : 0 < g := by omega
  have hC : ∀ d : ℕ, ∃ C : ℝ,
      𝒞.algebraic_height_bounds_2 g (g * dimension_formula_g g - 2) (D * d) ε fun D _ => g * D + C :=
    fun d => hS 𝒞 g (g * dimension_formula_g g - 2) b hg0 h_witness_22 (D * d) ε hε
  choose C range_bdd_above using hC
  refine ⟨fun d => d * C d, ?_⟩
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨decomp_result, h_second_component, value, c, hc, complex_sign_to_zmod2⟩ := height_product_bound.2
  obtain ⟨-, -, ⟨f₀, hf₀⟩, h_sign_zmod2_2⟩ := complex_sign_to_zmod2 τ hτ
  have h_extra_57 : ∃ f, extended_frame_determinant M τ f ≠ 0 := by
    refine ⟨h_second_component f₀, fun h => hf₀ ?_⟩
    rw [h_sign_zmod2_2 f₀, h, mul_zero]
  have hy' : proportional_to_embedding (i.comp (algebraMap L L')) (theta_series_zero_linear_term M τ) y := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ]; rfl⟩
  obtain ⟨L'', _, _, _, i'', theta_equiv, phi_equiv_frame, y'', κ, hi'', total_coeff_degree, hκ, hy0, hrel, hΔ, hW⟩ :=
    hD τ hτ h_extra_57 L (i.comp (algebraMap L L')) y hy'
  obtain ⟨h_decomposed, mul_le_scaled_5⟩ := hw
  have ne_zero_2 : h_decomposed ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := h_extra_57
    exact hf (by rw [mul_le_scaled_5]; simp)
  set w₁ : 𝒞.Φ → L'' := fun f => aeval (𝒞.cone_combined_map (y ∘ theta_equiv) y'') (𝒞.W f) with hw₁
  have h_normalized_height_eq : normalized_log_height_gaussian_theta_transformations_3 L w₁ = normalized_log_height_gaussian_theta_transformations_3 L w := by
    refine hR L L'' L' 𝒞.Φ (Frame g M) i'' i phi_equiv_frame w₁ w (κ * h_decomposed) hi'' (mul_ne_zero hκ ne_zero_2) ?_
    intro f
    rw [hw₁, hW f, mul_le_scaled_5]
    simp [mul_assoc]
  set d := finrank ℚ L with hd
  have finrank_pos_5 : (0 : ℝ) < d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have h_aux_3 : finrank ℚ L'' = d * finrank L L'' := (Module.finrank_mul_finrank ℚ L L'').symm
  have h_deriv_degree_le : finrank ℚ L'' ≤ D * d := by
    rw [h_aux_3, mul_comm D]
    exact Nat.mul_le_mul_left _ total_coeff_degree
  have height_of_finite_family_nonneg : y ∘ theta_equiv ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (theta_equiv.symm a)
    simpa using this
  have hB := range_bdd_above d L L'' h_deriv_degree_le (y ∘ theta_equiv) y'' hrel hΔ height_of_finite_family_nonneg
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  have normalized_log_height : normalized_log_height_gaussian_theta_transformations_3 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * normalized_log_height_gaussian_theta_transformations_3 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have h_finrank_pos_9 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [normalized_log_height, h_aux_3]
    push_cast
    field_simp
  rw [← h_normalized_height_eq, key]
  change _ ≤ _ + (d : ℝ) * C d
  have hB' := mul_le_mul_of_nonneg_left hB finrank_pos_5.le
  have exp_nilpotent_intertiner : (d : ℝ) * ((((g * dimension_formula_g g - 2 : ℕ) : ℝ) + ε) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + C d)) =
      (((g * dimension_formula_g g - 2 : ℕ) : ℝ) + ε) * logHeight y + g * Real.log |(discr L : ℝ)| +
        d * C d := by
    field_simp
    ring
  rw [exp_nilpotent_intertiner, nat_real_cast_identity g hg] at hB'
  linarith

end bounded_height_framework_2.gaussian_theta_transformations
