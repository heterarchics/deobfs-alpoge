module
public import Proofs.nullstellensatz_modular_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial NumberField Height Module

private lemma Cone.bounded_size_condition.cone_property_upward_closed_gaussian_theta_transformations_2 {𝒞 : Cone} {s N : ℕ} (h : 𝒞.bounded_size_condition s)
    (hsN : s ≤ N) : 𝒞.bounded_size_condition N := by
  have morphism_evaluation_at_points : (s : ℤ) ≤ N := by exact_mod_cast hsN
  obtain ⟨coeff_invert_map, q, h_deformation, hcard, h_subspace_bound_2, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, h_separation_6⟩ := h
  refine ⟨coeff_invert_map, q, h_deformation, hcard.trans hsN,
    fun G hG => ⟨(h_subspace_bound_2 G hG).1.trans hsN, fun a => ((h_subspace_bound_2 G hG).2 a).trans morphism_evaluation_at_points⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hsN, fun k =>
      ⟨((hq y).2.2.2 k).1.trans hsN, fun a => (((hq y).2.2.2 k).2 a).trans morphism_evaluation_at_points⟩⟩,
    hθ.trans hsN, hη.trans hsN, hΦ.trans hsN, hA.trans hsN, fun y => (hwt y).trans hsN,
    hk.trans hsN, fun f => ⟨(hW f).1.trans hsN, fun a => ((hW f).2 a).trans morphism_evaluation_at_points⟩,
    fun α => ⟨(hΔ α).1.trans hsN, fun a => ((hΔ α).2 a).trans morphism_evaluation_at_points⟩,
    fun α i => ⟨(h_separation_6 α i).1.trans hsN, fun a => ((h_separation_6 α i).2 a).trans morphism_evaluation_at_points⟩⟩

private lemma Cone.bounded_size_condition.cone_k1_lower_bound {𝒞 : Cone} {s : ℕ} (h : 𝒞.bounded_size_condition s) : 𝒞.k₁ ≤ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -, -, -⟩ := h
  exact hk

private lemma nat_to_real_arithmetic_identity (g : ℕ) (hg : 2 ≤ g) :
    ((g * dimension_formula_g g - 2 : ℕ) : ℝ) = (g : ℝ) * dimension_formula_g g - 2 := by
  have h2 : 2 ≤ g * dimension_formula_g g := by
    have : 1 ≤ dimension_formula_g g := by unfold dimension_formula_g; omega
    nlinarith
  push_cast [h2]
  ring

private lemma natural_number_upper_bounds (G g k : ℕ) (hk : k ≤ G) :
    G ≤ G + g + g * G + 1 ∧ g ≤ G + g + g * G + 1 ∧ g * k - 2 ≤ G + g + g * G + 1 := by
  have : g * k ≤ g * G := Nat.mul_le_mul_left g hk
  refine ⟨by omega, by omega, by omega⟩

theorem bounded_property_from_cone_gaussian_theta_transformations_2 : bounded_property_from_cone_gaussian_theta_transformations_3 := by
  intro G M₀ F C hθ hS hA hR g hg
  obtain ⟨hpos, sum_in_module⟩ := hθ g hg
  refine ⟨hpos, fun M hM hdvd n => ?_⟩
  obtain ⟨𝒞, b, hbG, height_product_bound, hsize, h_witness_22⟩ := sum_in_module M hM hdvd
  have hg0 : 0 < g := by omega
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
    hA 𝒞 g M (G (g + M)) height_product_bound hsize τ hτ h_extra_57 L (i.comp (algebraMap L L')) y hy'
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
  have h_deriv_degree_le : finrank ℚ L'' ≤ F (G (g + M)) * d := by
    rw [h_aux_3, mul_comm (F (G (g + M)))]
    exact Nat.mul_le_mul_left _ total_coeff_degree
  have height_of_finite_family_nonneg : y ∘ theta_equiv ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (theta_equiv.symm a)
    simpa using this
  have hk : dimension_formula_g g ≤ G (g + M) := height_product_bound.1 ▸ hsize.cone_k1_lower_bound
  obtain ⟨h1, h2, h3⟩ := natural_number_upper_bounds (G (g + M)) g (dimension_formula_g g) hk
  have hB := hS 𝒞 g (g * dimension_formula_g g - 2) b (G (g + M) + g + g * G (g + M) + 1)
    (fun _ => G (g + M)) (hsize.cone_property_upward_closed_gaussian_theta_transformations_2 h1) hg0 h2 h3 (hbG.trans h1) h_witness_22
    (F (G (g + M)) * d) n h1 L L'' h_deriv_degree_le (y ∘ theta_equiv) y'' hrel hΔ height_of_finite_family_nonneg
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  set K : ℝ := (C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n : ℝ) with hK
  have normalized_log_height : normalized_log_height_gaussian_theta_transformations_3 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * normalized_log_height_gaussian_theta_transformations_3 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have h_finrank_pos_9 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [normalized_log_height, h_aux_3]
    push_cast
    field_simp
  rw [← h_normalized_height_eq, key]
  change _ ≤ _ + ((d * C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n : ℕ) : ℝ)
  push_cast
  rw [← hK]
  have hB' := mul_le_mul_of_nonneg_left hB finrank_pos_5.le
  have exp_nilpotent_intertiner : (d : ℝ) * ((((g * dimension_formula_g g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + K)) =
      (((g * dimension_formula_g g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y +
        g * Real.log |(discr L : ℝ)| + d * K := by
    field_simp
    ring
  rw [exp_nilpotent_intertiner, nat_to_real_arithmetic_identity g hg] at hB'
  linarith

end bounded_height_framework_2.gaussian_theta_transformations
