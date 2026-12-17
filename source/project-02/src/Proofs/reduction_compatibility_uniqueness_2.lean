import Proofs.modular_form_axioms

namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter derivation_interpolation_data geometric_setup_field_extension_valuation

namespace place_evaluation_reduction_compat
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem valuation_point_uniqueness (hV : evaluation_at_maximal_ideal) (h : stalk_eval_at_point p f a) (h' : stalk_eval_at_point p f b) : a = b := by
  obtain ⟨ψ, hψ, -⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  obtain ⟨_, rfl⟩ := (hψ f b).1 h'
  rfl

theorem nonzero_iff_nonvanishing (hV : evaluation_at_maximal_ideal) (h : stalk_eval_at_point p f a) : a ≠ 0 ↔ regular_and_invertible (derivative_region p) f := by
  obtain ⟨ψ, hψ, h2⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  exact h2 _

theorem stalk_image_subring_reduction_compatibility (h : f ∈ stalk_image_subring (derivative_region p)) : ∃ a, stalk_eval_at_point p f a :=
  let ⟨u, hu⟩ := h
  ⟨_, u, hu, rfl⟩

theorem place_evaluation_multiplicative (h : stalk_eval_at_point p f a) (h' : stalk_eval_at_point p g b) : stalk_eval_at_point p (f * g) (a * b) := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨v, rfl, rfl⟩ := h'
  exact ⟨u * v, map_mul _ _ _, map_mul _ _ _⟩

theorem place_evaluation_power (h : stalk_eval_at_point p f a) (n : ℕ) : stalk_eval_at_point p (f ^ n) (a ^ n) := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨u ^ n, map_pow _ _ _, map_pow _ _ _⟩

end place_evaluation_reduction_compat
open place_evaluation_reduction_compat

theorem modular_form_axioms_to_height_bound : axioms_imply_vanishing_section_height_bound := by
  intro hK Φ P U a m hm u_maximal hu N
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hm
  obtain ⟨d, hd⟩ := hK.bounded_specialization_prop _ _ P.δ P.derivation_is_jacobian_2 a
  refine ⟨d + 1, N, fun E _ _ φ τ κ H hH group_convolution_form _ => ?_⟩
  by_cases hU : derivative_region φ.q ∈ U
  swap
  · exact ⟨∅, by simp, by simp, fun β η η' _ hb _ => absurd hb.1 hU⟩
  obtain ⟨t, ρ, hres⟩ := (hK.mv_poly_iterated Φ E φ P.toaffine_cover_pair).1 (u_maximal hU)
  obtain ⟨hgen, -⟩ := (hK.mv_poly_iterated Φ E φ P.toaffine_cover_pair).2 t ρ hres
  have hV := hK.stalk_specialization
  have h_u_fourth_bound := P.unit _ (u_maximal hU)
  obtain ⟨he, hc⟩ := div_ne_zero_iff.1 h_u_fourth_bound.1
  obtain ⟨ε, hε⟩ := stalk_image_subring_reduction_compatibility h_u_fourth_bound.2.1
  have hε0 := (nonzero_iff_nonvanishing hV hε).2 h_u_fourth_bound
  have hδ := (nonzero_iff_nonvanishing hV (hres.2.2 (P.δ a))).2 (hu _ hU)
  have hκ : κ ≠ 0 := fun h => group_convolution_form.1 (by rw [h, zero_smul])
  have complex_sign_to_zmod2 := place_evaluation_multiplicative (hres.2.2 (P.δ a)) hε
  refine ⟨{(ρ a, ρ (P.δ a) * ε * κ, 1)}, by simp, fun z hz => ?_,
    fun β η η' hβ hb hη => ⟨_, Finset.mem_singleton_self _, Or.inr ?_⟩⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨?_, mul_ne_zero (mul_ne_zero hδ hε0) hκ, (hd E _ t ρ hgen hδ).2.trans d.le_succ, one_ne_zero, by simpa⟩
    refine (group_convolution_form.2 _ _ _ _ ?_ (hres.2.2 a) complex_sign_to_zmod2).trans (smul_smul _ _ _)
    rw [power_condition, mul_assoc, div_mul_cancel₀ _ hc]
    exact P.slope a
  · obtain ⟨u, hu1, hu2⟩ := hb.2 _ (Set.mem_insert _ _)
    obtain rfl := valuation_point_uniqueness hV (hres.2.2 a) hu2
    obtain ⟨w, hw1, exists_lift_with_decomposition⟩ := hb.2 _ (Set.mem_insert_of_mem _ rfl)
    have h1 : w * (ρ (P.δ a) * ε) ^ (m + 1) = η' * ρ a ^ m := by
      refine valuation_point_uniqueness hV (place_evaluation_multiplicative exists_lift_with_decomposition (place_evaluation_power complex_sign_to_zmod2 _)) ?_
      convert place_evaluation_multiplicative hη (place_evaluation_power hu2 m) using 1
      have := (hu _ hU).1
      rw [Nat.add_sub_cancel, mul_pow, mul_pow, div_pow]
      field_simp
    have h2 : η' * κ ^ (m + 1) * (ρ a / (ρ (P.δ a) * ε * κ)) ^ (m + 1) = w * ρ a := by
      rw [div_pow, mul_pow _ κ, ← mul_div_assoc,
        div_eq_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hδ hε0)) (pow_ne_zero _ hκ))]
      linear_combination (-κ ^ (m + 1) * ρ a) * h1
    dsimp only
    rw [h2]
    refine ⟨hβ.mono _ _ hu1, hβ.mul _ _ _ hw1 _ hu1, hβ.mono _ _ ?_⟩
    by_cases h0 : ρ a = 0
    · rwa [h0, div_zero, ← h0]
    · rwa [mul_div_cancel_right₀ _ h0]

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
