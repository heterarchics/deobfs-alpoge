import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.laurent_coefficient_valuation.laurent_coefficient_valuation_ring

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F)

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem newton_polygon_vanishing {z x : F} {i : ℤ} (hi : i < P.to_fin_conversion x) : P.basis_enum z i x = 0 := by
  unfold valuation_subring_data_reduced_basis_valuation.basis_enum
  simp [hi]

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem laurent_coeff_equals_expansion {z : F} (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.transition_sum_vanishes z f)
    (x : F) (i : ℤ) : (φ x).coeff i = P.basis_enum z i x := by
  have hb : BddBelow (Function.support fun j => P.basis_enum z j x) := by
    refine ⟨P.to_fin_conversion x, fun j hj => ?_⟩
    by_contra h
    exact hj (newton_polygon_vanishing P (not_le.mp h))
  have support_is_pwo : (Function.support fun j => P.basis_enum z j x).IsPWO := hb.isWF.isPWO
  rw [hφ x]
  unfold valuation_subring_data_reduced_basis_valuation.transition_sum_vanishes
  simp [support_is_pwo]

theorem mem_R_iff_zero (hO : coefficient_nonvanishing_at_order) (h_integral : valuation_ring_characterization_reduced_basis_valuation) {z : F} (hz : P.to_fin_conversion z = 1)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.transition_sum_vanishes z f) (x : F) :
    x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0 := by
  rw [h_integral k F P x]
  constructor
  · rintro (h | h) i hi
    · rw [h, map_zero, HahnSeries.coeff_zero]
    · rw [laurent_coeff_equals_expansion P φ hφ]
      exact newton_polygon_vanishing P (by omega)
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · refine Or.inr (not_lt.mp fun hlt => (hO k F P z x hz hx).2 ?_)
      rw [← laurent_coeff_equals_expansion P φ hφ]
      exact h _ hlt

private noncomputable def derivation_int_lift (D : Derivation k F F) : Derivation ℤ F F :=
  Derivation.mk' D.toLinearMap.toAddMonoidHom.toIntLinearMap fun a b => D.leibniz a b

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem derivation_int_lift_eval (D : Derivation k F F) (x : F) :
    derivation_int_lift D x = D x := rfl

theorem exists_frame_derivative (hD : derivation_coefficient_formula_reduced_basis_valuation) {z : F} (hz : P.to_fin_conversion z = 1)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.transition_sum_vanishes z f) (Φ : Frame k F) :
    ∃ δ : Derivation k F F, δ z = 1 ∧ (∀ w ∈ P.R, δ w ∈ P.R) ∧ ∀ h, Φ.D h / Φ.D z = δ h := by
  have h_coeff_zero_eq : ∀ j : ℤ, P.basis_enum z j (0 : F) = 0 := fun j => by
    rw [← laurent_coeff_equals_expansion P φ hφ, map_zero, HahnSeries.coeff_zero]
  have hDz : Φ.D z ≠ 0 := by
    intro h0
    have hb : ∀ c : k, derivation_int_lift Φ.D (algebraMap k F c) =
        algebraMap k F ((0 : Derivation ℤ k k) c) := fun c => by
      rw [derivation_int_lift_eval, Derivation.map_algebraMap, Derivation.zero_apply, map_zero]
    have h := (hD k F P z (derivation_int_lift Φ.D) 0 hz hb).2 Φ.x 0
    rw [derivation_int_lift_eval, Φ.hD, derivation_int_lift_eval, h0] at h
    simp only [h_coeff_zero_eq, zero_mul, Finset.sum_const_zero, Derivation.zero_apply, add_zero] at h
    rw [← laurent_coeff_equals_expansion P φ hφ, map_one, HahnSeries.coeff_one] at h
    simp at h
  let δ : Derivation k F F := Derivation.mk' (LinearMap.mulLeft k (Φ.D z)⁻¹ ∘ₗ Φ.D.toLinearMap)
    fun a b => by
      change (Φ.D z)⁻¹ * Φ.D (a * b) = a • ((Φ.D z)⁻¹ * Φ.D b) + b • ((Φ.D z)⁻¹ * Φ.D a)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
  have hδ : ∀ h, δ h = (Φ.D z)⁻¹ * Φ.D h := fun h => rfl
  refine ⟨δ, by rw [hδ, inv_mul_cancel₀ hDz], ?_, fun h => by rw [hδ, div_eq_inv_mul]⟩
  have hb : ∀ c : k, derivation_int_lift δ (algebraMap k F c) =
      algebraMap k F ((0 : Derivation ℤ k k) c) := fun c => by
    rw [derivation_int_lift_eval, Derivation.map_algebraMap, Derivation.zero_apply, map_zero]
  have h1 := (hD k F P z (derivation_int_lift δ) 0 hz hb).1
  intro w hw
  have coordinate_satisfies_H : derivation_int_lift δ z ∈ P.R := by
    rw [derivation_int_lift_eval, hδ, inv_mul_cancel₀ hDz]
    exact P.R.one_mem
  exact h1.2 coordinate_satisfies_H w hw

end bounded_height_framework.reduced_basis_valuation.laurent_coefficient_valuation.laurent_coefficient_valuation_ring
