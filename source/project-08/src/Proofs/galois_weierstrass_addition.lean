module
public import Proofs.weierstrass_parametrization_2

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization

open scoped Classical

namespace galois_compatible_with_addition

variable {W : WeierstrassCurve integral_log_derivative} {σ : integral_log_derivative ≃ₐ[ℚ] integral_log_derivative}

theorem negY_commutes_with_ring_hom (hW : W.map (σ : integral_log_derivative →+* integral_log_derivative) = W) (x y : integral_log_derivative) :
    W.toAffine.negY (σ x) (σ y) = σ (W.toAffine.negY x y) := by
  have h := WeierstrassCurve.Affine.map_negY (W' := W.toAffine) (σ : integral_log_derivative →+* integral_log_derivative) x y
  rw [show W.toAffine.map (σ : integral_log_derivative →+* integral_log_derivative) = W.toAffine from hW] at h
  exact h

theorem slope_commutes_with_ring_hom (hW : W.map (σ : integral_log_derivative →+* integral_log_derivative) = W) (x₁ x₂ y₁ y₂ : integral_log_derivative) :
    W.toAffine.slope (σ x₁) (σ x₂) (σ y₁) (σ y₂) = σ (W.toAffine.slope x₁ x₂ y₁ y₂) := by
  have h := WeierstrassCurve.Affine.map_slope (W := W.toAffine) (σ : integral_log_derivative →+* integral_log_derivative) x₁ x₂ y₁ y₂
  rw [show W.toAffine.map (σ : integral_log_derivative →+* integral_log_derivative) = W.toAffine from hW] at h
  exact h

theorem addX_commutes_with_ring_hom (hW : W.map (σ : integral_log_derivative →+* integral_log_derivative) = W) (x₁ x₂ ℓ : integral_log_derivative) :
    W.toAffine.addX (σ x₁) (σ x₂) (σ ℓ) = σ (W.toAffine.addX x₁ x₂ ℓ) := by
  have h := WeierstrassCurve.Affine.map_addX (W' := W.toAffine) (σ : integral_log_derivative →+* integral_log_derivative) x₁ x₂ ℓ
  rw [show W.toAffine.map (σ : integral_log_derivative →+* integral_log_derivative) = W.toAffine from hW] at h
  exact h

theorem addY_commutes_with_ring_hom (hW : W.map (σ : integral_log_derivative →+* integral_log_derivative) = W) (x₁ x₂ y₁ ℓ : integral_log_derivative) :
    W.toAffine.addY (σ x₁) (σ x₂) (σ y₁) (σ ℓ) = σ (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  have h := WeierstrassCurve.Affine.map_addY (W' := W.toAffine) (σ : integral_log_derivative →+* integral_log_derivative) x₁ y₁ x₂ ℓ
  rw [show W.toAffine.map (σ : integral_log_derivative →+* integral_log_derivative) = W.toAffine from hW] at h
  exact h

end galois_compatible_with_addition

open galois_compatible_with_addition WeierstrassCurve.Affine in
theorem galois_compatible_with_addition_instance : galois_compatible_with_addition := by
  intro W σ hW P Q P' Q' hP hQ
  rcases hP with ⟨rfl, rfl⟩ | ⟨x₁, y₁, h₁, h₁', rfl, rfl⟩
  · simpa only [zero_add] using hQ
  rcases hQ with ⟨rfl, rfl⟩ | ⟨x₂, y₂, h₂, h₂', rfl, rfl⟩
  · simp only [add_zero]
    exact Or.inr ⟨x₁, y₁, h₁, h₁', rfl, rfl⟩
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · refine Or.inl ⟨Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq (by rw [hxy.1]) ?_⟩
    rw [hxy.2, negY_commutes_with_ring_hom hW]
  · have hxy' : ¬(σ x₁ = σ x₂ ∧ σ y₁ = W.toAffine.negY (σ x₂) (σ y₂)) := by
      rintro ⟨hx, hy⟩
      rw [negY_commutes_with_ring_hom hW] at hy
      exact hxy ⟨σ.injective hx, σ.injective hy⟩
    have hN : W.toAffine.Nonsingular (σ (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)))
        (σ (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂))) := by
      rw [← addX_commutes_with_ring_hom hW, ← addY_commutes_with_ring_hom hW, ← slope_commutes_with_ring_hom hW]
      exact nonsingular_add h₁' h₂' hxy'
    refine Or.inr ⟨_, _, _, hN, Point.add_some hxy, ?_⟩
    rw [Point.add_some hxy']
    simp only [Point.some.injEq]
    rw [slope_commutes_with_ring_hom hW, addX_commutes_with_ring_hom hW, addY_commutes_with_ring_hom hW]
    exact ⟨rfl, rfl⟩

end valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization
