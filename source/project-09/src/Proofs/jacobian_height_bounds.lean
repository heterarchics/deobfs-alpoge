import Proofs.growth_tower_bounds

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings
open NumberField Height MvPolynomial Module elimination_height_bounds

namespace empty_set_weighted_determinant

theorem jacobian_empty_set_is_matrix_det {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (x : ι → F) (v : σ → ι → F)
    (I J : σ → ι) : weighted_minor_determinant (∅ : Set ι) x v I J = (Matrix.of fun s t => v s (I t)).det := by
  simp [weighted_minor_determinant]

theorem resultant_empty_set_is_zero {F : Type} [Field F] [NumberField F] {ι B : Type} (β : ι → B) (x : ι → F) :
    defect_sum_over_finite_places β (∅ : Set ι) x = 0 := by
  simp [defect_sum_over_finite_places]

end empty_set_weighted_determinant

open empty_set_weighted_determinant in
theorem unconditional_height_bound_height_bound_growth_functions_3 : empty_set_weighted_determinant := by
  intro e C h n σ ν L _ _ _ _ _ _ β ρ Λ hΛ hcard h_j_bound_5 F _ _ x v _ _ house_zero_eq_zero_house_function_and_theta_polynomials det_bound_divisibility boolean_component_weight h_matrix_identity_2
  obtain rfl : Λ = ∅ := hΛ.resolve_left id
  rcases h n σ ν L β ρ hcard h_j_bound_5 F x v house_zero_eq_zero_house_function_and_theta_polynomials det_bound_divisibility boolean_component_weight h_matrix_identity_2 with hH | hle
  · exact Or.inl hH
  · right
    simp only [jacobian_empty_set_is_matrix_det, resultant_empty_set_is_zero]
    refine le_trans (logHeight_comp_le
      (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 = β ∘ .inl} =>
        (⟨p.1.1, p.2.1⟩ : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl}))
      (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det)) ?_
    have hC : (C n (finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) =
        C n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F) := by ring
    linarith

end bounded_height_framework.decomposition_data_divisor_weight_renamings
