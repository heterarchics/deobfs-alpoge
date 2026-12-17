module
public import Proofs.cone_witt_polynomial

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Height Module

namespace Cone

variable (𝒞 : Cone)

def cone_combined_map {L L' : Type} [Field L] [Field L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    𝒞.θ ⊕ 𝒞.η → L' :=
  Sum.elim (fun a => algebraMap L L' (t a)) y

def algebraic_height_bounds_2 (g e d : ℕ) (ε : ℝ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
    finrank ℚ L' ≤ d → ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'),
      (∀ G ∈ 𝒞.I, aeval (𝒞.cone_combined_map t y) G = 0) → (∃ α, aeval (𝒞.cone_combined_map t y) (𝒞.Δ α) ≠ 0) →
      t ≠ 0 →
      g * logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / finrank ℚ L' ≤
        (e + ε) * logHeight t / finrank ℚ L +
          err (Real.log |(discr L : ℝ)| / finrank ℚ L) (Real.log |(discr L' : ℝ)|)

end Cone

def cone_has_uniform_linear_bound : Prop :=
  ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.affine_section_type g e b → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ,
    𝒞.algebraic_height_bounds_2 g e d ε fun D _ => g * D + C

def cone_transfer_property_gaussian_theta_transformations : Prop :=
  ∀ (𝒞 : Cone) (g M : ℕ), 𝒞.is_theta_compatible g M → ∃ D : ℕ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    (∃ f, extended_frame_determinant M τ f ≠ 0) →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
        (theta_equiv : 𝒞.θ ≃ derivation_rank_kernel_structure g M) (phi_equiv_frame : 𝒞.Φ ≃ Frame g M) (y' : 𝒞.η → L') (κ : ℂ),
        i'.comp (algebraMap L L') = i ∧ finrank L L' ≤ D ∧ κ ≠ 0 ∧ y ≠ 0 ∧
        (∀ G ∈ 𝒞.I, aeval (𝒞.cone_combined_map (y ∘ theta_equiv) y') G = 0) ∧
        (∃ α, aeval (𝒞.cone_combined_map (y ∘ theta_equiv) y') (𝒞.Δ α) ≠ 0) ∧
        ∀ f, i' (aeval (𝒞.cone_combined_map (y ∘ theta_equiv) y') (𝒞.W f)) = κ * extended_frame_determinant M τ (phi_equiv_frame f)

def spans_equal_under_embedding_gaussian_theta_transformations_2 : Prop :=
  ∀ (L L₁ L₂ ι ι' : Type) [Field L] [NumberField L] [Field L₁] [NumberField L₁] [Algebra L L₁]
    [Field L₂] [NumberField L₂] [Algebra L L₂] [Finite ι] [Finite ι'] (i₁ : L₁ →+* ℂ)
    (i₂ : L₂ →+* ℂ) (e : ι ≃ ι') (w₁ : ι → L₁) (w₂ : ι' → L₂) (κ : ℂ),
    i₁.comp (algebraMap L L₁) = i₂.comp (algebraMap L L₂) → κ ≠ 0 →
    (∀ j, i₁ (w₁ j) = κ * i₂ (w₂ (e j))) → normalized_log_height_gaussian_theta_transformations_3 L w₁ = normalized_log_height_gaussian_theta_transformations_3 L w₂

end bounded_height_framework_2.gaussian_theta_transformations
