module
public import Proofs.density_approximation_uniqueness

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open CategoryTheory AlgebraicGeometry

namespace geometrically_integral_proper_over_spec

variable {F : Type} [Field F]

private def scaled_matrix_continuous_linear_map (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ) (M : ℕ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap (N.mulVecLin ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))

private theorem existence_of_differentiable_function_on_open_set (hD : dense_preimage_property) (A : geometrically_integral_proper_over_spec F)
    (σ : F →+* ℂ) {U₀ : A.toOver.left.Opens} (t : Fin A.dim → Γ(A.toOver.left, U₀))
    (u : (Fin A.dim → ℂ) →+ A.morphism_group σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ)
    (hM : 0 < M) (hu : holomorphic_frame_condition t u) (hN : N.det ≠ 0) (f : A.functionField_abelian_scheme_morphisms)
    (V₀ : Set (Fin A.dim → ℂ)) (v_bound : IsOpen V₀) (kernel_nonzero : V₀.Nonempty) :
    ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
      DifferentiableOn ℂ h V ∧ A.function_field_local_representability (A.scaled_period_map u N M) f h V := by
  obtain ⟨W, hxW, s, hs⟩ := A.toOver.left.presheaf.exists_germ_eq f
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  set L := scaled_matrix_continuous_linear_map A.dim N M
  refine ⟨fun z ↦ evaluate_section (Additive.toMul (A.scaled_period_map u N M z)).left W s,
    V₀ ∩ {z | ⊤ ≤ (Additive.toMul (A.scaled_period_map u N M z)).left ⁻¹ᵁ W}, Set.inter_subset_left,
    v_bound.inter ((hu.complex_analytic_subalgebra_discriminant_fiber_algebra W s).1.preimage L.continuous), ?_, ?_, ?_⟩
  · obtain ⟨z, hz, h_witness_81⟩ := hD F A σ U₀ t u N M hM hu hN W this V₀ v_bound kernel_nonzero
    exact ⟨z, hz, h_witness_81⟩
  · exact ((hu.complex_analytic_subalgebra_discriminant_fiber_algebra W s).2.comp L.differentiableOn (fun z hz ↦ hz)).mono
      Set.inter_subset_right
  · exact ⟨W, inferInstance, s, hs, fun z hz ↦ ⟨hz.2, rfl⟩⟩

end geometrically_integral_proper_over_spec

theorem density_implies_approximation_gaussian_theta_transformations_3 : density_implies_approximation_gaussian_theta_transformations_2 := by
  intro hD F _ A σ U t u N M hM hu hN f V₀ v_bound kernel_nonzero
  exact A.existence_of_differentiable_function_on_open_set hD σ t u N M hM hu hN f V₀ v_bound kernel_nonzero

end bounded_height_framework.gaussian_theta_transformations
