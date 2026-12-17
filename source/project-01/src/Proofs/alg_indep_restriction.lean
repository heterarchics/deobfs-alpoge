module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.algebraic_independence_specialization
open bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds bounded_height_framework_2.gaussian_theta_transformations.Dual bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems

theorem alg_indep_restrict_scalars {E K A : Type} [CommRing E] [CommRing K] [CommRing A] [Algebra E A]
    [Algebra K A] (g : E →+* K) (hg : Function.Injective g) (hc : (algebraMap K A).comp g = algebraMap E A)
    {ι : Type} {t : ι → A} (h : AlgebraicIndependent K t) : AlgebraicIndependent E t := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  have hm : MvPolynomial.map g p = 0 := h _ (by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hc, ← MvPolynomial.aeval_def]
    exact hp)
  exact MvPolynomial.map_injective g hg (by rw [hm, map_zero])

variable [Algebra dual_algebraic_closure_Q ℂ]

theorem alg_indep_field_embedding {E : Type} [Field E] (f : E →+* ℂ) (B : IntermediateField dual_algebraic_closure_Q ℂ)
    (hf : ∀ e, f e ∈ B) {ι : Type} {t : ι → ℂ} (h : AlgebraicIndependent B t) :
    letI := f.toAlgebra; AlgebraicIndependent E t := by
  let := f.toAlgebra
  exact alg_indep_restrict_scalars (f.codRestrict B hf) (f.codRestrict B hf).injective (by ext; rfl) h

theorem alg_indep_bottom_field {ι : Type} {t : ι → ℂ} (h : AlgebraicIndependent dual_algebraic_closure_Q t) :
    AlgebraicIndependent (⊥ : IntermediateField dual_algebraic_closure_Q ℂ) t := by
  refine alg_indep_restrict_scalars (IntermediateField.botEquiv dual_algebraic_closure_Q ℂ).toRingEquiv.toRingHom
    (IntermediateField.botEquiv dual_algebraic_closure_Q ℂ).injective ?_ h
  ext x
  obtain ⟨c, rfl⟩ := (IntermediateField.botEquiv dual_algebraic_closure_Q ℂ).symm.surjective x
  simp [IntermediateField.botEquiv_symm, ← IsScalarTower.algebraMap_apply]

omit [Algebra dual_algebraic_closure_Q ℂ] in
theorem adjoin_range_union_mem {F Φ Ω : Type} [Field F] [Field Φ] [Field Ω] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q Φ]
    [Algebra dual_algebraic_closure_Q Ω] (i₁ i₂ : F →ₐ[dual_algebraic_closure_Q] Φ) (l : Φ →ₐ[dual_algebraic_closure_Q] Ω)
    (h : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range i₁ ∪ Set.range i₂) = ⊤) (y : Φ) :
    l y ∈ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂)) := by
  have hle : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range i₁ ∪ Set.range i₂) ≤
      (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂))).comap l := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨x, rfl⟩)
  exact hle (h ▸ IntermediateField.mem_top : y ∈ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range i₁ ∪ Set.range i₂))

theorem independence_of_complex_embeddings (h₀ : adjoin_linear_independence_valuation) {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {g : ℕ}
    {T : Fin g → F} (hT : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T) (b b' : F →ₐ[dual_algebraic_closure_Q] ℂ)
    (h : letI := (b' : F →+* ℂ).toAlgebra; AlgebraicIndependent F (b ∘ T)) : preserves_linear_independence_valuation_independence_main_theorems b b' := by
  let := (b' : F →+* ℂ).toAlgebra
  have : IsScalarTower dual_algebraic_closure_Q F ℂ := IsScalarTower.of_algebraMap_eq fun c => (b'.commutes c).symm
  have : FiniteDimensional (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range T)) F := hT.2
  exact h₀ dual_algebraic_closure_Q F F ℂ b g T inferInstance h

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.algebraic_independence_specialization
