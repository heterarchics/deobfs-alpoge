module

public import Proofs.galois_data_reduction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace primitive_element_galois_conjugates

theorem existence_of_primitive_element : ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {((θ : 𝓞 L) : L)} = ⊤ := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) α
    (Algebra.IsIntegral.isIntegral (R := ℚ) α)
  refine ⟨⟨m • α, hm⟩, ?_⟩
  have hy : ((m : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero m
  have hq : (((m : ℤ) : ℚ)⁻¹ : ℚ) • (m • α) = α := by
    rw [Submonoid.smul_def, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ hy, one_smul]
  have h0 : m • α ∈ IntermediateField.adjoin ℚ {((⟨m • α, hm⟩ : 𝓞 L) : L)} :=
    IntermediateField.mem_adjoin_simple_self ℚ _
  have hmem : (((m : ℤ) : ℚ)⁻¹ : ℚ) • (m • α) ∈ IntermediateField.adjoin ℚ {((⟨m • α, hm⟩ : 𝓞 L) : L)} :=
    IntermediateField.smul_mem _ h0
  rw [hq] at hmem
  refine eq_top_iff.mpr ?_
  rw [← hα, IntermediateField.adjoin_simple_le_iff]
  exact hmem

theorem automorphism_determined_by_generator {θ : L} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {τ τ' : L ≃ₐ[ℚ] L}
    (h : τ θ = τ' θ) : τ = τ' := by
  have hφ : ((τ : L →ₐ[ℚ] L).comp (IntermediateField.adjoin ℚ {θ}).val) =
      ((τ' : L →ₐ[ℚ] L).comp (IntermediateField.adjoin ℚ {θ}).val) := by
    refine IntermediateField.adjoin_algHom_ext ℚ ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simpa using h
  ext x
  have hx : x ∈ IntermediateField.adjoin ℚ {θ} := by rw [hθ]; exact IntermediateField.mem_top
  simpa using congrArg (fun φ : IntermediateField.adjoin ℚ {θ} →ₐ[ℚ] L => φ ⟨x, hx⟩) hφ

theorem distinct_conjugates_of_primitive_element {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (boolean_component_weight : ∀ v : ℤ, 1 ≤ v → v ≤ 3 → ϖ ≠ (v : 𝓞 L)) :
    (∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) ∧
    ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L) := by
  refine ⟨fun τ τ' kernel_nonzero_2 heq => kernel_nonzero_2 (automorphism_determined_by_generator hgen ?_), fun τ v h1 h3 heq => boolean_component_weight v h1 h3 ?_⟩
  · exact congrArg (fun x : 𝓞 L => (x : L)) heq
  · calc ϖ = τ⁻¹ • (τ • ϖ) := (inv_smul_smul τ ϖ).symm
      _ = τ⁻¹ • (v : 𝓞 L) := by rw [heq]
      _ = (v : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ (𝓞 L) τ⁻¹) v

end primitive_element_galois_conjugates

theorem equivariant_lift_to_generated : ∃ ϖ : 𝓞 L, IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤ ∧
    (∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) ∧
    ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L) := by
  obtain ⟨θ, hθ⟩ := primitive_element_galois_conjugates.existence_of_primitive_element (L := L)
  by_cases h : ∃ v : ℤ, 1 ≤ v ∧ v ≤ 3 ∧ θ = (v : 𝓞 L)
  · obtain ⟨v₀, h1, h3, rfl⟩ := h
    have hc : (((v₀ + 3 : ℤ) : 𝓞 L) : L) = (((v₀ : ℤ) : 𝓞 L) : L) + algebraMap ℚ L 3 := by
      push_cast
      simp <;> first | rfl | exact map_ofNat (algebraMap (𝓞 L) L) 3 | norm_cast
    have hg : IntermediateField.adjoin ℚ {(((v₀ + 3 : ℤ) : 𝓞 L) : L)} = ⊤ := by
      rw [hc, IntermediateField.adjoin_simple_add_algebraMap]
      exact hθ
    refine ⟨((v₀ + 3 : ℤ) : 𝓞 L), hg, primitive_element_galois_conjugates.distinct_conjugates_of_primitive_element hg ?_⟩
    intro v _ boolean_component_weight heq
    have h' : ((v₀ + 3 : ℤ) : 𝓞 L) = ((v : ℤ) : 𝓞 L) := heq
    have := Int.cast_injective (α := 𝓞 L) h'
    omega
  · push_neg at h
    exact ⟨θ, hθ, primitive_element_galois_conjugates.distinct_conjugates_of_primitive_element hθ (fun v h1 h3 heq => h v h1 h3 heq)⟩

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
