module

public import Proofs.regular_representation_galois

@[expose] public section

namespace spectral_character_approximation.galois_trace_artin

variable {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M] [Algebra M₀ M]

theorem galois_group_of_map_fixing_subgroup (K : IntermediateField ℚ M₀) :
    fixing_subgroup_of_intermediate_field K M = (K.map (algebraMap M₀ M).toRatAlgHom).fixingSubgroup := by
  ext σ
  change (∀ x ∈ K, σ (algebraMap M₀ M x) = algebraMap M₀ M x) ↔ _
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact h x hx
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩

theorem galois_group_sup_is_inf (K₁ K₂ : IntermediateField ℚ M₀) :
    fixing_subgroup_of_intermediate_field (K₁ ⊔ K₂) M = fixing_subgroup_of_intermediate_field K₁ M ⊓ fixing_subgroup_of_intermediate_field K₂ M := by
  simp only [galois_group_of_map_fixing_subgroup, IntermediateField.map_sup,
    IntermediateField.fixingSubgroup_sup]

theorem galois_group_inf_is_sup [IsGalois ℚ M] (K₁ K₂ : IntermediateField ℚ M₀) :
    fixing_subgroup_of_intermediate_field (K₁ ⊓ K₂) M = fixing_subgroup_of_intermediate_field K₁ M ⊔ fixing_subgroup_of_intermediate_field K₂ M := by
  have is_unit_preserved_under_ring_map : (K₁ ⊓ K₂).map (algebraMap M₀ M).toRatAlgHom =
      K₁.map (algebraMap M₀ M).toRatAlgHom ⊓ K₂.map (algebraMap M₀ M).toRatAlgHom := by
    apply SetLike.coe_injective
    simp only [IntermediateField.coe_map, IntermediateField.coe_inf]
    exact Set.image_inter (algebraMap M₀ M).toRatAlgHom.toRingHom.injective
  rw [galois_group_of_map_fixing_subgroup, galois_group_of_map_fixing_subgroup,
    galois_group_of_map_fixing_subgroup, is_unit_preserved_under_ring_map]
  exact congrArg OrderDual.ofDual
    ((IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := M)).map_inf _ _)

end spectral_character_approximation.galois_trace_artin
