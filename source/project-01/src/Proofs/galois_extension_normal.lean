module
public import Proofs.height_discriminant_bounds

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

private theorem normal_extension_is_normal {K L : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (h : K ≤ L) (hs : hull_encoding K L) : Normal K (IntermediateField.extendScalars h) := by
  refine IntermediateField.normal_iff_forall_map_le'.2 fun σ x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := hx
  exact hs (σ.restrictScalars ℚ) (fun k ↦ σ.commutes k) y hy

private def extend_scalars_inclusion_equiv {K L : IntermediateField ℚ (AlgebraicClosure ℚ)} (h : K ≤ L) :
    letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IntermediateField.extendScalars h ≃ₐ[K] L :=
  letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { toFun := fun x ↦ ⟨x.1, x.2⟩
    invFun := fun x ↦ ⟨x.1, x.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    commutes' := fun _ ↦ rfl }

public theorem galois_extension_from_stability : implies_is_galois_statement := by
  intro K L _ h hs
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have := normal_extension_is_normal h hs
  have : IsGalois K (IntermediateField.extendScalars h) := IsGalois.mk
  exact IsGalois.of_algEquiv (extend_scalars_inclusion_equiv h)

end bounded_height_framework_2.gaussian_theta_transformations
