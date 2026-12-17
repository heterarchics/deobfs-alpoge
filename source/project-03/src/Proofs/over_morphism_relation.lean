import Proofs.galois_stabilizer_arithmetic_2

namespace galois_stabilizer_arithmetic.over_category_morphism_construction

open CategoryTheory AlgebraicGeometry MonObj
variable {F Ω : Type} [Field F] [Field Ω] {A B : proper_integral_group_object_galois_stabilizer_arithmetic F} {i : F →+* Ω}

noncomputable def over_morphism_from_ring_hom (ψ : stabilizer_of_fixed_point (Set.range i)) :
    Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom i)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ.1 : Ω →+* Ω))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => ψ.2 _ ⟨z, rfl⟩)

noncomputable def base_tag_true (A : proper_integral_group_object_galois_stabilizer_arithmetic F) (ψ : stabilizer_of_fixed_point (Set.range i)) : A.family_of_points i →* A.family_of_points i where
  toFun P := over_morphism_from_ring_hom ψ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

theorem relation_iff_composition_eq (ψ : stabilizer_of_fixed_point (Set.range i)) {P Q : A.family_of_points i} : row_op_closed_property ψ.1 P Q ↔ base_tag_true A ψ P = Q :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => by subst h; rfl⟩

variable (l : ℕ) [hl : Fact l.Prime] {d : ℕ}
end galois_stabilizer_arithmetic.over_category_morphism_construction
