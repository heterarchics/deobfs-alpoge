import Proofs.galois_stabilizer_p_adic

namespace galois_stabilizer_arithmetic

open CategoryTheory AlgebraicGeometry MonObj

structure proper_integral_group_object_galois_stabilizer_arithmetic (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] proper_integral_group_object_galois_stabilizer_arithmetic.grp proper_integral_group_object_galois_stabilizer_arithmetic.proper proper_integral_group_object_galois_stabilizer_arithmetic.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : proper_integral_group_object_galois_stabilizer_arithmetic F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev proper_integral_group_object_galois_stabilizer_arithmetic.family_of_points (A : proper_integral_group_object_galois_stabilizer_arithmetic F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

def row_op_closed_property {A : proper_integral_group_object_galois_stabilizer_arithmetic F} {i : F →+* Ω} (ψ : RingAut Ω) (P Q : A.family_of_points i) : Prop :=
  Spec.map (CommRingCat.ofHom (ψ : Ω →+* Ω)) ≫ P.left = Q.left

end

noncomputable def project_x {k M : intermediate_field_Q_galois_stabilizer_arithmetic} (h : k ≤ M) : stabilizer_of_intermediate_field M →* stabilizer_of_intermediate_field k :=
  Subgroup.inclusion fun _ hg z hz => hg z (h hz)

end galois_stabilizer_arithmetic
