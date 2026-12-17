import Proofs.empty_module_placeholder
import Proofs.additive_spec_hom
import Proofs.galois_stabilizer_arithmetic_2

namespace axiom_bundle

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain galois_stabilizer_arithmetic
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

end Points

variable {K F : field_structure_def}

def hodge_structure_props {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} (φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B) : Prop :=
  ∃ f : pullback A.X.hom (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ spec_map_of_ring_hom_abelian_variety_classification (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) ∧
    ∀ (P : main_structure_unitary_approximation_setup A) (s : Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic) ⟶ pullback A.X.hom (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))),
      s ≫ pullback.fst _ _ = P.additive_spec_hom_left_component → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).additive_spec_hom_left_component = s ≫ f

structure alg_and_smul_structure {A B : proper_integral_group_object_galois_stabilizer_arithmetic K} (φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B) : Prop where
  alg : hodge_structure_props φ
  smul : ∀ (g : stabilizer_of_intermediate_field K) P, φ (g • P) = g • φ P

attribute [instance] padic_data.prime

variable [NumberField K]
end axiom_bundle
