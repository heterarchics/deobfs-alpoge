import Proofs.empty_module_3
import Proofs.spectrum_map_comp
import Proofs.additive_spec_hom

namespace kz_exponential_property.spectrum_map_composition

open galois_stabilizer_arithmetic CategoryTheory AlgebraicGeometry Limits MonObj

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : intermediate_field_Q_galois_stabilizer_arithmetic}

theorem morphism_characterization_via_factorization {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B} : alg_pullback_condition φ ↔
    ∃ f : Over.mk (pullback.snd A.X.hom (spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic))
      ⟶ B.X, ∀ (P : main_structure_unitary_approximation_setup A) (s : spec (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic) ⟶ _),
      s.left ≫ pullback.fst _ _ = P.additive_spec_hom_left_component → s.left ≫ pullback.snd _ _ = 𝟙 _ → (φ P).hom = s ≫ f :=
  ⟨fun ⟨f, hf, h⟩ => ⟨Over.homMk f hf, fun P s h₁ h₂ => Over.OverMorphism.ext (h P s.left h₁ h₂)⟩,
    fun ⟨f, h⟩ => ⟨f.left, Over.w f, fun P s h₁ h₂ => congrArg CommaMorphism.left
      (h P (Over.homMk s ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))) h₁ h₂)⟩⟩

end kz_exponential_property.spectrum_map_composition
