module
public import Proofs.proj_scheme_function_field

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def away_localization_to_rationals :
    HomogeneousLocalization.Away homogeneous_submodule_fin2 (X 0 : MvPolynomial (Fin 2) ℚ) →+* ℚ :=
  (IsLocalization.Away.lift (X 0 : MvPolynomial (Fin 2) ℚ)
      (g := MvPolynomial.eval (Pi.single 0 1)) (by simp)).comp
    (algebraMap _ (Localization.Away (X 0 : MvPolynomial (Fin 2) ℚ)))

private noncomputable def spec_map_to_proj_away : Spec (CommRingCat.of ℚ) ⟶ proj_scheme :=
  Spec.map (CommRingCat.ofHom away_localization_to_rationals) ≫
    Proj.awayι homogeneous_submodule_fin2 (X 0) (variable_in_degree_one_kahler_differential_scheme_theory 0) one_pos

theorem residue_field_isomorphic_to_rationals : residue_field_isomorphism_to_rationals := by
  set p := Scheme.SpecToEquivOfField ℚ proj_scheme spec_map_to_proj_away
  let s : ℚ →+* proj_scheme.residueField p.1 :=
    (proj_scheme.residue p.1).hom.comp ((proj_scheme.presheaf.germ ⊤ p.1 trivial).hom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ proj_to_spec_map_kahler_differential_scheme_theory.appTop).hom)
  have hs : ∀ c, p.2.hom (s c) = c := fun c => by
    rw [← RingHom.comp_apply, Subsingleton.elim (p.2.hom.comp s) (RingHom.id ℚ)]
    rfl
  exact ⟨p.1, RingEquiv.ofBijective p.2.hom ⟨p.2.hom.injective, fun c => ⟨s c, hs c⟩⟩, hs⟩

end bounded_height_framework.V.extended_scheme_height_properties
