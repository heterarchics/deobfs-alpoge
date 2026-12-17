import Mathlib
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def existence_of_factorization_through_closed_immersion : Prop :=
  ∀ (X X₁ S : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X]
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X)
    (Z : X.IdealSheafData), normalized_blowup π Z →
    (∀ T ∈ irreducibleComponents (↥S), ¬ (j.base '' T) ⊆ (Z.support : Set ↥X)) →
    ∃ ψ : (ideal_sheaf_data_ker_of_morphism π Z j.ker).subscheme ⟶ S,
      ψ ≫ j = (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι ≫ π ∧
        normalized_blowup ψ (Z.comap j)

def proper_morphism_condition : Prop :=
  ∀ (X X' : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X] (π : X' ⟶ X)
    (Z : X.IdealSheafData), normalized_blowup π Z → AlgebraicGeometry.IsProper π

def iso_on_complement_condition : Prop :=
  ∀ (X X' : Scheme.{u}) (π : X' ⟶ X) (Z : X.IdealSheafData),
    normalized_blowup π Z →
      CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl)

theorem existence_of_factorization_through_closed_immersion.apply (h : existence_of_factorization_through_closed_immersion.{u})
    (X X₁ S : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X]
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (hπ : normalized_blowup π Z)
    (hS : ∀ T ∈ irreducibleComponents (↥S), ¬ (j.base '' T) ⊆ (Z.support : Set ↥X)) :
    ∃ ψ : (ideal_sheaf_data_ker_of_morphism π Z j.ker).subscheme ⟶ S,
      ψ ≫ j = (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι ≫ π ∧
        normalized_blowup ψ (Z.comap j) :=
  h X X₁ S j π Z hπ hS

def smooth_inductive_condition : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (E : List W.IdealSheafData) (Z : W.IdealSheafData),
    tale_covering_condition p E → locally_generated_by_chart p Z E →
    ∀ U : (Z.subscheme).Opens, IsClosed (U : Set ↥(Z.subscheme)) →
    (∀ D ∈ E, ∀ T ∈ irreducibleComponents (↥(U.toScheme)),
        ¬ ((U.ι ≫ Z.subschemeι).base '' T) ⊆ (D.support : Set ↥W)) →
    is_regular_embedding ((E.prod.comap (U.ι ≫ Z.subschemeι)).radical)

end ideal_sheaf_smooth_resolution
