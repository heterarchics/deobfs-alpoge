import Mathlib
import Background.ideal_sheaf_localization_4
import Background.ideal_order_maximal_power
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_valuation

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution.open_immersion_smooth_transfer

noncomputable def vanishing_ideal_def : ideal_sheaf_data_for_all_schemes.{u} :=
  fun _ T => Scheme.IdealSheafData.vanishingIdeal T

theorem vanishing_ideal_spec (X : Scheme.{u}) (T : Closeds ↥X) :
    vanishing_ideal_def X T = Scheme.IdealSheafData.vanishingIdeal T := rfl

def generic_point_vanishing_condition : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (U : W.Opens) (D : (U.toScheme).IdealSheafData),
    ideal_sheaf_smooth_over_field (U.ι ≫ p) D →
    ∀ (T : Closeds ↥(D.subscheme)) (y : ↥(D.subscheme)),
      IsGenericPoint y (T : Set ↥(D.subscheme)) →
      (T : Set ↥(D.subscheme)) ∉ irreducibleComponents ↥(D.subscheme) →
      ideal_sheaf_order (vanishing_ideal_def D.subscheme T) y = 1

def vanishing_ideal_compatibility : Prop :=
  ∀ (W : Scheme.{u}) (N : W.IdealSheafData) (U : W.Opens)
    (H : (U.toScheme).IdealSheafData) (T : Closeds ↥W) (S : Closeds ↥(H.subscheme))
    (x : ↥(H.subscheme)),
    (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
    (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
    ideal_sheaf_agree_at_point N (vanishing_ideal_def W T) ((H.subschemeι ≫ U.ι).base x) →
    ideal_sheaf_agree_at_point ((N.comap U.ι).comap H.subschemeι) (vanishing_ideal_def H.subscheme S) x

def vanishing_ideal_open_restriction : Prop :=
  ∀ (W : Scheme.{u}) (T : Closeds ↥W) (V : W.Opens) (S : Closeds ↥(V.toScheme)),
    (S : Set ↥(V.toScheme)) = V.ι.base ⁻¹' (T : Set ↥W) →
    (vanishing_ideal_def W T).comap V.ι = vanishing_ideal_def V.toScheme S

def vanishing_ideal_equal_on_equivalent : Prop :=
  ∀ (W : Scheme.{u}) (I J : W.IdealSheafData) (x : ↥W),
    ideal_sheaf_agree_at_point I J x → ideal_sheaf_order I x = ideal_sheaf_order J x

private theorem comap_restricts_to_smaller_open {W : Scheme.{u}} {I J : W.IdealSheafData} {U U' : W.Opens}
    (h : U' ≤ U) (q_exists : I.comap U.ι = J.comap U.ι) :
    I.comap U'.ι = J.comap U'.ι := by
  have hι : W.homOfLE h ≫ U.ι = U'.ι := by simp
  rw [← hι, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, q_exists]

theorem equivalence_preserved_under_comap (W : Scheme.{u}) (V : W.Opens) (I J : W.IdealSheafData)
    (y : ↥(V.toScheme)) (h : ideal_sheaf_agree_at_point I J (V.ι.base y)) :
    ideal_sheaf_agree_at_point (I.comap V.ι) (J.comap V.ι) y := by
  obtain ⟨U, hU, q_exists⟩ := (ideal_sheaf_agree_at_point_iff I J (V.ι.base y)).mp h
  refine (ideal_sheaf_agree_at_point_iff _ _ _).mpr ⟨V.ι ⁻¹ᵁ U, hU, ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι V.ι U, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_comp, q_exists]

theorem vanishing_ideal_comap_evaluation (W : Scheme.{u}) (V : W.Opens) (I : W.IdealSheafData)
    (y : ↥(V.toScheme)) :
    ideal_sheaf_order (I.comap V.ι) y = ideal_sheaf_order I (V.ι.base y) :=
  ideal_sheaf_smooth_resolution.ideal_sheaf_comap_open_immersion V.ι I y

theorem vanishing_ideal_equal_on_equivalent_proof : vanishing_ideal_equal_on_equivalent.{u} := by
  intro W I J x h
  obtain ⟨U, hxU, q_exists⟩ := (ideal_sheaf_agree_at_point_iff I J x).mp h
  obtain ⟨y, hy⟩ : ∃ y : ↥(U.toScheme), U.ι.base y = x := by
    have hx : x ∈ Set.range ⇑U.ι.base := by simpa using hxU
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy⟩
  rw [← hy, ← vanishing_ideal_comap_evaluation W U I y, ← vanishing_ideal_comap_evaluation W U J y, q_exists]

theorem vanishing_ideal_satisfies_axioms
    (h1 : generic_point_vanishing_condition.{u}) (h2 : vanishing_ideal_compatibility.{u})
    (h3 : vanishing_ideal_open_restriction.{u}) (h4 : vanishing_ideal_equal_on_equivalent.{u}) :
    valuation_axioms_open_immersion_smooth_transfer_2 vanishing_ideal_def.{u} :=
  { valuation_axiom_6 := equivalence_preserved_under_comap
    valuation_axiom_5 := by
      intro W I J K x hIJ hJK
      obtain ⟨independent_set_extension_defect_element, hx1, e1⟩ := (ideal_sheaf_agree_at_point_iff I J x).mp hIJ
      obtain ⟨derivation_integrality, hx2, e2⟩ := (ideal_sheaf_agree_at_point_iff J K x).mp hJK
      exact (ideal_sheaf_agree_at_point_iff I K x).mpr
        ⟨independent_set_extension_defect_element ⊓ derivation_integrality, ⟨hx1, hx2⟩,
          (comap_restricts_to_smaller_open inf_le_left e1).trans (comap_restricts_to_smaller_open inf_le_right e2)⟩
    comap_mul := fun W X f I J => Scheme.IdealSheafData.comap_mul I J f
    base_comp := fun X Y Z f g x => by simp
    isClosed_support := fun W I => I.support.isClosed
    valuation_axiom := fun W I =>
      IsClosedImmersion.isClosedEmbedding (f := I.subschemeι)
    is_embedding := fun W U => U.ι.isOpenEmbedding.toIsEmbedding
    opens_is_open := fun W U => U.2
    smooth_comap_ideal_sheaf_stalk_eq := vanishing_ideal_comap_evaluation
    valuation_axiom_4 := h4
    valuation_axiom_3 := h1
    range_ι := fun W U => by simp
    range_subschemeι := fun W I => by simp
    support_mul := fun W I J => by
      rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
    open_imm_val_axiom := fun W I h => (ideal_sheaf_avoids_irreducible_components_iff I).mp h
    closed_set_prop := fun W T => by simp [vanishing_ideal_def]
    top_mul := fun W I => by simp
    valuation_axiom_2 := h2
    valuation_axiom_7 := h3 }

theorem vanishing_ideal_satisfies_axioms_without_equivalence
    (h1 : generic_point_vanishing_condition.{u}) (h2 : vanishing_ideal_compatibility.{u})
    (h3 : vanishing_ideal_open_restriction.{u}) :
    valuation_axioms_open_immersion_smooth_transfer_2 vanishing_ideal_def.{u} :=
  vanishing_ideal_satisfies_axioms h1 h2 h3 vanishing_ideal_equal_on_equivalent_proof

end ideal_sheaf_smooth_resolution.open_immersion_smooth_transfer
