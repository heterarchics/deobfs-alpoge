import Mathlib
import Background.open_immersion_subscheme
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.flat_generalizing_map
import Background.valuation_smooth_support
import Background.ideal_sheaf_valuation
import Background.radical_ideal_quotient_reduced
import Background.vanishing_ideal_sheaf
import Background.scheme_vanishing_ideal
import Background.comap_ideal_sheaf
import Background.ideal_sheaf_conditions_2

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace open_immersion_smooth_transfer

theorem vanishing_ideal_open_restriction_smoothness : vanishing_ideal_open_restriction.{u} := by
  intro W T U T' hT'
  simp only [vanishing_ideal_spec]
  exact vanishing_ideal_comap_open_immersion_smooth_locus_cover_resolution U.ι T T' hT'

theorem valuation_axioms_applied_to_vanishing_ideal : valuation_axioms_open_immersion_smooth_transfer_2 (vanishing_ideal_def.{u}) :=
  vanishing_ideal_satisfies_axioms_without_equivalence opaque_universe_level_statement vanishing_ideal_compatibility_restated vanishing_ideal_open_restriction_smoothness

private theorem smooth_closed_point_unit :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)), Smooth p →
      ∀ T : Closeds ↥W, IsIrreducible (T : Set ↥W) →
      Smooth ((vanishing_ideal_def W T).subschemeι ≫ p) →
      (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ (T : Set ↥W)) →
      ∀ x ∈ (T : Set ↥W), ideal_sheaf_smooth_resolution.ideal_sheaf_order (vanishing_ideal_def W T) x = 1 := by
  intro k _ _ W p hp T hirr aeval_homogeneous_scaling_span_integrality_transcendence hcomp x hx
  rw [vanishing_ideal_spec] at aeval_homogeneous_scaling_span_integrality_transcendence ⊢
  exact vanishing_ideal_value_one_on_component p hp T hirr aeval_homogeneous_scaling_span_integrality_transcendence hcomp x hx

private theorem open_immersion_smooth_open_immersion_smooth_transfer :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens), Smooth p → Smooth (U.ι ≫ p) := by
  intro k _ _ W p U hp
  have : Smooth p := hp
  infer_instance

private theorem ideal_sheaf_smooth_transfer :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData),
      ideal_sheaf_smooth_over_field (U.ι ≫ p) H →
      ∀ (T : Closeds ↥W) (S : Closeds ↥(H.subscheme)),
        (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
        (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
        Smooth ((vanishing_ideal_def W T).subschemeι ≫ p) →
        Smooth ((vanishing_ideal_def H.subscheme S).subschemeι ≫ (H.subschemeι ≫ (U.ι ≫ p))) := by
  intro k _ _ W p U H hH T S hS mult_eval_graded_ideal hT
  rw [vanishing_ideal_spec] at hT ⊢
  exact smooth_vanishing_ideal_subscheme_chain p U H hH T S hS mult_eval_graded_ideal hT

private theorem open_restriction_smooth_closed :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (T : Closeds ↥W)
      (S : Closeds ↥(U.toScheme)),
      (S : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      Smooth ((vanishing_ideal_def W T).subschemeι ≫ p) →
      Smooth ((vanishing_ideal_def U.toScheme S).subschemeι ≫ (U.ι ≫ p)) := by
  intro k _ _ W p U T S hS hT
  rw [vanishing_ideal_spec] at hT ⊢
  exact smooth_eq_subscheme_composition (U.ι ≫ p)
    (vanishing_ideal_comap_open_immersion_smooth_locus_cover_resolution U.ι T S hS).symm
    (smooth_comap_open_immersion U.ι
      (Scheme.IdealSheafData.vanishingIdeal T) p hT)

theorem valuation_axioms_instance_for_vanishing_ideal : valuation_axioms_open_immersion_smooth_transfer_3 (vanishing_ideal_def.{u}) where
  valuation_axiom_3 := smooth_closed_point_unit
  valuation_axioms := open_immersion_smooth_open_immersion_smooth_transfer
  field_char_zero := ideal_sheaf_smooth_transfer
  valuation_axiom_8 := open_restriction_smooth_closed

theorem ideal_sheaf_smoothness_implies {k : Type u} [Field k] [CharZero k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : ideal_sheaf_relation W p I m Mem Z) :
    no_generic_point_in_support (vanishing_ideal_def.{u}) W p I m Mem Z :=
  extension_property_from valuation_axioms_applied_to_vanishing_ideal valuation_axioms_instance_for_vanishing_ideal h

end open_immersion_smooth_transfer

theorem ideal_sheaf_open_immersion_over_field (k : Type u) [Field k] : ideal_sheaf_open_immersion_class.{u} k := by
  refine ⟨?_, ?_, ?_⟩
  · intro V W f hf J left_kernel_of_one_minus_eps
    have : IsOpenImmersion f := hf
    exact gen_generic_preservation.open_immersion_preserves_gen_generic left_kernel_of_one_minus_eps f
  · intro V W f hf D
    have : IsOpenImmersion f := hf
    exact open_immersion_smooth_transfer.open_immersion_of_comap_subscheme f D (ideal_sheaf_comap_subscheme_map f D) (comap_subscheme_map_commutes f D)
  · intro V W f hf p D hD
    have : IsOpenImmersion f := hf
    exact open_immersion_smooth_transfer.comap_preserves_admissibility f p D hD

theorem ideal_sheaf_relation.ideal_sheaf_open_immersion_pullback {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : ideal_sheaf_relation W p I m Mem Z) {V : Scheme.{u}} (f : V ⟶ W)
    [IsOpenImmersion f] :
    ideal_sheaf_relation V (f ≫ p) (I.comap f) m (f.base ⁻¹' Mem) (Z.comap f) :=
  h.open_immersion_preserves_gen_generic (ideal_sheaf_open_immersion_over_field k) f

end ideal_sheaf_smooth_resolution

end
