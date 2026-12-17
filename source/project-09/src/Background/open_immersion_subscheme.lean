import Mathlib
import Background.locally_principal_ideal_sheaf
import Background.ideal_sheaf_localization_4
import Background.flat_generalizing_map
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace open_immersion_smooth_transfer

private theorem open_immersion_lifts_to_subscheme_data {V W : Scheme.{u}} (f : V ⟶ W)
    [IsOpenImmersion f] (D : W.IdealSheafData) :
    ∃ g : (D.comap f).subscheme ⟶ D.subscheme,
      IsOpenImmersion g ∧ g ≫ D.subschemeι = (D.comap f).subschemeι ≫ f := by
  have h₁ : IsOpenImmersion (Limits.pullback.snd f D.subschemeι) := inferInstance
  have h₂ : IsOpenImmersion (D.comapIso f).hom := inferInstance
  refine ⟨(D.comapIso f).hom ≫ Limits.pullback.snd f D.subschemeι, inferInstance, ?_⟩
  rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
    Scheme.IdealSheafData.comapIso_hom_fst]

theorem open_immersion_of_comap_subscheme {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f]
    (D : W.IdealSheafData) (g : (D.comap f).subscheme ⟶ D.subscheme)
    (hg : g ≫ D.subschemeι = (D.comap f).subschemeι ≫ f) :
    IsOpenImmersion g := by
  obtain ⟨g', hg', h_open_immersion⟩ := open_immersion_lifts_to_subscheme_data f D
  have : Mono D.subschemeι := inferInstance
  have : g = g' := by
    refine (cancel_mono D.subschemeι).mp ?_
    rw [hg, h_open_immersion]
  rw [this]
  exact hg'

theorem comap_preserves_admissibility {V W : Scheme.{u}} {k : Type u} [Field k]
    (f : V ⟶ W) [IsOpenImmersion f] (p : W ⟶ Spec (CommRingCat.of k))
    (D : W.IdealSheafData) (hD : ideal_sheaf_smooth_over_field p D) :
    ideal_sheaf_smooth_over_field (f ≫ p) (D.comap f) := by
  obtain ⟨g, hg, w_lift_eq⟩ := open_immersion_lifts_to_subscheme_data f D
  refine ⟨hD.1.open_immersion_preserves_gen_generic f, ?_⟩
  have : IsOpenImmersion g := hg
  have : AlgebraicGeometry.Smooth g := inferInstance
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (D.subschemeι ≫ p) := hD.2
  have hcomp : (D.comap f).subschemeι ≫ f ≫ p = g ≫ D.subschemeι ≫ p := by
    rw [← Category.assoc, ← w_lift_eq, Category.assoc]
  rw [hcomp]
  infer_instance

end open_immersion_smooth_transfer

end ideal_sheaf_smooth_resolution
