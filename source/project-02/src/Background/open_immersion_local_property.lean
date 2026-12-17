import Mathlib
import Background.closed_immersion_pullback
import Background.comap_subscheme_isomorphism
import Background.comap_ideal_sheaf
import Background.ideal_sheaf_conditions_2
import Background.open_immersion_factorization
import Background.divisor_cover_construction
import Background.resolution_inductive_hypothesis

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

variable {A B C : Scheme.{u}}

theorem comap_open_immersion_commutes (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (J : B.IdealSheafData) :
    ((J.comap γ).comap W.ι).comap (open_immersion_iso_of_range_eq γ W h).inv = J.comap (open_immersion_image_open γ W h).ι := by
  simp [← open_immersion_iso_inv_fac γ W h]

theorem open_immersion_preimage_base_eq (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (S : Set ↥B) :
    (open_immersion_iso_of_range_eq γ W h).inv.base ⁻¹' (W.ι.base ⁻¹' (γ.base ⁻¹' S))
      = (open_immersion_image_open γ W h).ι.base ⁻¹' S := by
  ext x
  simp [← open_immersion_iso_inv_fac γ W h]

theorem open_immersion_factorization_comp (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (open_immersion_image_open γ W h).ι ≫ f = (open_immersion_iso_of_range_eq γ W h).inv ≫ W.ι ≫ γ ≫ f :=
  (open_immersion_factorization_inv_comp γ W h f).symm

theorem localize_property_local_check
    (hopen : ∀ (k : Type u) [Field k], ideal_sheaf_open_immersion_class k)
    {k : Type u} [Field k] {W W' : Scheme.{u}} (p : W ⟶ Spec (CommRingCat.of k))
    (g : W' ⟶ W) (hg : blowup_boundary_convergence.pointwise_open_immersion g)
    [AlgebraicGeometry.Surjective g]
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
    (h_analytic_at_7 : ideal_sheaf_relation_aux W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g))
    (x : ↥W) :
    ∃ V : W.Opens, x ∈ V ∧
      ideal_sheaf_relation_aux V.toScheme (V.ι ≫ p) (N.comap V.ι) μ (V.ι.base ⁻¹' Mem) (Z.comap V.ι) := by
  obtain ⟨U, hU, hxU⟩ := surjective_open_cover_point_existence g hg x
  refine ⟨open_immersion_image_open g U hU, hxU, ?_⟩
  have hres := h_analytic_at_7.restrict_embedding_to_smaller_subalgebra (hopen k) U
  have pred_trace := ideal_sheaf_relation_aux.predicate_invariant_under_iso_eq_ideal_sheaf_smooth_resolution_3 (open_immersion_iso_of_range_eq g U hU).symm
    (open_immersion_factorization_comp g U hU p) hres
  simp only [Iso.symm_hom, comap_open_immersion_commutes, open_immersion_preimage_base_eq] at pred_trace
  exact pred_trace

def local_property_prop_ideal_sheaf_smooth_resolution : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData),
    (∀ x : ↥W, ∃ V : W.Opens, x ∈ V ∧
      ideal_sheaf_relation_aux V.toScheme (V.ι ≫ p) (N.comap V.ι) μ (V.ι.base ⁻¹' Mem) (Z.comap V.ι)) →
    ideal_sheaf_relation_aux W p N μ Mem Z

theorem local_property_from_surjective
    (hopen : ∀ (k : Type u) [Field k], ideal_sheaf_open_immersion_class k)
    (h_triangle_ineq : local_property_prop_ideal_sheaf_smooth_resolution.{u})
    (k : Type u) [Field k] (W W' : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (g : W' ⟶ W) (hg : blowup_boundary_convergence.pointwise_open_immersion g)
    [AlgebraicGeometry.Surjective g]
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
    (h_analytic_at_7 : ideal_sheaf_relation_aux W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g)) :
    ideal_sheaf_relation_aux W p N μ Mem Z :=
  h_triangle_ineq k W p N μ Mem Z
    (fun x => localize_property_local_check hopen p g hg N μ Mem Z h_analytic_at_7 x)

end ideal_sheaf_smooth_resolution
