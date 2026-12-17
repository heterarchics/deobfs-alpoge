import Mathlib
import Background.filtration_morphism_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace WittVectorDataStructure

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : blowup_sequence X}

theorem simplicial_compatibility (d : WittVectorDataStructure k f s) (j : d.cover.I₀) :
    d.cover_map_smooth_locus_cover_resolution j ≫ (s.top_stratum_inclusion ≫ f) = (d.seq j).top_stratum_inclusion ≫ (d.cover.f j ≫ f) := by
  rw [← Category.assoc, d.cover_map_commutes j, Category.assoc]

private theorem smooth_localizes_to_ring_hom_smooth {A B : Scheme.{u}} [AlgebraicGeometry.IsAffine B]
    (g : A ⟶ B) (𝒲 : Scheme.OpenCover.{u, u} A)
    [∀ i, AlgebraicGeometry.IsAffine (𝒲.X i)]
    (hg : AlgebraicGeometry.Smooth g) (i : 𝒲.I₀) :
    RingHom.Smooth ((𝒲.f i ≫ g).appTop.hom) :=
  (AlgebraicGeometry.HasRingHomProperty.iff_of_source_openCover 𝒲).mp hg i

private theorem smooth_of_local_ring_hom_smooth {A B : Scheme.{u}} [AlgebraicGeometry.IsAffine B]
    (g : A ⟶ B) (𝒲 : Scheme.OpenCover.{u, u} A)
    [∀ i, AlgebraicGeometry.IsAffine (𝒲.X i)]
    (h : ∀ i : 𝒲.I₀, RingHom.Smooth ((𝒲.f i ≫ g).appTop.hom)) :
    AlgebraicGeometry.Smooth g :=
  (AlgebraicGeometry.HasRingHomProperty.iff_of_source_openCover 𝒲).mpr h

private theorem smooth_composition_from_cover_data (d : WittVectorDataStructure k f s) (j : d.cover.I₀) :
    AlgebraicGeometry.Smooth (d.cover_map_smooth_locus_cover_resolution j ≫ (s.top_stratum_inclusion ≫ f)) := by
  rw [d.simplicial_compatibility j]
  exact (d.top_is_zero_or_one j).1

private theorem ring_hom_smooth_from_affine_subcover (d : WittVectorDataStructure k f s) (j : d.cover.I₀)
    (a : ((d.seq j).top.affineCover).I₀) :
    RingHom.Smooth (((((d.seq j).top.affineCover).f a ≫ d.cover_map_smooth_locus_cover_resolution j)
      ≫ (s.top_stratum_inclusion ≫ f)).appTop.hom) := by
  have h := smooth_localizes_to_ring_hom_smooth (d.cover_map_smooth_locus_cover_resolution j ≫ (s.top_stratum_inclusion ≫ f))
    ((d.seq j).top.affineCover) (smooth_composition_from_cover_data d j) a
  rw [Category.assoc]
  exact h

theorem smooth_structure_morphism (d : WittVectorDataStructure k f s) :
    AlgebraicGeometry.Smooth (s.top_stratum_inclusion ≫ f) := by
  have h_periodic_affine : ∀ i : (d.open_cover_construction.bind fun j => (d.open_cover_construction.X j).affineCover).I₀,
      AlgebraicGeometry.IsAffine
        ((d.open_cover_construction.bind fun j => (d.open_cover_construction.X j).affineCover).X i) := by
    rintro ⟨j, a⟩
    exact inferInstanceAs (AlgebraicGeometry.IsAffine (((d.open_cover_construction.X j).affineCover).X a))
  refine smooth_of_local_ring_hom_smooth (s.top_stratum_inclusion ≫ f)
    (d.open_cover_construction.bind fun j => (d.open_cover_construction.X j).affineCover) ?_
  rintro ⟨j, a⟩
  exact ring_hom_smooth_from_affine_subcover d j a

end WittVectorDataStructure

end ideal_sheaf_smooth_resolution

end
