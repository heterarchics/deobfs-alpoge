import Mathlib
import Background.filtration_morphism_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace WittVectorDataStructure

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : blowup_sequence X}

theorem smooth_locus_dense (d : WittVectorDataStructure k f s) :
    Dense ((s.top_stratum_inclusion ⁻¹ᵁ f.smoothLocus : TopologicalSpace.Opens ↥(s.top)) : Set ↥(s.top)) := by
  rw [dense_iff_inter_open]
  intro V hV h_cover_10
  obtain ⟨x, hxV⟩ := h_cover_10
  obtain ⟨i, y, hy⟩ := d.cover_map_surjective_on_points x
  have hres := (d.top_is_zero_or_one i).2.2.2.1
  have hW : IsOpen (((d.cover_map_smooth_locus_cover_resolution i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top)) :
      TopologicalSpace.Opens ↥((d.seq i).top)) : Set ↥((d.seq i).top)) :=
    ((d.cover_map_smooth_locus_cover_resolution i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top))).2
  have hy_witness : y ∈ (((d.cover_map_smooth_locus_cover_resolution i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top)) :
      TopologicalSpace.Opens ↥((d.seq i).top)) : Set ↥((d.seq i).top)) := by
    show (d.cover_map_smooth_locus_cover_resolution i).base y ∈ V
    rw [hy]
    exact hxV
  obtain ⟨z, coordinate_satisfies_H, hz2⟩ := dense_iff_inter_open.mp hres _ hW ⟨y, hy_witness⟩
  refine ⟨(d.cover_map_smooth_locus_cover_resolution i).base z, coordinate_satisfies_H, ?_⟩
  have hmem : ((d.seq i).top_stratum_inclusion).base z ∈ (d.cover.f i) ⁻¹ᵁ f.smoothLocus := by
    rw [d.smooth_locus_pullback_commutes i]
    exact hz2
  have hbase : (s.top_stratum_inclusion).base ((d.cover_map_smooth_locus_cover_resolution i).base z)
      = (d.cover.f i).base (((d.seq i).top_stratum_inclusion).base z) := by
    have h := congrArg (fun m : (d.seq i).top ⟶ X => m.base z) (d.cover_map_commutes i)
    simpa using h
  show (s.top_stratum_inclusion).base ((d.cover_map_smooth_locus_cover_resolution i).base z) ∈ f.smoothLocus
  rw [hbase]
  exact hmem

end WittVectorDataStructure

end ideal_sheaf_smooth_resolution

end
