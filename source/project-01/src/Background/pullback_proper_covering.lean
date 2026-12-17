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

def pullback_iso_cover_component (d : WittVectorDataStructure k f s) (i : d.cover.I₀) :
    ((pullback s.top_stratum_inclusion (d.cover.f i) : Scheme.{u}) ≅ (d.seq i).top) :=
  (pullbackSymmetry s.top_stratum_inclusion (d.cover.f i)).trans (d.seq_top_iso_pullback i).symm

theorem pullback_iso_commutes (d : WittVectorDataStructure k f s) (i : d.cover.I₀) :
    (d.pullback_iso_cover_component i).hom ≫ (d.seq i).top_stratum_inclusion = pullback.snd s.top_stratum_inclusion (d.cover.f i) := by
  rw [pullback_iso_cover_component]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← d.iso_hom_comp_pullback_fst_eq_seq_top i, Iso.inv_hom_id_assoc]
  exact pullbackSymmetry_hom_comp_fst _ _

theorem proper_map_of_proper_data (d : WittVectorDataStructure k f s) : IsProper s.top_stratum_inclusion := by
  have key : ∀ i : d.cover.I₀, IsProper (d.seq i).top_stratum_inclusion := by
    intro i
    obtain ⟨-, h, -⟩ := d.top_is_zero_or_one i
    exact h
  obtain ⟨-, h2⟩ := (inferInstance :
    MorphismProperty.IsLocalAtTarget (@IsProper) Scheme.zariskiPrecoverage)
  refine h2 (R := d.cover.presieve₀) d.cover.mem₀ ?_
  intro U g _inst hg
  obtain ⟨i⟩ := hg
  rw [← d.pullback_iso_commutes i]
  have := key i
  infer_instance

end WittVectorDataStructure

end ideal_sheaf_smooth_resolution

end
