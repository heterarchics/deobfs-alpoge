import Mathlib
import Background.filtration_morphism_data
import Background.good_resolution_criterion
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace WittVectorDataStructure

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : blowup_sequence X}

private theorem base_composition_pointwise {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (z : ↥A) :
    (a ≫ b).base z = b.base (a.base z) := by
  simp

private theorem scheme_iso_inv_base_left_inverse {A B : Scheme.{u}} (e : A ≅ B) (z : ↥B) :
    e.hom.base (e.inv.base z) = z := by
  rw [← base_composition_pointwise, e.inv_hom_id]
  simp

private theorem comap_support_iff {Z W : Scheme.{u}} (g : Z ⟶ W) (I : W.IdealSheafData)
    (z : ↥Z) (hz : g.base z ∈ I.support) : z ∈ (I.comap g).support := by
  rw [Scheme.IdealSheafData.support_comap]
  exact hz

theorem closed_set_membership_in_data (d : WittVectorDataStructure k f s) :
    s.strata_in_set ((singular_locus_closed f : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  intro i hi x hx
  obtain ⟨i₀, u, hu⟩ : ∃ (i₀ : d.cover.I₀) (u : ↥(d.cover.X i₀)),
      (d.cover.f i₀).base u = (s.stratum_inclusion i).base x := by
    obtain ⟨u, hu⟩ := d.cover.covers ((s.stratum_inclusion i).base x)
    exact ⟨d.cover.idx ((s.stratum_inclusion i).base x), u, hu⟩
  obtain ⟨w, hw1, exists_lift_with_decomposition⟩ := Scheme.Pullback.exists_preimage_pullback u x hu
  have w_j_eq_val : (pullback.fst (d.cover.f i₀) (s.stratum_inclusion i)).base w = u := hw1
  have h_pullback_base : (pullback.snd (d.cover.f i₀) (s.stratum_inclusion i)).base w = x := exists_lift_with_decomposition
  have hws : w ∈ ((s.center i).comap (pullback.snd (d.cover.f i₀) (s.stratum_inclusion i))).support := by
    refine comap_support_iff _ _ _ ?_
    rw [h_pullback_base]
    exact hx
  obtain ⟨l, hl, hr⟩ := (d.center_index_support_iff i₀ i hi).2 ⟨w, hws⟩
  subst hr
  have ht : ((d.local_resolution_iso i₀ l hl.le).inv.base w) ∈ ((d.seq i₀).center l).support := by
    rw [d.center_comap_pullback_snd_eq i₀ l hl]
    refine comap_support_iff _ _ _ ?_
    rw [base_composition_pointwise, scheme_iso_inv_base_left_inverse, h_pullback_base]
    exact hx
  have key : ((d.seq i₀).stratum_inclusion l).base ((d.local_resolution_iso i₀ l hl.le).inv.base w)
      = (pullback.fst (d.cover.f i₀) (s.stratum_inclusion (d.tsum_sigma_equiv_reindex i₀ l))).base w := by
    rw [← d.local_resolution_iso_fst_compat i₀ l hl.le, base_composition_pointwise, scheme_iso_inv_base_left_inverse]
  have hres := d.top_is_zero_or_one i₀
  unfold ideal_sheaf_smooth_resolution.is_good_resolution at hres
  obtain ⟨-, -, -, -, hC, -⟩ := hres
  have h_c_le_t : ((d.seq i₀).stratum_inclusion l).base ((d.local_resolution_iso i₀ l hl.le).inv.base w) ∈
      ((singular_locus_closed (d.cover.f i₀ ≫ f) : TopologicalSpace.Closeds ↥(d.cover.X i₀)) :
        Set ↥(d.cover.X i₀)) := hC l hl _ ht
  rw [← d.closed_support_preimage_eq i₀] at h_c_le_t
  have hfin : (d.cover.f i₀).base
      (((d.seq i₀).stratum_inclusion l).base ((d.local_resolution_iso i₀ l hl.le).inv.base w)) ∈
      ((singular_locus_closed f : TopologicalSpace.Closeds ↥X) : Set ↥X) := h_c_le_t
  show (s.stratum_inclusion (d.tsum_sigma_equiv_reindex i₀ l)).base x ∈
    ((singular_locus_closed f : TopologicalSpace.Closeds ↥X) : Set ↥X)
  rw [← hu, ← w_j_eq_val, ← key]
  exact hfin

end WittVectorDataStructure

end ideal_sheaf_smooth_resolution
