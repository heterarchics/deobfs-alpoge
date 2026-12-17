import Mathlib
import Background.closed_immersion_pullback
import Background.scheme_iso_restriction
import Background.ideal_sheaf_conditions_2
import Background.isovariant_data_transport
import Background.scheme_tower_projection
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace isov_data_structure

variable {k : Type u} [Field k]

def boundary_support_set_isovariant_data_transport (D : isov_data_structure.{u} k) : Set ↥D.ratio_preimage_under_embedding :=
  {x : ↥D.ratio_preimage_under_embedding | ∃ J ∈ D.boundary, x ∈ (↑J.support : Set ↥D.ratio_preimage_under_embedding)}

theorem boundary_support_set_iff (D : isov_data_structure.{u} k) (x : ↥D.ratio_preimage_under_embedding) :
    x ∈ D.boundary_support_set_isovariant_data_transport ↔ ∃ J ∈ D.boundary, x ∈ (↑J.support : Set ↥D.ratio_preimage_under_embedding) :=
  Iff.rfl

end isov_data_structure

theorem comap_ideal_sheaf_support {X Y : Scheme.{u}} (f : X ⟶ Y)
    (J : Y.IdealSheafData) (x : ↥X) :
    x ∈ (J.comap f).support ↔ f.base x ∈ J.support := by
  simp only [Scheme.IdealSheafData.support_comap]
  exact Iff.rfl

namespace isov_data_structure

variable {k : Type u} [Field k]

theorem boundary_support_set_under_equiv (D : isov_data_structure.{u} k) {A : Scheme.{u}} (e : A ≅ D.ratio_preimage_under_embedding) :
    (D.image_indices e).boundary_support_set_isovariant_data_transport = e.hom.base ⁻¹' D.boundary_support_set_isovariant_data_transport := by
  ext x
  constructor
  · rintro ⟨J, left_kernel_of_one_minus_eps, hx⟩
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 left_kernel_of_one_minus_eps
    exact ⟨K, hK, (comap_ideal_sheaf_support e.hom K x).1 hx⟩
  · rintro ⟨K, hK, hx⟩
    exact ⟨K.comap e.hom, List.mem_map.2 ⟨K, hK, rfl⟩,
      (comap_ideal_sheaf_support e.hom K x).2 hx⟩

end isov_data_structure

namespace deformation_data_ideal_sheaf_smooth_resolution

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem boundary_support_set_of_step (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    (s.tower_step_to_data i).boundary_support_set_isovariant_data_transport = s.to_ideal_sheaf_data.boundary_support_union i := by
  ext x
  refine Iff.trans (isov_data_structure.boundary_support_set_iff (s.tower_step_to_data i) x) ?_
  exact (tower_with_ideal_data.mem_boundary_support_iff s.to_ideal_sheaf_data i x).symm

end deformation_data_ideal_sheaf_smooth_resolution

structure has_nonempty_center_and_certificate {k : Type u} [Field k] (μ : ℕ) (D : isov_data_structure.{u} k) : Prop where
  center_nonempty : (↑D.center.support : Set ↥D.ratio_preimage_under_embedding).Nonempty
  cert : ideal_sheaf_relation D.ratio_preimage_under_embedding D.stratum_inclusion D.ideal μ D.boundary_support_set_isovariant_data_transport D.center

theorem exists_has_nonempty_center_and_certificate {k : Type u} [Field k] (hT : inductive_hypothesis_statement_ideal_sheaf_smooth_resolution.{u}) (μ : ℕ) :
    transport_invariant (fun D : isov_data_structure.{u} k => has_nonempty_center_and_certificate μ D) := by
  intro D A e hD
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hD.center_nonempty
    refine ⟨e.inv.base x, ?_⟩
    have key : e.hom.base (e.inv.base x) = x := by
      simp
    have hmem : e.hom.base (e.inv.base x) ∈ D.center.support := by
      rw [key]; exact hx
    exact (comap_ideal_sheaf_support e.hom D.center (e.inv.base x)).2 hmem
  · have h_analytic_at_10 := ideal_sheaf_relation.preserved_under_iso_comap hT e hD.cert
    rw [isov_data_structure.boundary_support_set_under_equiv]
    exact h_analytic_at_10

namespace deformation_data_ideal_sheaf_smooth_resolution

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem sequence_center_nonempty_and_certificate (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (μ : ℕ)
    (hs : ∀ i < s.toscheme_tower.length, has_nonempty_center_and_certificate μ (s.tower_step_to_data i)) :
    (∀ i < s.to_ideal_sheaf_data.length,
        (↑(s.to_ideal_sheaf_data.center i).support : Set ↥(s.to_ideal_sheaf_data.blowup_sequence_term i)).Nonempty) ∧
      (∀ i < s.to_ideal_sheaf_data.length,
        ideal_sheaf_relation (s.to_ideal_sheaf_data.blowup_sequence_term i) (s.to_ideal_sheaf_data.composed_projection i) (s.to_ideal_sheaf_data.ideal i) μ
          (s.to_ideal_sheaf_data.boundary_support_union i) (s.to_ideal_sheaf_data.center i)) := by
  constructor
  · intro i hi
    have hi' : i < s.toscheme_tower.length := by
      rw [← s.to_ideal_sheaf_data_length_eq]; exact hi
    exact (hs i hi').center_nonempty
  · intro i hi
    have hi' : i < s.toscheme_tower.length := by
      rw [← s.to_ideal_sheaf_data_length_eq]; exact hi
    have h := (hs i hi').cert
    rw [s.boundary_support_set_of_step i] at h
    rw [to_ideal_sheaf_data_comp_proj_eq]
    exact h

end deformation_data_ideal_sheaf_smooth_resolution

end ideal_sheaf_smooth_resolution

end
