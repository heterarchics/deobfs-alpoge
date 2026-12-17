import Mathlib
import Background.noetherian_preservation
import Background.noetherian_affine_morphisms
import Background.closed_immersion_pullback
import Background.list_take_sheaf_equiv
import Background.base_change_boundary
import Background.inductive_tower_preservation
import Background.boundary_ideal_sheaf_2
import Background.krull_dim_subscheme
import Background.boundary_resolution
import Background.divisor_cover_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

private theorem ideal_sheaf_data_erase_preserves_relation {X Y : Scheme.{u}} (p : Y ⟶ X)
    (B : List X.IdealSheafData) (E' : List Y.IdealSheafData) (j : ℕ)
    (h_sup_le_sup : torsion_data.equivalent_non_top (List.map (fun D => D.comap p) B) E')
    (h_intro_134 : List.take (j + 1) E' = List.take (j + 1) (List.map (fun D => D.comap p) B))
    (hj : j < B.length) (h_j_le_e : j < E'.length) :
    torsion_data.equivalent_non_top (List.take (E'.length - 1) (E'.eraseIdx j))
      (List.map (fun D => D.comap p) (List.take (B.length - 1) (B.eraseIdx j))) := by
  have e1 : List.take (E'.length - 1) (E'.eraseIdx j) = E'.eraseIdx j :=
    List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt h_j_le_e))
  have e2 : List.take (B.length - 1) (B.eraseIdx j) = B.eraseIdx j :=
    List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt hj))
  rw [e1, e2, ← List.eraseIdx_map]
  exact h_sup_le_sup.symm.eraseIdx_respects_relation j h_intro_134

private theorem set_of_contained_in_closed_is_closed {X : Type u} [TopologicalSpace X]
    (base_result_concludes_main_package : ∀ x : X, IsOpen (connectedComponent x)) (P : Set X) :
    IsClosed {x : X | connectedComponent x ⊆ P} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨connectedComponent x, ?_, base_result_concludes_main_package x, mem_connectedComponent⟩
  intro y hy
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx ⊢
  intro hsub
  refine hx ?_
  rw [connectedComponent_eq hy]
  exact hsub

theorem boundary_erase_preserves_relation_over_field (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData)
    (h_sup_le_sup : torsion_data.equivalent_non_top (T.base_change_along_field_ext K f).boundary E')
    (h_intro_134 : List.take (j + 1) E' = List.take (j + 1) (T.base_change_along_field_ext K f).boundary)
    (h_j_le_e : j < E'.length) :
    torsion_data.equivalent_non_top
      (List.take (E'.length - 1)
        ((boundary_comap_identity ((T.base_change_along_field_ext K f).set_boundary E')).eraseIdx j))
      (List.map (fun D => D.comap (pullback_fst_specialization_map T K f))
        (List.take (T.boundary.length - 1) ((boundary_comap_identity T).eraseIdx j))) := by
  rw [boundary_comap_identity_eq_self ((T.base_change_along_field_ext K f).set_boundary E'), boundary_comap_identity_eq_self T]
  exact ideal_sheaf_data_erase_preserves_relation (pullback_fst_specialization_map T K f) T.boundary E' j h_sup_le_sup h_intro_134 hj h_j_le_e

theorem boundary_erase_property (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) : boundary_kernel_preimage_is_open T j hj := by
  intro h
  have := hV.noetherian_scheme_from_condition
  have := ideal_sheaf_smooth_resolution.subscheme_noetherian (T.boundary.get ⟨j, hj⟩)
  have noetherian_space_inst : TopologicalSpace.NoetherianSpace
      ↥((boundary_open_subscheme_opens T j hj h).toScheme) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace ↥(boundary_connected_component_set T j hj))
  have hqc : AlgebraicGeometry.QuasiCompact
      ((boundary_open_subscheme_opens T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) := by
    constructor
    intro V _ _
    exact TopologicalSpace.NoetherianSpace.isCompact _
  have hclosed : IsClosed (boundary_connected_component_set T j hj) :=
    set_of_contained_in_closed_is_closed
      (fun x => connected_component_is_open_noetherian _ x) _
  have hinj : Function.Injective ⇑(T.boundary.get ⟨j, hj⟩).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι).injective
  have h_zero_locus_prop : IsClosed (⇑(T.boundary.get ⟨j, hj⟩).subschemeι '' boundary_connected_component_set T j hj) :=
    (Scheme.Hom.isClosedEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι).isClosedMap _ hclosed
  have hU : Set.range ⇑(boundary_open_subscheme_opens T j hj h).ι = boundary_connected_component_set T j hj :=
    Scheme.Opens.range_ι _
  have hcomp : ⇑((boundary_open_subscheme_opens T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
      = ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ∘ ⇑(boundary_open_subscheme_opens T j hj h).ι := by
    funext x
    simp
  have hrange :
      Set.range ⇑((boundary_open_subscheme_opens T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
        = ⇑(T.boundary.get ⟨j, hj⟩).subschemeι '' boundary_connected_component_set T j hj := by
    rw [hcomp, Set.range_comp, hU]
  have hsupp : ((AlgebraicGeometry.Scheme.Hom.ker
        ((boundary_open_subscheme_opens T j hj h).ι ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι)).support : Set ↥T.scheme)
      = closure (Set.range
          ⇑((boundary_open_subscheme_opens T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
  rw [hsupp, hrange, h_zero_locus_prop.closure_eq]
  exact Set.preimage_image_eq _ hinj

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution
