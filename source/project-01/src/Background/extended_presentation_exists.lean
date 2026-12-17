import Mathlib
import Background.blowup_factorization
import Background.affine_space_coordinates
import Background.smooth_factorization
import Background.smooth_invariant_properties
import Background.closed_immersion_retraction
import Background.smooth_closed_immersion_ext
import Background.affine_space_reindex_iso
import Background.smooth_base_change_finite_type
import Background.closed_immersion_resolution
import Background.affine_coordinate_extension
import Background.local_chart_smooth
import Background.scheme_dim_torsion_data
import Background.affine_embedding_tower

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

structure extended_presentation_data {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} {analytic_shift_preservation : V ⟶ Spec (CommRingCat.of k)}
    {G : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma} (P : closed_immersion_data G) (H : smooth_closed_immersion_data k V analytic_shift_preservation)
    (u : V ⟶ Y) (r : ℕ) (y : ↥V) extends local_chart_data_ideal_sheaf_smooth_resolution G H u y where
  threshold : ℕ
  presentation : ∀ N : ℕ, threshold ≤ N →
    ∃ σ : ambient_affine_space ⟶ affine_space k (ULift.{u, 0} (Fin (P.dim + N + 1))),
      AlgebraicGeometry.IsClosedImmersion σ ∧
      σ ≫ affine_space_projection k (ULift.{u, 0} (Fin (P.dim + N + 1))) = ambient_structure_morphism ∧
      smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin (P.dim + N + 1)))) σ
        (P.dim_2 + (N - r) + 1)
  lower_bound_tower_growth_height_inequalities : r ≤ threshold

theorem extended_presentation_exists (hS : smooth_closed_immersion_extension_prop.{u})
    (eval_homogeneous_scaling_integral_nullstellensatz : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) (analytic_shift_preservation : V ⟶ Spec (CommRingCat.of k))
    (G : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (P : closed_immersion_data G) (H : smooth_closed_immersion_data k V analytic_shift_preservation)
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ indexed_family_pullback_along_sigma = analytic_shift_preservation) (y : ↥V) :
    Nonempty (extended_presentation_data P H u r y) := by
  classical
  obtain ⟨V₀, h_open_2, h_open_cover_2, A', h_admissibility_3, h_witness_120, h_witness_111, obtain_result, h_last_witness_3, gg, h_g_exists, hgp, pair_element, h_j_bound_3,
      h_decomp_tuple, N₀, h_preserved, hpres⟩ :=
    hS k Y V G.ambient_affine_space indexed_family_pullback_along_sigma analytic_shift_preservation G.ambient_structure_morphism G.emb G.comp_eq P.dim P.dim_2 P.toAffine
      P.to_affine_comp_eq P.closed_imm_data r u hu y
  have := h_witness_120
  have := h_witness_111
  have := obtain_result
  have := h_last_witness_3
  have := h_g_exists
  have := h_j_bound_3
  obtain ⟨σ₀, h_sigma_zero, obtain_sigma, h_pres_3⟩ := hpres N₀ le_rfl
  have := h_sigma_zero
  have is_closed_emb : AlgebraicGeometry.IsClosedImmersion H.emb := H.is_closed_immersion_2
  have hind := H.emb.isClosedEmbedding.toIsEmbedding.toIsInducing
  obtain ⟨Ω, sym_implies, h_omega_open_2⟩ := hind.isOpen_iff.mp V₀.isOpen
  have h_y_in_omega : H.emb.base y ∈ Ω := by
    have h0 : y ∈ ⇑H.emb.base ⁻¹' Ω := by rw [h_omega_open_2]; exact h_open_2
    exact h0
  obtain ⟨h_witness_2_2, h_min_image_5, hyU, term_vmbqkh⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen H.ambient_affine_space)
      (U := (⟨Ω, sym_implies⟩ : H.ambient_affine_space.Opens)) (x := H.emb.base y) h_y_in_omega
  obtain ⟨func, rfl⟩ := h_min_image_5
  have y_in_invertible_opens : y ∈ (H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen func) := hyU
  have hsub : (H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen func) ≤ V₀ := by
    intro x hx
    have hx1 : H.emb.base x ∈ H.ambient_affine_space.basicOpen func := hx
    have hx2 : x ∈ ⇑H.emb.base ⁻¹' Ω := term_vmbqkh hx1
    rw [h_omega_open_2] at hx2
    exact hx2
  obtain ⟨L, hL⟩ : ∃ L : Γ(affine_space k (ULift.{u, 0} (Fin (P.dim + N₀))), ⊤),
      (ConcreteCategory.hom (Scheme.Hom.appTop (pair_element ≫ σ₀))) L
        = (ConcreteCategory.hom (Scheme.Hom.appTop (V₀.ι ≫ H.emb))) func :=
    ⟨_, preimage_section_maps_to_original k (P.dim + N₀) (pair_element ≫ σ₀) _⟩
  obtain ⟨h_gamma_exists_3, hopen⟩ : ∃ h_gamma_exists_3 : Γ(A', ⊤),
      pair_element ⁻¹ᵁ (A'.basicOpen h_gamma_exists_3) = V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen func) := by
    refine ⟨(ConcreteCategory.hom (Scheme.Hom.appTop σ₀)) L, ?_⟩
    have eA : A'.basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop σ₀)) L)
        = σ₀ ⁻¹ᵁ ((affine_space k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L) :=
      (Scheme.preimage_basicOpen σ₀ L).symm
    have e1 : pair_element ⁻¹ᵁ
          (σ₀ ⁻¹ᵁ ((affine_space k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L))
        = (pair_element ≫ σ₀) ⁻¹ᵁ
          ((affine_space k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L) := rfl
    have eB : (pair_element ≫ σ₀) ⁻¹ᵁ
          ((affine_space k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L)
        = (↑V₀ : Scheme.{u}).basicOpen
            ((ConcreteCategory.hom (Scheme.Hom.appTop (pair_element ≫ σ₀))) L) :=
      Scheme.preimage_basicOpen _ _
    have e2 : V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen func)
        = (V₀.ι ≫ H.emb) ⁻¹ᵁ (H.ambient_affine_space.basicOpen func) := rfl
    have inverse_twelve_k_sq : (V₀.ι ≫ H.emb) ⁻¹ᵁ (H.ambient_affine_space.basicOpen func)
        = (↑V₀ : Scheme.{u}).basicOpen
            ((ConcreteCategory.hom (Scheme.Hom.appTop (V₀.ι ≫ H.emb))) func) :=
      Scheme.preimage_basicOpen _ _
    rw [eA, e1, eB, hL, e2, inverse_twelve_k_sq]
  obtain ⟨θ, hθ⟩ : ∃ θ : (H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen func).toScheme ≅
      (pair_element ⁻¹ᵁ A'.basicOpen h_gamma_exists_3).toScheme,
      θ.hom ≫ ((pair_element ⁻¹ᵁ A'.basicOpen h_gamma_exists_3).ι ≫ V₀.ι)
        = (H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen func).ι := by
    have hrange : Set.range ⇑(H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen func).ι.base
        = Set.range ⇑((pair_element ⁻¹ᵁ A'.basicOpen h_gamma_exists_3).ι ≫ V₀.ι).base := by
      have hcomp : Set.range ⇑((pair_element ⁻¹ᵁ A'.basicOpen h_gamma_exists_3).ι ≫ V₀.ι).base
          = ⇑V₀.ι.base '' Set.range ⇑(pair_element ⁻¹ᵁ A'.basicOpen h_gamma_exists_3).ι.base := by
        simp [Set.range_comp]
      rw [hcomp, hopen, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      have h4 : (↑(V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen func)) : Set ↥V₀.toScheme)
          = ⇑V₀.ι.base ⁻¹' (↑(H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen func) : Set ↥V) := rfl
      rw [h4, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
      exact (Set.inter_eq_self_of_subset_left (fun x hx => hsub hx)).symm
    exact ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq _ _ hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have h_theta_5 : (θ.hom ≫ (pair_element ⁻¹ᵁ A'.basicOpen h_gamma_exists_3).ι) ≫ V₀.ι
      = (H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen func).ι := by
    rw [Category.assoc]; exact hθ
  have h_is_pullback_3 : CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict pair_element (A'.basicOpen h_gamma_exists_3))
      ((pair_element ⁻¹ᵁ A'.basicOpen h_gamma_exists_3).ι ≫ (V₀.ι ≫ u)) ((A'.basicOpen h_gamma_exists_3).ι ≫ gg) G.emb :=
    (AlgebraicGeometry.isPullback_morphismRestrict pair_element (A'.basicOpen h_gamma_exists_3)).paste_vert h_decomp_tuple
  have hcomm : CategoryTheory.CommSq θ.hom
      ((H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen func).ι ≫ u)
      ((pair_element ⁻¹ᵁ A'.basicOpen h_gamma_exists_3).ι ≫ (V₀.ι ≫ u)) (𝟙 Y) := by
    constructor
    rw [Category.comp_id, ← Category.assoc, ← Category.assoc, h_theta_5]
  have hiso : CategoryTheory.IsPullback θ.hom
      ((H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen func).ι ≫ u)
      ((pair_element ⁻¹ᵁ A'.basicOpen h_gamma_exists_3).ι ≫ (V₀.ι ≫ u)) (𝟙 Y) :=
    CategoryTheory.IsPullback.of_horiz_isIso hcomm
  have h_aux_9 : CategoryTheory.IsPullback
      (θ.hom ≫ AlgebraicGeometry.morphismRestrict pair_element (A'.basicOpen h_gamma_exists_3))
      ((H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen func).ι ≫ u)
      ((A'.basicOpen h_gamma_exists_3).ι ≫ gg) G.emb := by
    have h5 := hiso.paste_horiz h_is_pullback_3
    rwa [Category.id_comp] at h5
  have h_is_affine_5 : AlgebraicGeometry.IsAffine (A'.basicOpen h_gamma_exists_3).toScheme :=
    (AlgebraicGeometry.isAffineOpen_top A').basicOpen h_gamma_exists_3
  refine ⟨{
    func := func
    mem_domain := y_in_invertible_opens
    ambient_affine_space := (A'.basicOpen h_gamma_exists_3).toScheme
    ambient_structure_morphism := (A'.basicOpen h_gamma_exists_3).ι ≫ h_admissibility_3
    ambient_affine := h_is_affine_5
    ambient_smooth := by infer_instance
    ambient_locally_finite_type := by infer_instance
    h_quasi_compact_19 := by infer_instance
    ambient_space_morphism := (A'.basicOpen h_gamma_exists_3).ι ≫ gg
    smooth_4 := by infer_instance
    comp_eq := by rw [Category.assoc, hgp]
    injective_linear_preserves_rank := θ.hom ≫ AlgebraicGeometry.morphismRestrict pair_element (A'.basicOpen h_gamma_exists_3)
    derivative_inj := by
      have : AlgebraicGeometry.IsClosedImmersion
          (AlgebraicGeometry.morphismRestrict pair_element (A'.basicOpen h_gamma_exists_3)) := by infer_instance
      infer_instance
    isPullback := h_aux_9
    threshold := N₀
    lower_bound_tower_growth_height_inequalities := h_preserved
    presentation := by
      intro N hN
      obtain ⟨σ, h_extra_84, h_preserved_4, h_pres⟩ := hpres N hN
      have := h_extra_84
      refine ⟨basic_open_to_affine_space_morphism k (P.dim + N) σ h_gamma_exists_3 ≫
          (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} (P.dim + N) 1)
            (Spec (CommRingCat.of k))).hom, by infer_instance, ?_, ?_⟩
      · rw [Category.assoc, reindex_iso_compat_spec_zero_section]
        exact basic_open_embedding_commutes_with_projection k (P.dim + N) σ h_gamma_exists_3 h_admissibility_3 h_preserved_4
      · exact rank_bound_increment_ideal_sheaf_smooth_resolution eval_homogeneous_scaling_integral_nullstellensatz k (P.dim + N)
          (P.dim_2 + (N - r)) σ h_gamma_exists_3 h_pres }⟩

end ideal_sheaf_smooth_resolution

end
