import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.pushforward_ideal_filtration
import Background.affine_space_coordinates
import Background.smooth_factorization
import Background.smooth_restriction_pullback
import Background.ideal_sheaf_localization_4
import Background.smooth_invariant_properties
import Background.zero_section_affine
import Background.affine_space_sum_pullback
import Background.affine_space_reindex_iso
import Background.closed_immersion_schemes
import Background.ideal_sheaf_localization
import Background.ideal_sheaf_pullback_6
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem closed_immersion_factors_through_ideal_subscheme {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (I : X.IdealSheafData) (hI : Scheme.Hom.ker i = I) :
    ∃ e : Z ≅ I.subscheme, e.hom ≫ I.subschemeι = i := by
  subst hI
  exact ⟨asIso i.toImage, i.toImage_imageι⟩

theorem closed_immersion_pullback_existence {Z X Z' X' : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (i' : Z' ⟶ X') [IsClosedImmersion i'] (g : X' ⟶ X)
    (h : Scheme.Hom.ker i' = (Scheme.Hom.ker i).comap g) :
    ∃ c : Z' ⟶ Z, IsPullback c i' i g := by
  obtain ⟨e, he⟩ := closed_immersion_factors_through_ideal_subscheme i (Scheme.Hom.ker i) rfl
  obtain ⟨e', coroot_commutes_with_other_e⟩ := closed_immersion_factors_through_ideal_subscheme i' ((Scheme.Hom.ker i).comap g) h
  have h1 : IsPullback e'.hom i' ((Scheme.Hom.ker i).comap g).subschemeι (𝟙 X') :=
    IsPullback.of_horiz_isIso ⟨by rw [coroot_commutes_with_other_e, Category.comp_id]⟩
  have h2 := ideal_sheaf_comap_subscheme_morphism_is_pullback (Scheme.Hom.ker i) g
  have h3 : IsPullback e.inv (Scheme.Hom.ker i).subschemeι i (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq]; exact he.symm⟩
  refine ⟨(e'.hom ≫ ideal_sheaf_comap_subscheme_morphism (Scheme.Hom.ker i) g) ≫ e.inv, ?_⟩
  have h4 := (h1.paste_horiz h2).paste_horiz h3
  rwa [Category.id_comp, Category.comp_id] at h4

abbrev extend_open_to_larger_affine (k : Type u) [Field k] (M p : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens) :
    (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin p))).Opens :=
  (Opens.map (affine_space_reindex_inl k M p).base).obj U

theorem extended_open_range_containment (k : Type u) [Field k] (M p : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens) :
    Set.range ⇑(U.ι ≫ affine_space_incl_left k M p) ⊆ Set.range ⇑(extend_open_to_larger_affine k M p U).ι := by
  have hcomp : (U.ι ≫ affine_space_incl_left k M p) ≫ affine_space_reindex_inl k M p = U.ι := by
    rw [Category.assoc, retraction_composition_is_identity, Category.comp_id]
  rw [Set.range_subset_iff]
  intro x
  have hx : (affine_space_reindex_inl k M p) ((U.ι ≫ affine_space_incl_left k M p) x) = U.ι x :=
    congrArg (fun f : (U : Scheme.{u}) ⟶ affine_space k (ULift.{u, 0} (Fin M)) => ⇑f x) hcomp
  have hmem : (U.ι ≫ affine_space_incl_left k M p) x ∈ extend_open_to_larger_affine k M p U := by
    show (affine_space_reindex_inl k M p) ((U.ι ≫ affine_space_incl_left k M p) x) ∈ U
    rw [hx]
    exact x.2
  exact ⟨⟨(U.ι ≫ affine_space_incl_left k M p) x, hmem⟩, rfl⟩

private theorem retraction_exists_for_extended_open (k : Type u) [Field k] (M p : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens) :
    ∃ z, z ≫ (extend_open_to_larger_affine k M p U).ι = U.ι ≫ affine_space_incl_left k M p ∧
      z ≫ (affine_space_reindex_inl k M p ∣_ U) = 𝟙 _ := by
  have hfac : IsOpenImmersion.lift (extend_open_to_larger_affine k M p U).ι (U.ι ≫ affine_space_incl_left k M p)
        (extended_open_range_containment k M p U) ≫ (affine_space_reindex_inl k M p ⁻¹ᵁ U).ι =
      U.ι ≫ affine_space_incl_left k M p :=
    IsOpenImmersion.lift_fac (extend_open_to_larger_affine k M p U).ι (U.ι ≫ affine_space_incl_left k M p)
      (extended_open_range_containment k M p U)
  refine ⟨IsOpenImmersion.lift (extend_open_to_larger_affine k M p U).ι (U.ι ≫ affine_space_incl_left k M p)
      (extended_open_range_containment k M p U), hfac, ?_⟩
  rw [← cancel_mono (U.ι), Category.assoc, Category.id_comp, morphismRestrict_ι,
    ← Category.assoc, hfac, Category.assoc, retraction_composition_is_identity, Category.comp_id]

def choose_retraction (k : Type u) [Field k] (M p : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens) :=
  (retraction_exists_for_extended_open k M p U).choose

@[simp]
theorem chosen_retraction_compatibility (k : Type u) [Field k] (M p : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens) :
    choose_retraction k M p U ≫ (extend_open_to_larger_affine k M p U).ι = U.ι ≫ affine_space_incl_left k M p :=
  (retraction_exists_for_extended_open k M p U).choose_spec.1

@[simp]
theorem chosen_retraction_compatibility_postcompose (k : Type u) [Field k] (M p : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens) {Z : Scheme.{u}}
    (g : affine_space k (ULift.{u, 0} (Fin M ⊕ Fin p)) ⟶ Z) :
    choose_retraction k M p U ≫ (extend_open_to_larger_affine k M p U).ι ≫ g = U.ι ≫ affine_space_incl_left k M p ≫ g := by
  rw [← Category.assoc, chosen_retraction_compatibility, Category.assoc]

@[simp]
theorem chosen_retraction_left_inverse (k : Type u) [Field k] (M p : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens) :
    choose_retraction k M p U ≫ (affine_space_reindex_inl k M p ∣_ U) = 𝟙 _ :=
  (retraction_exists_for_extended_open k M p U).choose_spec.2

@[simp]
theorem chosen_retraction_left_inverse_postcompose (k : Type u) [Field k] (M p : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens) {Z : Scheme.{u}}
    (g : (U : Scheme.{u}) ⟶ Z) :
    choose_retraction k M p U ≫ (affine_space_reindex_inl k M p ∣_ U) ≫ g = g := by
  rw [← Category.assoc, chosen_retraction_left_inverse, Category.id_comp]

theorem pullback_square_for_retraction (k : Type u) [Field k] (M p c : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens)
    (q : ↑U ⟶ affine_space k (ULift.{u, 0} (Fin c)))
    (hq : q ≫ affine_space_projection k (ULift.{u, 0} (Fin c)) =
      U.ι ≫ affine_space_projection k (ULift.{u, 0} (Fin M))) :
    IsPullback (choose_retraction k M p U) q (affine_space_hom_extension k M p c U q) (affine_space_incl_left k c p) := by
  have hcomm : choose_retraction k M p U ≫ affine_space_hom_extension k M p c U q = q ≫ affine_space_incl_left k c p := by
    refine (affine_space_projection_pullback k c p).hom_ext ?_ ?_
    · rw [Category.assoc, ← hom_extension_restricts_correctly k M p c U q hq]
      simp
    · rw [Category.assoc, hom_extension_commutes_with_coprojection, chosen_retraction_compatibility_postcompose,
        cross_composition_factorization_n, Category.assoc, cross_composition_factorization_n,
        ← Category.assoc, ← Category.assoc, hq]
  have hs : IsPullback (choose_retraction k M p U ≫ (affine_space_reindex_inl k M p ∣_ U)) q q
      (affine_space_incl_left k c p ≫ affine_space_reindex_inl k c p) := by
    rw [chosen_retraction_left_inverse, retraction_composition_is_identity]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact IsPullback.of_right hs hcomm (hom_extension_is_pullback k M p c U q hq).flip

private theorem coordinate_extraction_composition {k : Type u} [Field k] {T Y : Scheme.{u}}
    {n : Type u} (a : T ⟶ Y) (g : Y ⟶ affine_space k n) (i : n) :
    coordinate_function_ideal_sheaf_smooth_resolution_2 (a ≫ g) i = a.appTop (coordinate_function_ideal_sheaf_smooth_resolution_2 g i) := rfl

theorem vanishing_on_extra_coords_implies_factorization (k : Type u) [Field k] (M p : ℕ) {T : Scheme.{u}}
    (a : T ⟶ affine_space k (ULift.{u, 0} (Fin M ⊕ Fin p)))
    (ha : ∀ j : Fin p, coordinate_function_ideal_sheaf_smooth_resolution_2 a ⟨Sum.inr j⟩ = 0) :
    a ≫ affine_space_reindex_inl k M p ≫ affine_space_incl_left k M p = a := by
  have over_field : (a ≫ affine_space_reindex_inl k M p ≫ affine_space_incl_left k M p) ≫
      affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin p)) =
      a ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin p)) := by
    simp only [Category.assoc, incl_left_comp_proj, reindex_inl_comp_forget]
  have hypothesis_name : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin p),
      coordinate_function_ideal_sheaf_smooth_resolution_2 (a ≫ affine_space_reindex_inl k M p ≫ affine_space_incl_left k M p) i = coordinate_function_ideal_sheaf_smooth_resolution_2 a i := by
    rintro ⟨i | j⟩
    · rw [coordinate_extraction_composition, coordinate_extraction_composition,
        incl_left_coord_inl, reindex_inl_coord, coordinate_function_unfold]
    · rw [coordinate_extraction_composition, coordinate_extraction_composition,
        incl_left_coord_inr_zero, ha j]
      simp
  exact AffineSpace.hom_ext over_field hypothesis_name

def fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3 (c p : ℕ) : ULift.{u, 0} (Fin c ⊕ Fin p) ≃ ULift.{u, 0} (Fin (c + p)) :=
  Equiv.ulift.trans (finSumFinEquiv.trans Equiv.ulift.symm)

theorem fin_sum_equiv_inl_ideal_sheaf_smooth_resolution (c p : ℕ) (i : Fin c) :
    fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c p ⟨Sum.inl i⟩ = ⟨Fin.castAdd p i⟩ :=
  rfl

theorem fin_sum_equiv_inr (c p : ℕ) (j : Fin p) :
    fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c p ⟨Sum.inr j⟩ = ⟨Fin.natAdd c j⟩ :=
  rfl

private theorem coordinate_extraction_under_equiv (k : Type u) [Field k] {n m : Type u}
    (e : n ≃ m) (i : m) :
    coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 e (Spec (CommRingCat.of k))).hom i =
      AffineSpace.coord (Spec (CommRingCat.of k)) (e.symm i) := by
  simp [coordinate_function_ideal_sheaf_smooth_resolution_2]

theorem zero_section_composition_identity (k : Type u) [Field k] (c p : ℕ) :
    zero_section_affine_space k c ≫ affine_space_incl_left k c p ≫
        (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c p) (Spec (CommRingCat.of k))).hom =
      zero_section_affine_space k (c + p) := by
  refine zero_section_unique k (c + p) _ ?_ ?_
  · simp
  · intro i
    obtain ⟨j, rfl⟩ : ∃ j, i = fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c p j :=
      ⟨(fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c p).symm i, ((fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c p).apply_symm_apply i).symm⟩
    have h1 : coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_incl_left k c p ≫
        (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c p) (Spec (CommRingCat.of k))).hom)
          (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c p j) = coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_incl_left k c p) j := by
      rw [coordinate_extraction_composition, coordinate_extraction_under_equiv,
        Equiv.symm_apply_apply, coordinate_function_unfold]
    rw [coordinate_extraction_composition, h1]
    obtain ⟨a | b⟩ := j
    · rw [incl_left_coord_inl]
      exact zero_section_top_coord_zero k c (ULift.up a)
    · rw [incl_left_coord_inr_zero]
      simp

theorem zero_section_kernel_characterization (k : Type u) [Field k] (c p : ℕ) :
    Scheme.Hom.ker (zero_section_affine_space k c ≫ affine_space_incl_left k c p) =
      (coordinate_ideal_sheaf_data k (c + p) Finset.univ).comap
        (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c p) (Spec (CommRingCat.of k))).hom := by
  have hsq : IsPullback (𝟙 (Spec (CommRingCat.of k)))
      (zero_section_affine_space k c ≫ affine_space_incl_left k c p) (zero_section_affine_space k (c + p))
      (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c p) (Spec (CommRingCat.of k))).hom :=
    IsPullback.of_horiz_isIso
      ⟨by
        rw [Category.id_comp, Category.assoc,
          zero_section_composition_identity k c p]⟩
  have h1 := pullback_ker_comap_eq hsq
  rw [scheme_hom_ker_equals_opaque] at h1
  exact h1

namespace smooth_restriction_kernel_properties

private theorem kernel_comap_pullback_smooth_restriction_kernel_properties {Z X X' W : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (g : X' ⟶ X) (j : W ⟶ X') (a : W ⟶ Z)
    (H : IsPullback a j i g) :
    Scheme.Hom.ker j = (Scheme.Hom.ker i).comap g := by
  rw [← H.flip.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

theorem property_preserved_under_coordinate_extension (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k] {M c : ℕ} {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] (p : ℕ)
    (h : smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M))) ρ c) :
    smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin p)))
      (ρ ≫ affine_space_incl_left k M p) (c + p) := by
  intro x
  obtain ⟨U, hxU, q, h_diff_det_3, h_determinant, existence_of_differentiable_determinant_function⟩ := h x
  have : AlgebraicGeometry.Smooth q := h_diff_det_3
  have additive_surjective_kernel_lattice : (Scheme.Hom.ker ρ).comap U.ι = (coordinate_ideal_sheaf_data k c Finset.univ).comap q := existence_of_differentiable_determinant_function
  have hs : IsPullback (choose_retraction k M p U ≫ (affine_space_reindex_inl k M p ∣_ U)) U.ι U.ι
      (affine_space_incl_left k M p ≫ affine_space_reindex_inl k M p) := by
    rw [chosen_retraction_left_inverse, retraction_composition_is_identity]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have hA : IsPullback (choose_retraction k M p U) U.ι (extend_open_to_larger_affine k M p U).ι (affine_space_incl_left k M p) :=
    IsPullback.of_right hs (chosen_retraction_compatibility k M p U)
      (isPullback_morphismRestrict (affine_space_reindex_inl k M p) U)
  obtain ⟨a₀, hB⟩ := closed_immersion_pullback_existence ρ
    ((Scheme.Hom.ker ρ).comap U.ι).subschemeι U.ι (Scheme.IdealSheafData.ker_subschemeι ..)
  have implies_sum_bounds := hB.flip.paste_horiz hA
  have etale_lifting_3 : Scheme.Hom.ker ((Scheme.Hom.ker ρ).comap U.ι).subschemeι =
      (Scheme.Hom.ker (zero_section_affine_space k c)).comap q := by
    rw [Scheme.IdealSheafData.ker_subschemeι, scheme_hom_ker_equals_opaque]
    exact additive_surjective_kernel_lattice
  obtain ⟨c₁, hC⟩ := closed_immersion_pullback_existence (zero_section_affine_space k c)
    ((Scheme.Hom.ker ρ).comap U.ι).subschemeι q etale_lifting_3
  have inv_decomp_hypotheses := hC.flip.paste_horiz (pullback_square_for_retraction k M p c U q h_determinant)
  have affine_extension_pullback : IsPullback (𝟙 (extend_open_to_larger_affine k M p U).toScheme) (affine_space_hom_extension k M p c U q)
      (affine_space_hom_extension k M p c U q ≫
        (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c p) (Spec (CommRingCat.of k))).hom)
      (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c p) (Spec (CommRingCat.of k))).hom :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
  have h_sigma_prop : (zero_section_affine_space k c ≫ affine_space_incl_left k c p) ≫
      (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c p) (Spec (CommRingCat.of k))).hom =
      zero_section_affine_space k (c + p) := by
    rw [Category.assoc, zero_section_composition_identity]
  have h_w_plus_one := inv_decomp_hypotheses.paste_horiz affine_extension_pullback
  rw [Category.comp_id, h_sigma_prop] at h_w_plus_one
  refine ⟨extend_open_to_larger_affine k M p U, ?_, affine_space_hom_extension k M p c U q ≫
      (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c p) (Spec (CommRingCat.of k))).hom, ?_, ?_, ?_⟩
  · show (affine_space_reindex_inl k M p) ((ρ ≫ affine_space_incl_left k M p) x) ∈ U
    have hx1 : (affine_space_reindex_inl k M p) ((ρ ≫ affine_space_incl_left k M p) x) = ρ x :=
      congrArg (fun f : A ⟶ affine_space k (ULift.{u, 0} (Fin M)) => ⇑f x)
        (show (ρ ≫ affine_space_incl_left k M p) ≫ affine_space_reindex_inl k M p = ρ by
          rw [Category.assoc, retraction_composition_is_identity, Category.comp_id])
    rw [hx1]
    exact hxU
  · have : AlgebraicGeometry.Smooth (affine_space_hom_extension k M p c U q) :=
      hom_extension_smooth aeval_homogeneous_scaling_span_integrality_transcendence k M p c U q h_determinant
    infer_instance
  · rw [Category.assoc, reindex_iso_compat_spec_zero_section, hom_extension_commutes_with_projection]
  · show (Scheme.Hom.ker (ρ ≫ affine_space_incl_left k M p)).comap (extend_open_to_larger_affine k M p U).ι =
      (coordinate_ideal_sheaf_data k (c + p) Finset.univ).comap (affine_space_hom_extension k M p c U q ≫
        (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c p) (Spec (CommRingCat.of k))).hom)
    rw [← kernel_comap_pullback_smooth_restriction_kernel_properties (ρ ≫ affine_space_incl_left k M p)
        (extend_open_to_larger_affine k M p U).ι _ _ implies_sum_bounds.flip,
      kernel_comap_pullback_smooth_restriction_kernel_properties (zero_section_affine_space k (c + p))
        (affine_space_hom_extension k M p c U q ≫
          (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c p) (Spec (CommRingCat.of k))).hom) _ _ h_w_plus_one.flip,
      scheme_hom_ker_equals_opaque]

theorem property_preserved_under_composed_extension (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k] {M c : ℕ} {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] (p : ℕ)
    (h : smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M))) ρ c) :
    smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin (M + p))))
      (ρ ≫ affine_space_incl_left k M p ≫
        (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} M p) (Spec (CommRingCat.of k))).hom) (c + p) := by
  have h1 := property_preserved_under_coordinate_extension aeval_homogeneous_scaling_span_integrality_transcendence k ρ p h
  have h2 := h1.property_isomorphism_transport
    (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} M p) (Spec (CommRingCat.of k)))
    (affine_space_projection k (ULift.{u, 0} (Fin (M + p))))
    (reindex_iso_compat_spec_zero_section k (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} M p))
  rwa [Category.assoc] at h2

end smooth_restriction_kernel_properties

end ideal_sheaf_smooth_resolution

end
