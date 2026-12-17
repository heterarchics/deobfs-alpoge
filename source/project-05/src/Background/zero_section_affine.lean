import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.affine_space_coordinates
import Background.smooth_factorization
import Background.ideal_sheaf_localization_4
import Background.smooth_invariant_properties
import Background.affine_space_sum_pullback
import Background.closed_immersion_schemes
import Background.scheme_tower_limits
import Background.ideal_sheaf_localization
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def zero_section_affine_space (k : Type u) [Field k] (m : ℕ) :
    Spec (CommRingCat.of k) ⟶ affine_space k (ULift.{u, 0} (Fin m)) :=
  AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of k))) (fun _ => 0)

@[simp]
theorem zero_section_retraction (k : Type u) [Field k] (m : ℕ) :
    zero_section_affine_space k m ≫ affine_space_projection k (ULift.{u, 0} (Fin m)) =
      𝟙 (Spec (CommRingCat.of k)) := by
  unfold zero_section_affine_space
  simp

@[simp]
theorem zero_section_compose_then_map (k : Type u) [Field k] (m : ℕ) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    zero_section_affine_space k m ≫ affine_space_projection k (ULift.{u, 0} (Fin m)) ≫ g = g := by
  rw [← Category.assoc, zero_section_retraction, Category.id_comp]

theorem zero_section_coord_zero (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    coordinate_function_ideal_sheaf_smooth_resolution_2 (zero_section_affine_space k m) i = 0 := by
  simp [coordinate_function_unfold, zero_section_affine_space]

@[simp]
theorem zero_section_top_coord_zero (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (zero_section_affine_space k m)))
        (AffineSpace.coord (Spec (CommRingCat.of k)) i) = 0 := by
  simp [zero_section_affine_space]

theorem zero_section_unique (k : Type u) [Field k] (m : ℕ)
    (f : Spec (CommRingCat.of k) ⟶ affine_space k (ULift.{u, 0} (Fin m)))
    (hf : f ≫ affine_space_projection k (ULift.{u, 0} (Fin m)) = 𝟙 (Spec (CommRingCat.of k)))
    (hypothesis_name : ∀ i : ULift.{u, 0} (Fin m), coordinate_function_ideal_sheaf_smooth_resolution_2 f i = 0) :
    f = zero_section_affine_space k m := by
  refine AffineSpace.hom_ext ?_ ?_
  · simpa only [zero_section_affine_space, AffineSpace.homOfVector_over] using hf
  · intro i
    simpa only [zero_section_affine_space, AffineSpace.homOfVector_appTop_coord, coordinate_function_unfold]
      using hypothesis_name i

theorem zero_section_is_closed_immersion (k : Type u) [Field k] (m : ℕ) :
    IsClosedImmersion (zero_section_affine_space k m) := by
  have hsurj : Function.Surjective
      (ConcreteCategory.hom (Scheme.Hom.appTop (zero_section_affine_space k m))) := by
    intro x
    refine ⟨(ConcreteCategory.hom
        (Scheme.Hom.appTop (affine_space_projection k (ULift.{u, 0} (Fin m))))) x, ?_⟩
    have h1 : Scheme.Hom.appTop (affine_space_projection k (ULift.{u, 0} (Fin m))) ≫
        Scheme.Hom.appTop (zero_section_affine_space k m) =
        Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of k))) := by
      rw [← Scheme.Hom.comp_appTop, zero_section_retraction]
    have h2 : (ConcreteCategory.hom (Scheme.Hom.appTop (zero_section_affine_space k m)))
        ((ConcreteCategory.hom
          (Scheme.Hom.appTop (affine_space_projection k (ULift.{u, 0} (Fin m))))) x) =
        (ConcreteCategory.hom
          (Scheme.Hom.appTop (affine_space_projection k (ULift.{u, 0} (Fin m))) ≫
            Scheme.Hom.appTop (zero_section_affine_space k m))) x := by
      simp
    rw [h2, h1]
    simp
  apply IsClosedImmersion.of_surjective_of_isAffine
  exact hsurj

instance zero_section_is_closed_immersion_instance (k : Type u) [Field k] (m : ℕ) :
    IsClosedImmersion (zero_section_affine_space k m) :=
  zero_section_is_closed_immersion k m

private theorem identity_app_top_eq_id (X : Scheme.{u}) :
    Scheme.Hom.appTop (𝟙 X) = 𝟙 (X.presheaf.obj (Opposite.op ⊤)) := by
  simp [Scheme.Hom.appTop]

private theorem iso_appTop_inv_id {X Y : Scheme.{u}} (e : X ≅ Y)
    (x : ↑(X.presheaf.obj (Opposite.op ⊤))) :
    CommRingCat.Hom.hom (Scheme.Hom.appTop e.hom)
        (CommRingCat.Hom.hom (Scheme.Hom.appTop e.inv) x) = x := by
  have h : Scheme.Hom.appTop e.inv ≫ Scheme.Hom.appTop e.hom =
      𝟙 (X.presheaf.obj (Opposite.op ⊤)) := by
    rw [← Scheme.Hom.comp_appTop, e.hom_inv_id, identity_app_top_eq_id]
  have h2 := congrArg (fun φ => CommRingCat.Hom.hom φ x) h
  simpa using h2

private theorem spec_field_nontrivial (k : Type u) [Field k] :
    Nontrivial ↑((Spec (CommRingCat.of k)).presheaf.obj (Opposite.op ⊤)) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h3 := congrArg (fun z => CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of k)).hom z) h
  simp only [map_one, map_zero] at h3
  have h4 : (1 : k) = 0 := h3
  exact one_ne_zero h4

private def mv_polynomial_to_affine_space_ring (k : Type u) [Field k] (m : ℕ) :
    MvPolynomial (ULift.{u, 0} (Fin m)) k →+*
      ↑((affine_space k (ULift.{u, 0} (Fin m))).presheaf.obj (Opposite.op ⊤)) :=
  RingHom.comp
    (CommRingCat.Hom.hom (Scheme.Hom.appTop
      (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).hom))
    (CommRingCat.Hom.hom (Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv)

private theorem mv_poly_to_affine_space_unfold (k : Type u) [Field k] (m : ℕ)
    (x : MvPolynomial (ULift.{u, 0} (Fin m)) k) :
    mv_polynomial_to_affine_space_ring k m x =
      CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).hom)
        (CommRingCat.Hom.hom (Scheme.ΓSpecIso
          (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv x) := rfl

private theorem mv_poly_X_maps_to_coord (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    mv_polynomial_to_affine_space_ring k m (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  have hX : CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv)
        (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv (MvPolynomial.X i) := by
    exact AffineSpace.SpecIso_inv_appTop_coord ..
  rw [mv_poly_to_affine_space_unfold, ← hX]
  exact iso_appTop_inv_id _ _

private theorem surjective_projection_map (k : Type u) [Field k] (m : ℕ) :
    Function.Surjective (mv_polynomial_to_affine_space_ring k m) := by
  intro x
  refine ⟨CommRingCat.Hom.hom (Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).hom
      (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x), ?_⟩
  have hinv : CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv
      (CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).hom
        (CommRingCat.Hom.hom (Scheme.Hom.appTop
          (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x)) =
      CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x := by
    exact CommRingCat.inv_hom_apply ..
  rw [mv_poly_to_affine_space_unfold, hinv, iso_appTop_inv_id]

private theorem poly_minus_constant_in_variable_ideal {σ : Type u} {A : Type u} [CommRing A]
    (p : MvPolynomial σ A) :
    p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈
      Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)) := by
  induction p using MvPolynomial.induction_on
  · rename_i a
    simp only [MvPolynomial.constantCoeff_C, sub_self]
    exact Ideal.zero_mem _
  · rename_i q r hq hr
    have bound_add_diophantine_approximation_bounds_7 : q + r - MvPolynomial.C (MvPolynomial.constantCoeff (q + r)) =
        (q - MvPolynomial.C (MvPolynomial.constantCoeff q)) +
          (r - MvPolynomial.C (MvPolynomial.constantCoeff r)) := by
      simp only [map_add]
      ring
    rw [bound_add_diophantine_approximation_bounds_7]
    exact Ideal.add_mem _ hq hr
  · rename_i q i hq
    have hmul : q * MvPolynomial.X i -
        MvPolynomial.C (MvPolynomial.constantCoeff (q * MvPolynomial.X i)) =
        q * MvPolynomial.X i := by
      simp
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

private theorem kernel_of_eval_at_zero {σ : Type u} {K : Type u} [Field K] {T : Type u}
    [CommRing T] [Nontrivial T] (g : MvPolynomial σ K →+* T)
    (hg : ∀ i, g (MvPolynomial.X i) = 0) :
    RingHom.ker g = Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K)) := by
  have h_deformation : Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K)) ≤ RingHom.ker g := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simpa [RingHom.mem_ker] using hg i
  refine le_antisymm ?_ h_deformation
  intro p hp
  have hsub := poly_minus_constant_in_variable_ideal (σ := σ) (A := K) p
  have h1 : g (p - MvPolynomial.C (MvPolynomial.constantCoeff p)) = 0 :=
    RingHom.mem_ker.mp (h_deformation hsub)
  have hp0 : g p = 0 := RingHom.mem_ker.mp hp
  have h0 : g (MvPolynomial.C (MvPolynomial.constantCoeff p)) = 0 := by
    rw [map_sub, hp0, zero_sub, neg_eq_zero] at h1
    exact h1
  have hc : MvPolynomial.constantCoeff p = 0 := by
    have hinj : Function.Injective (g.comp (MvPolynomial.C : K →+* MvPolynomial σ K)) :=
      RingHom.injective _
    apply hinj
    simpa using h0
  have hpe : p = p - MvPolynomial.C (MvPolynomial.constantCoeff p) := by
    rw [hc, map_zero, sub_zero]
  rw [hpe]
  exact hsub

private theorem kernel_image_under_surjective_comp {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] (ψ : A →+* B) (hsurj : Function.Surjective ψ) (g : B →+* C) (s : Set A)
    (h : RingHom.ker (g.comp ψ) = Ideal.span s) :
    RingHom.ker g = Ideal.span (ψ '' s) := by
  have h1 : Ideal.comap ψ (RingHom.ker g) = Ideal.span s := by
    rw [← h]
    ext x
    simp [RingHom.mem_ker, Ideal.mem_comap]
  have h2 : Ideal.map ψ (Ideal.comap ψ (RingHom.ker g)) = RingHom.ker g :=
    Ideal.map_comap_of_surjective ψ hsurj _
  rw [← h2, h1, Ideal.map_span]

private theorem kernel_of_scheme_hom_is_coord_ideal (k : Type u) [Field k] (m : ℕ) :
    RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop (zero_section_affine_space k m))) =
      Ideal.span (Set.range fun i : Fin m =>
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)) := by
  have := spec_field_nontrivial k
  have hcomp : RingHom.ker
      ((CommRingCat.Hom.hom (Scheme.Hom.appTop (zero_section_affine_space k m))).comp
        (mv_polynomial_to_affine_space_ring k m)) =
      Ideal.span (Set.range
        (MvPolynomial.X : ULift.{u, 0} (Fin m) → MvPolynomial (ULift.{u, 0} (Fin m)) k)) := by
    refine kernel_of_eval_at_zero _ ?_
    intro i
    rw [RingHom.comp_apply, mv_poly_X_maps_to_coord k m i]
    exact zero_section_top_coord_zero k m i
  have main := kernel_image_under_surjective_comp (mv_polynomial_to_affine_space_ring k m)
    (surjective_projection_map k m)
    (CommRingCat.Hom.hom (Scheme.Hom.appTop (zero_section_affine_space k m))) _ hcomp
  rw [main]
  congr 1
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, rfl⟩ := hp
    exact ⟨j.down, (mv_poly_X_maps_to_coord k m j).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨MvPolynomial.X (ULift.up.{u, 0} i), Set.mem_range_self _,
      mv_poly_X_maps_to_coord k m (ULift.up.{u, 0} i)⟩

theorem scheme_hom_ker_equals_opaque (k : Type u) [Field k] (m : ℕ) :
    Scheme.Hom.ker (zero_section_affine_space k m) = coordinate_ideal_sheaf_data k m Finset.univ := by
  have : QuasiCompact (zero_section_affine_space k m) := inferInstance
  have existence_of_differentiable_determinant_function : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app (zero_section_affine_space k m) ⊤)) =
      Ideal.span (Set.range fun i : Fin m =>
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)) :=
    kernel_of_scheme_hom_is_coord_ideal k m
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  rw [coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3]
  simpa using existence_of_differentiable_determinant_function

private theorem composition_coord_compatibility {k : Type u} [Field k]
    {Y Z : Scheme.{u}} {n : Type u} (f : Y ⟶ Z) (g : Z ⟶ affine_space k n) (i : n) :
    coordinate_function_ideal_sheaf_smooth_resolution_2 (f ≫ g) i =
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) (coordinate_function_ideal_sheaf_smooth_resolution_2 g i) := by
  rw [coordinate_function_unfold, coordinate_function_unfold, Scheme.Hom.comp_appTop]
  rfl

@[simp]
theorem retraction_composition_is_identity (k : Type u) [Field k] (n m : ℕ) :
    affine_space_incl_left k n m ≫ affine_space_reindex_inl k n m = 𝟙 (affine_space k (ULift.{u, 0} (Fin n))) := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, reindex_inl_comp_forget, incl_left_comp_proj, Category.id_comp]
  · rintro ⟨a⟩
    have h : coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_incl_left k n m ≫ affine_space_reindex_inl k n m) (ULift.up.{u, 0} a) =
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) := by
      rw [composition_coord_compatibility, coordinate_function_unfold (affine_space_reindex_inl k n m),
        reindex_inl_coord, ← coordinate_function_unfold, incl_left_coord_inl]
    rw [← coordinate_function_unfold, h]
    simp

@[simp]
theorem retraction_post_composition_identity (k : Type u) [Field k] (n m : ℕ) {Z : Scheme.{u}}
    (g : affine_space k (ULift.{u, 0} (Fin n)) ⟶ Z) :
    affine_space_incl_left k n m ≫ affine_space_reindex_inl k n m ≫ g = g := by
  rw [← Category.assoc, retraction_composition_is_identity, Category.id_comp]

@[simp]
theorem second_retraction_composition_is_identity (k : Type u) [Field k] (n m : ℕ) :
    affine_space_incl_right k n m ≫ affine_space_reindex_inr k n m = 𝟙 (affine_space k (ULift.{u, 0} (Fin m))) := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, reindex_inr_comp_forget, incl_right_comp_proj, Category.id_comp]
  · rintro ⟨b⟩
    have h : coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_incl_right k n m ≫ affine_space_reindex_inr k n m) (ULift.up.{u, 0} b) =
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b) := by
      rw [composition_coord_compatibility, coordinate_function_unfold (affine_space_reindex_inr k n m),
        reindex_inr_coord, ← coordinate_function_unfold, incl_right_coord_inr]
    rw [← coordinate_function_unfold, h]
    simp

@[simp]
theorem second_retraction_post_composition_identity (k : Type u) [Field k] (n m : ℕ) {Z : Scheme.{u}}
    (g : affine_space k (ULift.{u, 0} (Fin m)) ⟶ Z) :
    affine_space_incl_right k n m ≫ affine_space_reindex_inr k n m ≫ g = g := by
  rw [← Category.assoc, second_retraction_composition_is_identity, Category.id_comp]

theorem cross_composition_factorization_n (k : Type u) [Field k] (n m : ℕ) :
    affine_space_incl_left k n m ≫ affine_space_reindex_inr k n m =
      affine_space_projection k (ULift.{u, 0} (Fin n)) ≫ zero_section_affine_space k m := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, reindex_inr_comp_forget, incl_left_comp_proj, Category.assoc,
      zero_section_retraction, Category.comp_id]
  · rintro ⟨b⟩
    have h : coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_incl_left k n m ≫ affine_space_reindex_inr k n m) (ULift.up.{u, 0} b) = 0 := by
      rw [composition_coord_compatibility, coordinate_function_unfold (affine_space_reindex_inr k n m),
        reindex_inr_coord, ← coordinate_function_unfold, incl_left_coord_inr_zero]
    have h2 : coordinate_function_ideal_sheaf_smooth_resolution_2
        (affine_space_projection k (ULift.{u, 0} (Fin n)) ≫ zero_section_affine_space k m)
        (ULift.up.{u, 0} b) = 0 := by
      rw [composition_coord_compatibility, zero_section_coord_zero, map_zero]
    rw [← coordinate_function_unfold, ← coordinate_function_unfold, h, h2]

theorem cross_composition_factorization_m (k : Type u) [Field k] (n m : ℕ) :
    affine_space_incl_right k n m ≫ affine_space_reindex_inl k n m =
      affine_space_projection k (ULift.{u, 0} (Fin m)) ≫ zero_section_affine_space k n := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, reindex_inl_comp_forget, incl_right_comp_proj, Category.assoc,
      zero_section_retraction, Category.comp_id]
  · rintro ⟨a⟩
    have h : coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_incl_right k n m ≫ affine_space_reindex_inl k n m) (ULift.up.{u, 0} a) = 0 := by
      rw [composition_coord_compatibility, coordinate_function_unfold (affine_space_reindex_inl k n m),
        reindex_inl_coord, ← coordinate_function_unfold, incl_right_coord_inl_zero]
    have h2 : coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_projection k (ULift.{u, 0} (Fin m)) ≫
        zero_section_affine_space k n) (ULift.up.{u, 0} a) = 0 := by
      rw [composition_coord_compatibility, zero_section_coord_zero]
      simp
    rw [← coordinate_function_unfold, ← coordinate_function_unfold, h, h2]

theorem kernel_of_via_comap_ideal_sheaf_smooth_resolution_2 (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k] (n m : ℕ) :
    Scheme.Hom.ker (affine_space_incl_left k n m) =
      (Scheme.Hom.ker (zero_section_affine_space k m)).comap (affine_space_reindex_inr k n m) := by
  have hsmooth : AlgebraicGeometry.Smooth (affine_space_reindex_inr k n m) := affine_space_projection_smooth aeval_homogeneous_scaling_span_integrality_transcendence k n m
  have homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat (affine_space_reindex_inr k n m) := inferInstance
  have h_det_norm_lower_bound : IsPullback (affine_space_projection k (ULift.{u, 0} (Fin n)))
      (affine_space_incl_left k n m ≫ affine_space_reindex_inl k n m)
      (zero_section_affine_space k m ≫ affine_space_projection k (ULift.{u, 0} (Fin m)))
      (affine_space_projection k (ULift.{u, 0} (Fin n))) := by
    rw [retraction_composition_is_identity, zero_section_retraction]
    exact IsPullback.id_vert _
  have hsq : IsPullback (affine_space_projection k (ULift.{u, 0} (Fin n))) (affine_space_incl_left k n m)
      (zero_section_affine_space k m) (affine_space_reindex_inr k n m) :=
    IsPullback.of_bot h_det_norm_lower_bound (cross_composition_factorization_n k n m).symm
      (affine_space_projection_pullback k n m).flip
  have : QuasiCompact (zero_section_affine_space k m) := inferInstance
  have : QuasiCompact (affine_space_incl_left k n m) := quasi_compact_pullback_desc hsq
  exact pullback_ker_comap_eq hsq

private theorem is_pullback_square_ideal_sheaf_smooth_resolution (k : Type u) [Field k] (n m : ℕ) :
    IsPullback (affine_space_projection k (ULift.{u, 0} (Fin m))) (affine_space_incl_right k n m)
      (zero_section_affine_space k n) (affine_space_reindex_inl k n m) := by
  have h0 : IsPullback (𝟙 (affine_space k (ULift.{u, 0} (Fin m))))
      (affine_space_projection k (ULift.{u, 0} (Fin m)))
      (affine_space_projection k (ULift.{u, 0} (Fin m)))
      (𝟙 (Spec (CommRingCat.of k))) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have s : IsPullback (affine_space_projection k (ULift.{u, 0} (Fin m)))
      (affine_space_incl_right k n m ≫ affine_space_reindex_inr k n m)
      (zero_section_affine_space k n ≫ affine_space_projection k (ULift.{u, 0} (Fin n)))
      (affine_space_projection k (ULift.{u, 0} (Fin m))) := by
    rw [second_retraction_composition_is_identity, zero_section_retraction]
    exact h0.flip
  exact IsPullback.of_bot s (cross_composition_factorization_m k n m).symm
    (affine_space_projection_pullback k n m)

theorem kernel_of_via_comap_ideal_sheaf_smooth_resolution_3 (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k] (n m : ℕ) :
    Scheme.Hom.ker (affine_space_incl_right k n m) =
      (Scheme.Hom.ker (zero_section_affine_space k n)).comap (affine_space_reindex_inl k n m) := by
  have hsmooth : AlgebraicGeometry.Smooth (affine_space_reindex_inl k n m) := affine_space_inclusion_smooth aeval_homogeneous_scaling_span_integrality_transcendence k n m
  have homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat (affine_space_reindex_inl k n m) := inferInstance
  have integral_valued_implies_bounded_denominator : AlgebraicGeometry.QuasiCompact (zero_section_affine_space k n) := inferInstance
  have norm_inv_two_rat_le_one : AlgebraicGeometry.QuasiCompact (affine_space_incl_right k n m) := inferInstance
  exact pullback_ker_comap_eq (is_pullback_square_ideal_sheaf_smooth_resolution k n m)

theorem smooth_of_fin_sum_right (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin n ⊕ Fin m)))
      (affine_space_incl_left k n m) m := by
  have homogeneous_submodule_as_span : AlgebraicGeometry.Smooth (affine_space_reindex_inr k n m) := affine_space_projection_smooth aeval_homogeneous_scaling_span_integrality_transcendence k n m
  intro x
  refine ⟨⊤, ?_, (⊤ : (affine_space k (ULift.{u, 0} (Fin n ⊕ Fin m))).Opens).ι ≫
      affine_space_reindex_inr k n m, ?_, ?_, ?_⟩
  · trivial
  · infer_instance
  · rw [Category.assoc, reindex_inr_comp_forget]
  · rw [ideal_sheaf_data_restrict_eq_comap, kernel_of_via_comap_ideal_sheaf_smooth_resolution_2 aeval_homogeneous_scaling_span_integrality_transcendence, scheme_hom_ker_equals_opaque,
      Scheme.IdealSheafData.comap_comp]

theorem smooth_of_fin_sum_left (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin n ⊕ Fin m)))
      (affine_space_incl_right k n m) n := by
  have hsmooth : AlgebraicGeometry.Smooth (affine_space_reindex_inl k n m) := affine_space_inclusion_smooth aeval_homogeneous_scaling_span_integrality_transcendence k n m
  intro x
  refine ⟨⊤, by simp, (⊤ : (affine_space k (ULift.{u, 0} (Fin n ⊕ Fin m))).Opens).ι ≫
      affine_space_reindex_inl k n m, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, reindex_inl_comp_forget]
  · rw [ideal_sheaf_data_restrict_eq_comap, kernel_of_via_comap_ideal_sheaf_smooth_resolution_3 aeval_homogeneous_scaling_span_integrality_transcendence k n m, scheme_hom_ker_equals_opaque k n]
    simp [Scheme.IdealSheafData.comap_comp]

end ideal_sheaf_smooth_resolution

end
