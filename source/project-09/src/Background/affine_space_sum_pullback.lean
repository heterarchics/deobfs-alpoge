import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.pushforward_ideal_filtration
import Background.affine_space_coordinates
import Background.smooth_invariant_properties
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def affine_space_sum_map {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u}) {X : Scheme.{u}}
    (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    X ⟶ AffineSpace n S :=
  AffineSpace.homOfVector (f ≫ AffineSpace n₁ S ↘ S)
    (fun i =>
      Sum.elim (fun a => f.appTop (AffineSpace.coord S a))
        (fun b => g.appTop (AffineSpace.coord S b)) (e.symm i))

@[simp]
theorem affine_space_sum_map_inl_coord {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) (a : n₁) :
    (affine_space_sum_map e S f g).appTop (AffineSpace.coord S (e (Sum.inl a))) =
      f.appTop (AffineSpace.coord S a) := by
  simp [affine_space_sum_map]

@[simp]
theorem affine_space_sum_map_inr_coord {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) (b : n₂) :
    (affine_space_sum_map e S f g).appTop (AffineSpace.coord S (e (Sum.inr b))) =
      g.appTop (AffineSpace.coord S b) := by
  simp [affine_space_sum_map]

theorem affine_space_sum_map_base_compatible {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    affine_space_sum_map e S f g ≫ AffineSpace n S ↘ S = f ≫ AffineSpace n₁ S ↘ S := by
  simp [affine_space_sum_map]

private theorem glue_left_reindex_composition {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    affine_space_sum_map e S f g ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) = f := by
  refine AffineSpace.hom_ext ?_ (fun a => ?_)
  · simp [affine_space_sum_map]
  · rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp

private theorem glue_right_reindex_composition {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S)
    (hfg : f ≫ (AffineSpace n₁ S ↘ S) = g ≫ (AffineSpace n₂ S ↘ S)) :
    affine_space_sum_map e S f g ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) = g := by
  refine AffineSpace.hom_ext ?_ (fun b => ?_)
  · simpa [affine_space_sum_map] using hfg
  · rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp

private theorem glue_uniqueness {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S)
    (m : X ⟶ AffineSpace n S)
    (h₁ : m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) = f)
    (h₂ : m ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) = g) :
    m = affine_space_sum_map e S f g := by
  refine AffineSpace.hom_ext ?_ (fun i => ?_)
  · have h : (m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a))) ≫
        (AffineSpace n₁ S ↘ S) = f ≫ (AffineSpace n₁ S ↘ S) := by rw [h₁]
    simpa [affine_space_sum_map] using h
  · obtain ⟨j, rfl⟩ : ∃ j, e j = i := ⟨e.symm i, e.apply_symm_apply i⟩
    obtain (a | b) := j
    · have h : (m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a))).appTop
          (AffineSpace.coord S a) = f.appTop (AffineSpace.coord S a) := by rw [h₁]
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
      simpa using h
    · have h : (m ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b))).appTop
          (AffineSpace.coord S b) = g.appTop (AffineSpace.coord S b) := by rw [h₂]
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
      simpa using h

theorem affine_space_sum_is_pullback {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u}) :
    IsPullback
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := by
  have hcomm : CommSq
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := ⟨by simp⟩
  have h_nilpotent_2 : Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) ≫
      (AffineSpace n₁ S ↘ S) =
      Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) ≫
      (AffineSpace n₂ S ↘ S) := Limits.pullback.condition
  have hA : affine_space_sum_map e S
      (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S)) ≫
      AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) =
      Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) :=
    glue_left_reindex_composition e S _ _
  have hB : affine_space_sum_map e S
      (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S)) ≫
      AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) =
      Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) :=
    glue_right_reindex_composition e S _ _ h_nilpotent_2
  have fiber_product_construction : (𝟙 (AffineSpace n S)) = affine_space_sum_map e S
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b))) :=
    glue_uniqueness e S _ _ _ (Category.id_comp _) (Category.id_comp _)
  refine IsPullback.of_iso_pullback hcomm
    { hom := Limits.pullback.lift _ _ hcomm.w
      inv := affine_space_sum_map e S
        (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
        (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      hom_inv_id := ?_
      inv_hom_id := ?_ }
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _)
  · rw [fiber_product_construction]
    refine glue_uniqueness e S _ _ _ ?_ ?_
    · rw [Category.assoc, hA]
      exact Limits.pullback.lift_fst _ _ _
    · rw [Category.assoc, hB]
      exact Limits.pullback.lift_snd _ _ _
  · refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
      exact hA
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
      exact hB

theorem affine_space_sum_inl_inr_is_pullback (n₁ n₂ : Type u) (S : Scheme.{u}) :
    IsPullback
      (AffineSpace.reindex (S := S) (Sum.inl : n₁ → n₁ ⊕ n₂))
      (AffineSpace.reindex (S := S) (Sum.inr : n₂ → n₁ ⊕ n₂))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := by
  have h := affine_space_sum_is_pullback (Equiv.refl (n₁ ⊕ n₂)) S
  exact h

def ulift_fin_sum_equiv (n m : ℕ) :
    (ULift.{u} (Fin n) ⊕ ULift.{u} (Fin m)) ≃ ULift.{u} (Fin n ⊕ Fin m) where
  toFun := Sum.elim (fun a => ULift.up (Sum.inl a.down)) (fun b => ULift.up (Sum.inr b.down))
  invFun := fun i =>
    Sum.elim (fun a => Sum.inl (ULift.up a)) (fun b => Sum.inr (ULift.up b)) i.down
  left_inv := by rintro (⟨a⟩ | ⟨b⟩) <;> rfl
  right_inv := by rintro ⟨a | b⟩ <;> rfl

@[simp]
theorem ulift_fin_sum_equiv_inl (n m : ℕ) (a : Fin n) :
    ulift_fin_sum_equiv.{u} n m (Sum.inl (ULift.up a)) = ULift.up (Sum.inl a) := rfl

@[simp]
theorem ulift_fin_sum_equiv_inr (n m : ℕ) (b : Fin m) :
    ulift_fin_sum_equiv.{u} n m (Sum.inr (ULift.up b)) = ULift.up (Sum.inr b) := rfl

@[simp]
theorem ulift_fin_sum_equiv_symm_inl (n m : ℕ) (a : Fin n) :
    (ulift_fin_sum_equiv.{u} n m).symm (ULift.up (Sum.inl a)) = Sum.inl (ULift.up a) := rfl

@[simp]
theorem ulift_fin_sum_equiv_symm_inr (n m : ℕ) (b : Fin m) :
    (ulift_fin_sum_equiv.{u} n m).symm (ULift.up (Sum.inr b)) = Sum.inr (ULift.up b) := rfl

def affine_space_reindex_inr (k : Type u) [Field k] (n m : ℕ) :
    affine_space k (ULift.{u} (Fin n ⊕ Fin m)) ⟶ affine_space k (ULift.{u} (Fin m)) :=
  AffineSpace.reindex (S := Spec (CommRingCat.of k))
    (fun j : ULift.{u} (Fin m) => (ULift.up (Sum.inr j.down) : ULift.{u} (Fin n ⊕ Fin m)))

def affine_space_reindex_inl (k : Type u) [Field k] (n m : ℕ) :
    affine_space k (ULift.{u} (Fin n ⊕ Fin m)) ⟶ affine_space k (ULift.{u} (Fin n)) :=
  AffineSpace.reindex (S := Spec (CommRingCat.of k))
    (fun j : ULift.{u} (Fin n) => (ULift.up (Sum.inl j.down) : ULift.{u} (Fin n ⊕ Fin m)))

@[simp]
theorem reindex_inr_comp_forget (k : Type u) [Field k] (n m : ℕ) :
    affine_space_reindex_inr k n m ≫ affine_space_projection k (ULift.{u} (Fin m)) =
      affine_space_projection k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [affine_space_reindex_inr]

@[simp]
theorem reindex_inr_coord (k : Type u) [Field k] (n m : ℕ) (j : Fin m) :
    (affine_space_reindex_inr k n m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr j) : ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [affine_space_reindex_inr]

@[simp]
theorem reindex_inl_comp_forget (k : Type u) [Field k] (n m : ℕ) :
    affine_space_reindex_inl k n m ≫ affine_space_projection k (ULift.{u} (Fin n)) =
      affine_space_projection k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [affine_space_reindex_inl]

@[simp]
theorem reindex_inl_coord (k : Type u) [Field k] (n m : ℕ) (j : Fin n) :
    (affine_space_reindex_inl k n m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inl j) : ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [affine_space_reindex_inl]

theorem affine_space_projection_pullback (k : Type u) [Field k] (n m : ℕ) :
    IsPullback (affine_space_reindex_inl k n m) (affine_space_reindex_inr k n m)
      (affine_space_projection k (ULift.{u} (Fin n)))
      (affine_space_projection k (ULift.{u} (Fin m))) :=
  affine_space_sum_is_pullback (ulift_fin_sum_equiv.{u} n m) (Spec (CommRingCat.of k))

theorem affine_space_projection_smooth (hs : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (affine_space_reindex_inr k n m) :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth)
    (affine_space_projection_pullback k n m) (hs k n)

theorem affine_space_inclusion_smooth (hs : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (affine_space_reindex_inl k n m) := by
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (affine_space_projection k (ULift.{u} (Fin m))) := hs k m
  have hpb : IsPullback (affine_space_reindex_inl k n m) (affine_space_reindex_inr k n m)
      (affine_space_projection k (ULift.{u} (Fin n)))
      (affine_space_projection k (ULift.{u} (Fin m))) :=
    affine_space_sum_is_pullback (ulift_fin_sum_equiv.{u} n m) (Spec (CommRingCat.of k))
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip aeval_homogeneous_scaling_span_integrality_transcendence

theorem affine_space_sum_smooth (hs : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    AlgebraicGeometry.Smooth (affine_space_projection k (ULift.{u} (Fin n ⊕ Fin m))) := by
  have hn : AlgebraicGeometry.Smooth (affine_space_projection k (ULift.{u} (Fin n))) := hs k n
  have hm : AlgebraicGeometry.Smooth (affine_space_projection k (ULift.{u} (Fin m))) := hs k m
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) := inferInstance
  have hfst : AlgebraicGeometry.Smooth (affine_space_reindex_inl k n m) :=
    hbc.of_isPullback (affine_space_projection_pullback k n m).flip hm
  have hcomp : AlgebraicGeometry.Smooth
      (affine_space_reindex_inl k n m ≫ affine_space_projection k (ULift.{u} (Fin n))) :=
    MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u})
      _ _ hfst hn
  rwa [reindex_inl_comp_forget] at hcomp

def affine_space_hom_extension (k : Type u) [Field k] (n m c : ℕ)
    (U : (affine_space k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affine_space k (ULift.{u} (Fin c))) :
    (affine_space_reindex_inl k n m ⁻¹ᵁ U).toScheme ⟶ affine_space k (ULift.{u} (Fin c ⊕ Fin m)) :=
  AffineSpace.homOfVector
    ((affine_space_reindex_inl k n m ⁻¹ᵁ U).ι ≫ affine_space_projection k (ULift.{u} (Fin n ⊕ Fin m)))
    (fun i =>
      Sum.elim
        (fun a : Fin c =>
          (AlgebraicGeometry.morphismRestrict (affine_space_reindex_inl k n m) U ≫ φ).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a)))
        (fun b : Fin m =>
          ((affine_space_reindex_inl k n m ⁻¹ᵁ U).ι).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k))
              (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m))))
        i.down)

theorem hom_extension_commutes_with_projection (k : Type u) [Field k] (n m c : ℕ)
    (U : (affine_space k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affine_space k (ULift.{u} (Fin c))) :
    affine_space_hom_extension k n m c U φ ≫ affine_space_projection k (ULift.{u} (Fin c ⊕ Fin m)) =
      (affine_space_reindex_inl k n m ⁻¹ᵁ U).ι ≫ affine_space_projection k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [affine_space_hom_extension]

theorem hom_extension_commutes_with_coprojection (k : Type u) [Field k] (n m c : ℕ)
    (U : (affine_space k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affine_space k (ULift.{u} (Fin c))) :
    affine_space_hom_extension k n m c U φ ≫ affine_space_reindex_inr k c m =
      (affine_space_reindex_inl k n m ⁻¹ᵁ U).ι ≫ affine_space_reindex_inr k n m := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, reindex_inr_comp_forget, Category.assoc, reindex_inr_comp_forget, hom_extension_commutes_with_projection]
  · rintro ⟨j⟩
    simp only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [reindex_inr_coord, reindex_inr_coord]
    simp [affine_space_hom_extension]

theorem hom_extension_restricts_correctly (k : Type u) [Field k] (n m c : ℕ)
    (U : (affine_space k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affine_space k (ULift.{u} (Fin c)))
    (hφ : φ ≫ affine_space_projection k (ULift.{u} (Fin c)) =
      U.ι ≫ affine_space_projection k (ULift.{u} (Fin n))) :
    AlgebraicGeometry.morphismRestrict (affine_space_reindex_inl k n m) U ≫ φ =
      affine_space_hom_extension k n m c U φ ≫ affine_space_reindex_inl k c m := by
  refine AffineSpace.hom_ext ?_ ?_
  · have h1 : (AlgebraicGeometry.morphismRestrict (affine_space_reindex_inl k n m) U ≫ φ) ≫
        affine_space_projection k (ULift.{u} (Fin c)) =
        (affine_space_reindex_inl k n m ⁻¹ᵁ U).ι ≫ affine_space_projection k (ULift.{u} (Fin n ⊕ Fin m)) := by
      rw [Category.assoc, hφ, morphismRestrict_ι_assoc, reindex_inl_comp_forget]
    have h2 : (affine_space_hom_extension k n m c U φ ≫ affine_space_reindex_inl k c m) ≫
        affine_space_projection k (ULift.{u} (Fin c)) =
        (affine_space_reindex_inl k n m ⁻¹ᵁ U).ι ≫ affine_space_projection k (ULift.{u} (Fin n ⊕ Fin m)) := by
      rw [Category.assoc, reindex_inl_comp_forget, hom_extension_commutes_with_projection]
    exact h1.trans h2.symm
  · rintro ⟨j⟩
    have h : (affine_space_hom_extension k n m c U φ ≫ affine_space_reindex_inl k c m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
        (AlgebraicGeometry.morphismRestrict (affine_space_reindex_inl k n m) U ≫ φ).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_inl_coord]
      simp [affine_space_hom_extension]
    exact h.symm

theorem hom_extension_is_pullback (k : Type u) [Field k] (n m c : ℕ)
    (U : (affine_space k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affine_space k (ULift.{u} (Fin c)))
    (hφ : φ ≫ affine_space_projection k (ULift.{u} (Fin c)) =
      U.ι ≫ affine_space_projection k (ULift.{u} (Fin n))) :
    IsPullback (affine_space_hom_extension k n m c U φ)
      (AlgebraicGeometry.morphismRestrict (affine_space_reindex_inl k n m) U)
      (affine_space_reindex_inl k c m) φ := by
  have term_lgepou : IsPullback (AlgebraicGeometry.morphismRestrict (affine_space_reindex_inl k n m) U)
      (affine_space_reindex_inl k n m ⁻¹ᵁ U).ι U.ι (affine_space_reindex_inl k n m) :=
    AlgebraicGeometry.isPullback_morphismRestrict (affine_space_reindex_inl k n m) U
  have h_nonzero_points_sum := term_lgepou.paste_vert (affine_space_projection_pullback k n m)
  have is_pullback_restricted : IsPullback (AlgebraicGeometry.morphismRestrict (affine_space_reindex_inl k n m) U)
      (affine_space_hom_extension k n m c U φ ≫ affine_space_reindex_inr k c m)
      (φ ≫ affine_space_projection k (ULift.{u} (Fin c)))
      (affine_space_projection k (ULift.{u} (Fin m))) := by
    rw [hom_extension_commutes_with_coprojection, hφ]
    exact h_nonzero_points_sum
  exact (is_pullback_restricted.of_bot (hom_extension_restricts_correctly k n m c U φ hφ)
    (affine_space_projection_pullback k c m)).flip

theorem hom_extension_smooth (_hs : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k] (n m c : ℕ)
    (U : (affine_space k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affine_space k (ULift.{u} (Fin c)))
    [AlgebraicGeometry.Smooth φ]
    (hφ : φ ≫ affine_space_projection k (ULift.{u} (Fin c)) =
      U.ι ≫ affine_space_projection k (ULift.{u} (Fin n))) :
    AlgebraicGeometry.Smooth (affine_space_hom_extension k n m c U φ) := by
  have hsmooth : AlgebraicGeometry.Smooth φ := ‹AlgebraicGeometry.Smooth φ›
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth)
    (hom_extension_is_pullback k n m c U φ hφ).flip hsmooth

end ideal_sheaf_smooth_resolution

end
