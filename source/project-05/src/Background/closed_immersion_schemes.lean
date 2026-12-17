import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.affine_space_coordinates
import Background.ideal_sheaf_localization_4
import Background.smooth_morphism_conditions
import Background.smooth_invariant_properties
import Background.smooth_base_change_finite_type
import Background.smooth_resolution_exists
import Background.scheme_tower_limits
import Background.center_pullback_lift
import Background.affine_embedding_tower
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem ideal_sheaf_support_proper {X : Scheme.{u}} [IrreducibleSpace ↥X]
    (I : X.IdealSheafData) (h : (↑I.support : Set ↥X) ≠ Set.univ) :
    gen_generic_preservation I := by
  intro T hT hsub
  have huniv : IsIrreducible (Set.univ : Set ↥X) := IrreducibleSpace.isIrreducible_univ ↥X
  have hle : (Set.univ : Set ↥X) ⊆ T := hT.2 huniv (Set.subset_univ T)
  exact h (Set.univ_subset_iff.mp (hle.trans hsub))

private theorem closed_immersion_base_injective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] : Function.Injective ⇑f.base :=
  (Scheme.Hom.isClosedEmbedding f).injective

private theorem closed_immersion_range_is_closed {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] : IsClosed (Set.range ⇑f.base) :=
  (Scheme.Hom.isClosedEmbedding f).isClosed_range

private theorem closed_immersion_kernel_support_eq_range {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] :
    ((Scheme.Hom.ker f).support : Set ↥Y) = Set.range ⇑f.base := by
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := (closed_immersion_range_is_closed f).closure_eq
  simp [Scheme.Hom.support_ker, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]

theorem ker_closed_immersion_comp {Y A A' : Scheme.{u}} (j : Y ⟶ A) (i : A ⟶ A')
    [IsClosedImmersion j] [IsClosedImmersion i] [IrreducibleSpace ↥A']
    (h : gen_generic_preservation (Scheme.Hom.ker j)) :
    gen_generic_preservation (Scheme.Hom.ker (j ≫ i)) := by
  refine ideal_sheaf_support_proper _ ?_
  rw [closed_immersion_kernel_support_eq_range (j ≫ i)]
  intro hrange
  have hsurj : ∀ z : ↥A', ∃ y : ↥Y, (j ≫ i).base y = z := by
    intro z
    have hz : z ∈ Set.range ⇑(j ≫ i).base := by
      rw [hrange]
      exact Set.mem_univ z
    exact Set.mem_range.mp hz
  obtain ⟨a'⟩ : Nonempty ↥A' := inferInstance
  obtain ⟨y, -⟩ := hsurj a'
  have surjective_j : ∀ b : ↥A, ∃ y' : ↥Y, j.base y' = b := by
    intro b
    obtain ⟨y', hy'⟩ := hsurj (i.base b)
    refine ⟨y', closed_immersion_base_injective i ?_⟩
    simpa using hy'
  refine h (irreducibleComponent (j.base y))
    (irreducibleComponent_mem_irreducibleComponents _) ?_
  rw [closed_immersion_kernel_support_eq_range j]
  intro b _
  exact Set.mem_range.mpr (surjective_j b)

private theorem scheme_appTop_comp {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (x : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (a ≫ b))) x
      = (ConcreteCategory.hom (Scheme.Hom.appTop a))
          ((ConcreteCategory.hom (Scheme.Hom.appTop b)) x) := by
  have h : Scheme.Hom.appTop (a ≫ b) = Scheme.Hom.appTop b ≫ Scheme.Hom.appTop a := by
    simp
  rw [h]
  rfl

theorem is_closed_immersion_of_coord_surj {R : CommRingCat.{u}} {N M : Type u}
    (f : AffineSpace N (Spec R) ⟶ AffineSpace M (Spec R))
    (over_field : f ≫ (AffineSpace M (Spec R) ↘ Spec R) = (AffineSpace N (Spec R) ↘ Spec R))
    (hypothesis_name : ∀ i : N, ∃ s : ↑((AffineSpace M (Spec R)).presheaf.obj (Opposite.op ⊤)),
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) s = AffineSpace.coord (Spec R) i) :
    IsClosedImmersion f := by
  choose s hs using hypothesis_name
  have h_forall_i_4 : ∀ i : N,
      (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s)))
        (AffineSpace.coord (Spec R) i) = s i := by
    intro i
    simp [AffineSpace.homOfVector_appTop_coord]
  have key : f ≫ AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s
      = 𝟙 (AffineSpace N (Spec R)) := by
    apply AffineSpace.hom_ext
    · simp [over_field]
    · intro i
      rw [scheme_appTop_comp, h_forall_i_4 i, hs i]
      simp
  have hsurj : Function.Surjective (ConcreteCategory.hom (Scheme.Hom.appTop f)) := by
    intro x
    refine ⟨(ConcreteCategory.hom (Scheme.Hom.appTop
      (AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s))) x, ?_⟩
    have h : (ConcreteCategory.hom (Scheme.Hom.appTop
          (f ≫ AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s))) x
        = (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (AffineSpace N (Spec R))))) x := by
      rw [key]
    rw [scheme_appTop_comp] at h
    simpa using h
  exact IsClosedImmersion.of_surjective_of_isAffine f hsurj

def affine_space_incl_left (k : Type u) [Field k] (n m : ℕ) :
    affine_space k (ULift.{u, 0} (Fin n)) ⟶ affine_space k (ULift.{u, 0} (Fin n ⊕ Fin m)) :=
  AffineSpace.homOfVector (affine_space_projection k (ULift.{u, 0} (Fin n)))
    (extend_coordinates_left n m (𝟙 (affine_space k (ULift.{u, 0} (Fin n)))))

def affine_space_incl_right (k : Type u) [Field k] (n m : ℕ) :
    affine_space k (ULift.{u, 0} (Fin m)) ⟶ affine_space k (ULift.{u, 0} (Fin n ⊕ Fin m)) :=
  AffineSpace.homOfVector (affine_space_projection k (ULift.{u, 0} (Fin m)))
    (extend_coordinates_right n m (𝟙 (affine_space k (ULift.{u, 0} (Fin m)))))

@[simp]
theorem incl_left_comp_proj (k : Type u) [Field k] (n m : ℕ) :
    affine_space_incl_left k n m ≫ affine_space_projection k (ULift.{u, 0} (Fin n ⊕ Fin m)) =
      affine_space_projection k (ULift.{u, 0} (Fin n)) := by
  simp [affine_space_incl_left]

@[simp]
theorem incl_right_comp_proj (k : Type u) [Field k] (n m : ℕ) :
    affine_space_incl_right k n m ≫ affine_space_projection k (ULift.{u, 0} (Fin n ⊕ Fin m)) =
      affine_space_projection k (ULift.{u, 0} (Fin m)) := by
  simp [affine_space_incl_right]

private theorem identity_coord_eq_affine_coord {k : Type u} [Field k] {N : Type u} (j : N) :
    coordinate_function_ideal_sheaf_smooth_resolution_2 (𝟙 (affine_space k N)) j
      = AffineSpace.coord (Spec (CommRingCat.of k)) j := by
  simp

theorem incl_left_coord_formula (k : Type u) [Field k] (n m : ℕ)
    (i : ULift.{u, 0} (Fin n ⊕ Fin m)) :
    coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_incl_left k n m) i =
      Sum.elim (fun a : Fin n =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        (fun _ : Fin m => 0) i.down := by
  have h : coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_incl_left k n m) i
      = extend_coordinates_left n m (𝟙 (affine_space k (ULift.{u, 0} (Fin n)))) i := by
    simp only [coordinate_function_unfold, affine_space_incl_left, AffineSpace.homOfVector_appTop_coord]
  rw [h]
  obtain ⟨j⟩ := i
  cases j with
  | inl a =>
      show coordinate_function_ideal_sheaf_smooth_resolution_2 (𝟙 (affine_space k (ULift.{u, 0} (Fin n)))) (ULift.up.{u, 0} a)
          = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a)
      exact identity_coord_eq_affine_coord _
  | inr _ => rfl

theorem incl_left_coord_inl (k : Type u) [Field k] (n m : ℕ) (a : Fin n) :
    coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_incl_left k n m) (ULift.up.{u, 0} (Sum.inl a)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) :=
  incl_left_coord_formula k n m (ULift.up.{u, 0} (Sum.inl a))

theorem incl_left_coord_inr_zero (k : Type u) [Field k] (n m : ℕ) (b : Fin m) :
    coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_incl_left k n m) (ULift.up.{u, 0} (Sum.inr b)) = 0 :=
  incl_left_coord_formula k n m (ULift.up.{u, 0} (Sum.inr b))

theorem incl_right_coord_formula (k : Type u) [Field k] (n m : ℕ)
    (i : ULift.{u, 0} (Fin n ⊕ Fin m)) :
    coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_incl_right k n m) i =
      Sum.elim (fun _ : Fin n => 0)
        (fun b : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b)) i.down := by
  have h : coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_incl_right k n m) i
      = extend_coordinates_right n m (𝟙 (affine_space k (ULift.{u, 0} (Fin m)))) i := by
    simp only [coordinate_function_unfold, affine_space_incl_right, AffineSpace.homOfVector_appTop_coord]
  rw [h]
  obtain ⟨j⟩ := i
  cases j with
  | inl _ => rfl
  | inr b =>
      show coordinate_function_ideal_sheaf_smooth_resolution_2 (𝟙 (affine_space k (ULift.{u, 0} (Fin m)))) (ULift.up.{u, 0} b)
          = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b)
      exact identity_coord_eq_affine_coord _

theorem incl_right_coord_inl_zero (k : Type u) [Field k] (n m : ℕ) (a : Fin n) :
    coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_incl_right k n m) (ULift.up.{u, 0} (Sum.inl a)) = 0 :=
  incl_right_coord_formula k n m (ULift.up.{u, 0} (Sum.inl a))

theorem incl_right_coord_inr (k : Type u) [Field k] (n m : ℕ) (b : Fin m) :
    coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_incl_right k n m) (ULift.up.{u, 0} (Sum.inr b)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b) :=
  incl_right_coord_formula k n m (ULift.up.{u, 0} (Sum.inr b))

theorem incl_left_is_closed_immersion (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (affine_space_incl_left k n m) := by
  refine is_closed_immersion_of_coord_surj (affine_space_incl_left k n m)
    (incl_left_comp_proj k n m) ?_
  rintro ⟨a⟩
  refine ⟨AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} (Sum.inl a)), ?_⟩
  have h : coordinate_function_ideal_sheaf_smooth_resolution_2 (affine_space_incl_left k n m) (ULift.up.{u, 0} (Sum.inl a))
      = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) :=
    incl_left_coord_inl k n m a
  exact h

theorem incl_right_is_closed_immersion (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (affine_space_incl_right k n m) := by
  refine is_closed_immersion_of_coord_surj (R := CommRingCat.of k)
    (N := ULift.{u, 0} (Fin m)) (M := ULift.{u, 0} (Fin n ⊕ Fin m))
    (affine_space_incl_right k n m) (incl_right_comp_proj k n m) ?_
  intro i
  refine ⟨AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} (Sum.inr i.down)), ?_⟩
  exact incl_right_coord_formula k n m (ULift.up.{u, 0} (Sum.inr i.down))

instance is_closed_immersion_projection_n (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (affine_space_incl_left k n m) :=
  incl_left_is_closed_immersion k n m

instance is_closed_immersion_projection_m (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (affine_space_incl_right k n m) :=
  incl_right_is_closed_immersion k n m

theorem factor_through_projection_n_eq_hom_of_vector {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ affine_space k (ULift.{u, 0} (Fin n)))
    (hf : f ≫ affine_space_projection k (ULift.{u, 0} (Fin n)) = q) :
    f ≫ affine_space_incl_left k n m = AffineSpace.homOfVector q (extend_coordinates_left n m f) := by
  apply AffineSpace.hom_ext
  · simp [hf]
  · intro i
    obtain ⟨j⟩ := i
    rw [scheme_appTop_comp, AffineSpace.homOfVector_appTop_coord, ← coordinate_function_unfold,
      incl_left_coord_formula]
    cases j with
    | inl _ => rfl
    | inr _ => exact map_zero _

theorem factor_through_projection_m_eq_hom_of_vector {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ affine_space k (ULift.{u, 0} (Fin m)))
    (hf : f ≫ affine_space_projection k (ULift.{u, 0} (Fin m)) = q) :
    f ≫ affine_space_incl_right k n m = AffineSpace.homOfVector q (extend_coordinates_right n m f) := by
  apply AffineSpace.hom_ext
  · simp [hf]
  · rintro ⟨j⟩
    rw [scheme_appTop_comp, AffineSpace.homOfVector_appTop_coord]
    cases j with
    | inl a =>
        have h := incl_right_coord_inl_zero k n m a
        rw [coordinate_function_unfold] at h
        rw [h, map_zero, affine_space_coord_inl_zero]
    | inr b =>
        have h := incl_right_coord_inr k n m b
        rw [coordinate_function_unfold] at h
        rw [h, affine_space_coord_inr_eq_coord, coordinate_function_unfold]

theorem morphism_respects_complexes.to_nnreal_instance {X : Scheme.{u}} (s : blowup_sequence X) :
    morphism_respects_complexes (𝟙 X) s s := by
  refine ⟨rfl, fun i _ => 𝟙 (s.blowup_sequence_term i), by simp, fun i _ => ?_, fun i _ => ?_⟩
  · exact IsPullback.of_id_fst
  · simp

theorem chain_step_from_relation {X : Scheme.{u}} (s t : blowup_sequence X)
    (h : stratification_lift (𝟙 X) s t) (hc : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) :
    s.filtration_isomorphic t := by
  have : AlgebraicGeometry.Surjective (𝟙 X) := inferInstance
  exact morphism_respects_complexes.unique_2 (h.lift_implies_equivalence_under_surjective hc)
    (morphism_respects_complexes.to_nnreal_instance t)

private theorem affine_space_smooth_ideal_sheaf_smooth_resolution_2 (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u)
    [Field k] (n : ℕ) :
    AlgebraicGeometry.Smooth (affine_space_projection k (ULift.{u, 0} (Fin n))) :=
  aeval_homogeneous_scaling_span_integrality_transcendence k n

private theorem affine_space_ideal_sheaf_data_empty (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u)
    [Field k] (n : ℕ) :
    tale_covering_condition (affine_space_projection k (ULift.{u, 0} (Fin n))) [] := by
  have : AlgebraicGeometry.Smooth (affine_space_projection k (ULift.{u, 0} (Fin n))) := aeval_homogeneous_scaling_span_integrality_transcendence k n
  exact smooth_global_condition (affine_space_projection k (ULift.{u, 0} (Fin n)))

def smooth_closed_immersion_data.construct_smooth_closed_immersion_data (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (n : ℕ)
    (e : Y ⟶ affine_space k (ULift.{u, 0} (Fin n))) [IsClosedImmersion e]
    (existence_of_differentiable_determinant_function : gen_generic_preservation (Scheme.Hom.ker e))
    (hcomp : e ≫ affine_space_projection k (ULift.{u, 0} (Fin n)) = p) :
    smooth_closed_immersion_data k Y p where
  ambient_affine_space := affine_space k (ULift.{u, 0} (Fin n))
  ambient_structure_morphism := affine_space_projection k (ULift.{u, 0} (Fin n))
  emb := e
  ambient_affine := by unfold affine_space; infer_instance
  ambient_smooth := affine_space_smooth_ideal_sheaf_smooth_resolution_2 aeval_homogeneous_scaling_span_integrality_transcendence k n
  ambient_locally_finite_type := by unfold affine_space_projection; infer_instance
  h_quasi_compact_19 := by unfold affine_space_projection; infer_instance
  is_closed_immersion_2 := inferInstance
  gen_preservation_2 := existence_of_differentiable_determinant_function
  comp_eq := hcomp
  tale_covering_cond := affine_space_ideal_sheaf_data_empty aeval_homogeneous_scaling_span_integrality_transcendence k n

@[simp]
theorem smooth_closed_immersion_data.construct_smooth_closed_immersion_data_source_eq (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) {k : Type u} [Field k]
    [CharZero k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (n : ℕ)
    (e : Y ⟶ affine_space k (ULift.{u, 0} (Fin n))) [IsClosedImmersion e]
    (existence_of_differentiable_determinant_function : gen_generic_preservation (Scheme.Hom.ker e))
    (hcomp : e ≫ affine_space_projection k (ULift.{u, 0} (Fin n)) = p) :
    (smooth_closed_immersion_data.construct_smooth_closed_immersion_data aeval_homogeneous_scaling_span_integrality_transcendence n e existence_of_differentiable_determinant_function hcomp).ambient_affine_space =
      affine_space k (ULift.{u, 0} (Fin n)) :=
  rfl

end ideal_sheaf_smooth_resolution

end
