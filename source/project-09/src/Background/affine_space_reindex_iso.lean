import Mathlib
import Background.pushforward_ideal_filtration
import Background.affine_space_coordinates
import Background.smooth_factorization
import Background.smooth_restriction_pullback
import Background.smooth_invariant_properties
import Background.zero_section_affine
import Background.smooth_base_change_finite_type
import Background.closed_immersion_resolution
import Background.closed_immersion_schemes
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.scheme_iso_vanishing_ideal

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem reindex_symm_comp_reindex_eq_id {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace.reindex (e.symm : m → n) S ≫ AffineSpace.reindex (e : n → m) S =
      𝟙 (AffineSpace n S) := by
  ext1
  · simp
  · rename_i i
    simp
    show (ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e.symm : m → n) S)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e : n → m) S)))
          (AffineSpace.coord S i)) = AffineSpace.coord S i
    simp

private theorem reindex_comp_reindex_symm_eq_id {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace.reindex (e : n → m) S ≫ AffineSpace.reindex (e.symm : m → n) S =
      𝟙 (AffineSpace m S) := by
  ext1
  · simp
  · rename_i i
    simp
    show (ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e : n → m) S)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e.symm : m → n) S)))
          (AffineSpace.coord S i)) = AffineSpace.coord S i
    simp

def affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace n S ≅ AffineSpace m S where
  hom := AffineSpace.reindex (e.symm : m → n) S
  inv := AffineSpace.reindex (e : n → m) S
  hom_inv_id := reindex_symm_comp_reindex_eq_id e S
  inv_hom_id := reindex_comp_reindex_symm_eq_id e S

@[simp]
theorem affine_space_reindex_iso_hom_eq {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 e S).hom = AffineSpace.reindex (e.symm : m → n) S := rfl

@[simp]
theorem affine_space_reindex_iso_inv_eq {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 e S).inv = AffineSpace.reindex (e : n → m) S := rfl

theorem reindex_iso_compat_projection {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 e S).hom ≫ (AffineSpace m S ↘ S) = (AffineSpace n S ↘ S) := by
  simp [affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3, AffineSpace.reindex]

theorem reindex_iso_compat_morphism {n m : Type u} (e : n ≃ m) (S : Scheme.{u})
    {Z : Scheme.{u}} (g : S ⟶ Z) :
    (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 e S).hom ≫ (AffineSpace m S ↘ S) ≫ g = (AffineSpace n S ↘ S) ≫ g := by
  rw [← Category.assoc, reindex_iso_compat_projection]

theorem reindex_iso_compat_spec_zero_section (k : Type u) [Field k] {n m : Type u} (e : n ≃ m) :
    (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 e (Spec (CommRingCat.of k))).hom ≫ affine_space_projection k m =
      affine_space_projection k n := by
  exact reindex_iso_compat_projection e (Spec (CommRingCat.of k))

theorem spec_equiv_compat (k : Type u) [Field k] {n m : Type u}
    (e : n ≃ m) {Z : Scheme.{u}} (g : Spec (CommRingCat.of k) ⟶ Z) :
    (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 e (Spec (CommRingCat.of k))).hom ≫ affine_space_projection k m ≫ g =
      affine_space_projection k n ≫ g := by
  rw [← Category.assoc, reindex_iso_compat_spec_zero_section]

def fin_sum_fin_equiv_succ (n : ℕ) : ULift.{u, 0} (Fin n ⊕ Fin 1) ≃ ULift.{u, 0} (Fin (n + 1)) :=
  Equiv.ulift.trans (finSumFinEquiv.trans Equiv.ulift.symm)

def extend_closed_immersion_succ {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : smooth_closed_immersion_data k Y p) (n : ℕ)
    (φ : G.ambient_affine_space ≅ affine_space k (ULift.{u, 0} (Fin n))) :
    G.ambient_affine_space ⟶ affine_space k (ULift.{u, 0} (Fin (n + 1))) :=
  φ.hom ≫ affine_space_incl_left k n 1 ≫
    (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_succ.{u} n) (Spec (CommRingCat.of k))).hom

theorem extend_closed_immersion_is_closed {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : smooth_closed_immersion_data k Y p) (n : ℕ)
    (φ : G.ambient_affine_space ≅ affine_space k (ULift.{u, 0} (Fin n))) :
    AlgebraicGeometry.IsClosedImmersion (extend_closed_immersion_succ G n φ) := by
  have h : AlgebraicGeometry.IsClosedImmersion
      (φ.hom ≫ affine_space_incl_left k n 1 ≫
        (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_succ.{u} n) (Spec (CommRingCat.of k))).hom) :=
    inferInstance
  exact h

theorem extend_closed_immersion_compat {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : smooth_closed_immersion_data k Y p) (n : ℕ)
    (φ : G.ambient_affine_space ≅ affine_space k (ULift.{u, 0} (Fin n)))
    (hφ : φ.hom ≫ affine_space_projection k (ULift.{u, 0} (Fin n)) = G.ambient_structure_morphism) :
    extend_closed_immersion_succ G n φ ≫ affine_space_projection k (ULift.{u, 0} (Fin (n + 1))) =
      G.ambient_structure_morphism := by
  have h : extend_closed_immersion_succ G n φ =
      φ.hom ≫ affine_space_incl_left k n 1 ≫
        (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_succ.{u} n) (Spec (CommRingCat.of k))).hom := rfl
  rw [h]
  simp only [Category.assoc]
  rw [reindex_iso_compat_spec_zero_section, incl_left_comp_proj, hφ]

theorem extend_closed_immersion_smooth (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) {k : Type u}
    [Field k] [CharZero k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)}
    (G : smooth_closed_immersion_data k Y p) (n : ℕ)
    (φ : G.ambient_affine_space ≅ affine_space k (ULift.{u, 0} (Fin n))) :
    smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin (n + 1))))
      (extend_closed_immersion_succ G n φ) 1 := by
  have h1 : smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin n ⊕ Fin 1)))
      (affine_space_incl_left k n 1) 1 := smooth_of_fin_sum_right aeval_homogeneous_scaling_span_integrality_transcendence k n 1
  have h2 : smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin (n + 1))))
      (affine_space_incl_left k n 1 ≫
        (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_succ.{u} n) (Spec (CommRingCat.of k))).hom) 1 :=
    h1.property_isomorphism_transport (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_succ.{u} n) (Spec (CommRingCat.of k)))
      (affine_space_projection k (ULift.{u, 0} (Fin (n + 1))))
      (reindex_iso_compat_spec_zero_section k (fin_sum_fin_equiv_succ.{u} n))
  have h_ih_result_4 : extend_closed_immersion_succ G n φ =
      φ.hom ≫ affine_space_incl_left k n 1 ≫
        (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_succ.{u} n) (Spec (CommRingCat.of k))).hom := rfl
  rw [h_ih_result_4]
  exact h2.property_source_isomorphism φ

def build_closed_immersion_data (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (G : smooth_closed_immersion_data k Y p) (n : ℕ)
    (φ : G.ambient_affine_space ≅ affine_space k (ULift.{u, 0} (Fin n)))
    (hφ : φ.hom ≫ affine_space_projection k (ULift.{u, 0} (Fin n)) = G.ambient_structure_morphism) :
    closed_immersion_data G where
  dim_2 := 1
  dim := n + 1
  toAffine := extend_closed_immersion_succ G n φ
  one_le_dim_2 := le_rfl
  dim_ge_one := Nat.succ_le_succ (Nat.zero_le n)
  is_closed_immersion_6 := extend_closed_immersion_is_closed G n φ
  to_affine_comp_eq := extend_closed_immersion_compat G n φ hφ
  closed_imm_data := extend_closed_immersion_smooth aeval_homogeneous_scaling_span_integrality_transcendence G n φ

def closed_immersion_from_affine (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] :
    closed_immersion_data (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) :=
  build_closed_immersion_data aeval_homogeneous_scaling_span_integrality_transcendence (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) ((h_next_component k Y indexed_family_pullback_along_sigma).choose)
    (Iso.refl _) (by exact Category.id_comp _)

end ideal_sheaf_smooth_resolution

end
