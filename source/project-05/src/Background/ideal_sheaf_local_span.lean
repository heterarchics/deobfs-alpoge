import Mathlib
import Background.ideal_sheaf_pullback
import Background.closed_immersion_pullback
import Background.ideal_closure_equivalence
import Background.pullback_torsion_data
import Background.monomial_ideal_ordering
import Background.boundary_ideal_tower_data
import Background.single_step_resolution
import Background.scheme_dim_torsion_data

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_list_equivalence

variable {X : Scheme.{u}}

private theorem foldr_mul_eq_finprod_ideal_sheaf_ideal_sheaf_list_equivalence {Z : Scheme.{u}} {n : ℕ} (f : Fin n → Z.IdealSheafData) :
    (List.ofFn f).foldr (· * ·) ⊤ = ∏ i, f i := by
  rw [← Scheme.IdealSheafData.one_eq_top]
  exact List.prod_ofFn

private theorem comap_preserves_submonoid_closure {Y Z : Scheme.{u}} (φ : Y ⟶ Z)
    (s : Set Z.IdealSheafData) (t : Set Y.IdealSheafData)
    (hst : ∀ A ∈ s, A.comap φ ∈ t) {w : Z.IdealSheafData}
    (hw : w ∈ Submonoid.closure s) : w.comap φ ∈ Submonoid.closure t := by
  induction hw using Submonoid.closure_induction with
  | mem A hA => exact Submonoid.subset_closure (hst A hA)
  | one =>
      have house_one_le_one_house_function_and_theta_polynomials : (1 : Z.IdealSheafData).comap φ = 1 := by
        simp [Scheme.IdealSheafData.one_eq_top]
      rw [house_one_le_one_house_function_and_theta_polynomials]
      exact one_mem _
  | mul a b _ _ iha ihb =>
      rw [Scheme.IdealSheafData.comap_mul]
      exact mul_mem iha ihb

private theorem image_comap_eq_range_of_list (E : List X.IdealSheafData) (U : X.Opens) :
    (fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E} =
      Set.range (fun i : Fin E.length => (E.get i).comap U.ι) := by
  ext w
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨i, hi, h_eisenstein_data⟩ := List.mem_iff_getElem.mp hD
    exact ⟨⟨i, hi⟩, by simp [h_eisenstein_data]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨E.get i, by simp, rfl⟩

private theorem locally_in_span_iff_local_product (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) :
    boundary_condition_ideal_sheaf_list_equivalence E M x ↔ ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
      M.comap U.ι =
        (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤ :=
  Iff.rfl

theorem locally_in_span_iff_submonoid_closure (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) :
    boundary_condition_ideal_sheaf_list_equivalence E M x ↔ ∃ U : X.Opens, x ∈ U ∧
      M.comap U.ι ∈
        Submonoid.closure ((fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  rw [locally_in_span_iff_local_product]
  constructor
  · rintro ⟨U, hxU, a, ha⟩
    refine ⟨U, hxU, ?_⟩
    rw [image_comap_eq_range_of_list, ha, foldr_mul_eq_finprod_ideal_sheaf_ideal_sheaf_list_equivalence, Submonoid.mem_closure_range_iff_of_fintype]
    exact ⟨a, rfl⟩
  · rintro ⟨U, hxU, hmem⟩
    rw [image_comap_eq_range_of_list, Submonoid.mem_closure_range_iff_of_fintype] at hmem
    obtain ⟨a, ha⟩ := hmem
    refine ⟨U, hxU, a, ?_⟩
    rw [foldr_mul_eq_finprod_ideal_sheaf_ideal_sheaf_list_equivalence, ha]

theorem boundary_condition_ideal_sheaf_list_equivalence.mono {E E' : List X.IdealSheafData}
    (h : ∀ D ∈ E, D ≠ ⊤ → D ∈ E') {M : X.IdealSheafData} {x : ↥X}
    (hM : boundary_condition_ideal_sheaf_list_equivalence E M x) :
    boundary_condition_ideal_sheaf_list_equivalence E' M x := by
  obtain ⟨U, hxU, hmem⟩ := (locally_in_span_iff_submonoid_closure E M x).mp hM
  refine (locally_in_span_iff_submonoid_closure E' M x).mpr ⟨U, hxU, ?_⟩
  refine Submonoid.closure_le.mpr ?_ hmem
  rintro w hw
  obtain ⟨D, hD, h_denominator_bound⟩ := hw
  have h_comap_eq_w : D.comap U.ι = w := h_denominator_bound
  subst h_comap_eq_w
  by_cases galois_stab_snd : D = ⊤
  · have house_one_le_one_house_function_and_theta_polynomials : D.comap U.ι = 1 := by
      simp [galois_stab_snd, Scheme.IdealSheafData.one_eq_top]
    rw [house_one_le_one_house_function_and_theta_polynomials]
    exact SetLike.mem_coe.mpr (one_mem _)
  · exact Submonoid.subset_closure ⟨D, h D hD galois_stab_snd, rfl⟩

theorem boundary_condition_ideal_sheaf_list_equivalence.locally_in_span_eq_nontrivial_sets {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {M : X.IdealSheafData} {x : ↥X} (hM : boundary_condition_ideal_sheaf_list_equivalence E M x) :
    boundary_condition_ideal_sheaf_list_equivalence E' M x :=
  hM.mono fun D hD kernel_nonzero => (((Set.ext_iff.mp h) D).mp ⟨hD, kernel_nonzero⟩).1

theorem boundary_condition_ideal_sheaf_list_equivalence.locally_in_span_of_related_lists {E E' : List X.IdealSheafData}
    (h : torsion_data.equivalent_non_top E E') {M : X.IdealSheafData} {x : ↥X}
    (hM : boundary_condition_ideal_sheaf_list_equivalence E M x) :
    boundary_condition_ideal_sheaf_list_equivalence E' M x :=
  hM.locally_in_span_eq_nontrivial_sets h.equiv_implies_nontrivial_set_equality

theorem locally_in_span_iff_related_lists {E E' : List X.IdealSheafData}
    (h : torsion_data.equivalent_non_top E E') (M : X.IdealSheafData) (x : ↥X) :
    boundary_condition_ideal_sheaf_list_equivalence E M x ↔ boundary_condition_ideal_sheaf_list_equivalence E' M x :=
  ⟨fun hM => hM.locally_in_span_of_related_lists h, fun hM => hM.locally_in_span_of_related_lists h.symm⟩

theorem boundary_extension_preserves_property (hG : boundary_theory_class.{u})
    (T : torsion_data.{u}) (hT : valid_triple T)
    (E' : List T.scheme.IdealSheafData)
    (hE : torsion_data.equivalent_non_top T.boundary E') :
    valid_triple (T.set_boundary E') :=
  { valid := hG.boundary_theory_main T hT.valid E' hE
    boundary_condition_2 := fun x hx => (hT.boundary_condition_2 x hx).locally_in_span_of_related_lists hE }

theorem boundary_condition_ideal_sheaf_list_equivalence.reindex_T {Y : Scheme.{u}} (g : Y ⟶ X) (E : List X.IdealSheafData)
    (I : X.IdealSheafData) (y : ↥Y)
    (h : boundary_condition_ideal_sheaf_list_equivalence E I (g y)) :
    boundary_condition_ideal_sheaf_list_equivalence (E.map fun D => D.comap g) (I.comap g) y := by
  obtain ⟨U, hxU, hmem⟩ := (locally_in_span_iff_submonoid_closure E I (g y)).mp h
  refine (locally_in_span_iff_submonoid_closure (E.map fun D => D.comap g) (I.comap g) y).mpr
    ⟨g ⁻¹ᵁ U, hxU, ?_⟩
  have hcomp : ∀ (Z W : Scheme.{u}) (a : Z ⟶ W) (b : W ⟶ X) (A : X.IdealSheafData),
      (A.comap b).comap a = A.comap (a ≫ b) := by
    intro Z W a b A
    simp [Scheme.IdealSheafData.comap_comp]
  have key : ∀ A : X.IdealSheafData,
      (A.comap g).comap (g ⁻¹ᵁ U).ι = (A.comap U.ι).comap (morphismRestrict g U) := by
    intro A
    simp only [hcomp]
    simp [morphismRestrict_ι]
  rw [key]
  refine comap_preserves_submonoid_closure (morphismRestrict g U) _ _ ?_ hmem
  rintro A ⟨D, hD, rfl⟩
  exact ⟨D.comap g, List.mem_map.mpr ⟨D, hD, rfl⟩, key D⟩

end ideal_sheaf_list_equivalence

end ideal_sheaf_smooth_resolution

end
