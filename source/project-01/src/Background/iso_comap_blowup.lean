import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.concat_diagram_scheme
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem closed_immersion_ker_subscheme_iso {A X : Scheme.{u}} (g : A ⟶ X)
    [IsClosedImmersion g] (I : X.IdealSheafData) (hI : I = g.ker) :
    ∃ φ : I.subscheme ⟶ A, IsIso φ ∧ I.subschemeι = φ ≫ g := by
  subst hI
  have : Mono g := inferInstance
  have : Mono (Scheme.Hom.ker g).subschemeι := inferInstance
  have h1 : Scheme.Hom.ker g ≤ Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι :=
    le_of_eq (Scheme.IdealSheafData.ker_subschemeι _).symm
  have h2 : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι ≤ Scheme.Hom.ker g :=
    le_of_eq (Scheme.IdealSheafData.ker_subschemeι _)
  have hφ : IsClosedImmersion.lift g (Scheme.Hom.ker g).subschemeι h1 ≫ g
      = (Scheme.Hom.ker g).subschemeι := by simp
  have hψ : IsClosedImmersion.lift (Scheme.Hom.ker g).subschemeι g h2
      ≫ (Scheme.Hom.ker g).subschemeι = g := by simp
  refine ⟨IsClosedImmersion.lift g (Scheme.Hom.ker g).subschemeι h1,
    ⟨⟨IsClosedImmersion.lift (Scheme.Hom.ker g).subschemeι g h2, ?_, ?_⟩⟩, hφ.symm⟩
  · rw [← cancel_mono (Scheme.Hom.ker g).subschemeι, Category.assoc, hψ, hφ, Category.id_comp]
  · rw [← cancel_mono g, Category.assoc, hφ, hψ, Category.id_comp]

private theorem iso_inv_hom_base_id {X Y : Scheme.{u}} (e : X ≅ Y) (x : X) :
    e.inv.base (e.hom.base x) = x := by
  simp

private theorem iso_hom_inv_base_id {X Y : Scheme.{u}} (e : X ≅ Y) (y : Y) :
    e.hom.base (e.inv.base y) = y := by
  simp

private theorem iso_res_le_is_isomorphism {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    IsIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := by
  have h1 : U ≤ (Opens.map e.inv.base).obj ((Opens.map e.hom.base).obj U) := by
    intro y hy
    show e.hom.base (e.inv.base y) ∈ U
    rw [iso_hom_inv_base_id e y]
    exact hy
  refine ⟨e.inv.resLE ((Opens.map e.hom.base).obj U) U h1, ?_, ?_⟩
  · rw [← cancel_mono (Scheme.Opens.ι ((Opens.map e.hom.base).obj U)), Category.assoc,
      Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      e.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (Scheme.Opens.ι U), Category.assoc,
      Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      e.inv_hom_id, Category.comp_id, Category.id_comp]

theorem nth_level_comap_preimage {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ) :
    ideal_sheaf_vanishing_set (J.comap e.hom) n = ⇑e.hom.base ⁻¹' ideal_sheaf_vanishing_set J n := by
  have left_kernel_of_one_minus_eps : (J.comap e.hom).comap e.inv = J := by
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
  ext x
  have h1 := comap_ideal_sheaf_stalk_le e.hom J x
  have h2 := comap_ideal_sheaf_stalk_le e.inv (J.comap e.hom) (e.hom.base x)
  rw [iso_inv_hom_base_id e x, left_kernel_of_one_minus_eps] at h2
  simp only [Set.mem_preimage, ideal_sheaf_vanishing_set_mem]
  exact ⟨fun hm => le_trans hm h2, fun hm => le_trans hm h1⟩

theorem blowup_comap_iso_commute {X X₁ Y : Scheme.{u}} (π : X₁ ⟶ X) (e : X ≅ Y)
    (Z D : Y.IdealSheafData) :
    ideal_sheaf_data_ker_of_morphism (π ≫ e.hom) Z D = ideal_sheaf_data_ker_of_morphism π (Z.comap e.hom) (D.comap e.hom) := by
  have morphism_evaluation_at_points : Z.comap (π ≫ e.hom) = (Z.comap e.hom).comap π := by
    rw [Scheme.IdealSheafData.comap_comp]
  have hD : D.comap (π ≫ e.hom) = (D.comap e.hom).comap π := by
    rw [Scheme.IdealSheafData.comap_comp]
  rw [ideal_sheaf_data_ker_of_morphism_eq, ideal_sheaf_data_ker_of_morphism_eq, ideal_sheaf_data_complement_support_morphism_eq,
    ideal_sheaf_data_complement_support_morphism_eq, ideal_sheaf_data_complement_support_eq, ideal_sheaf_data_complement_support_eq, morphism_evaluation_at_points, hD]

theorem smooth_preserved_under_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData)
    (h : AlgebraicGeometry.Smooth (Z.subschemeι ≫ q)) :
    AlgebraicGeometry.Smooth ((Z.comap e.hom).subschemeι ≫ e.hom ≫ q) := by
  have hsq : Limits.pullback.fst e.hom Z.subschemeι =
      Limits.pullback.snd e.hom Z.subschemeι ≫ Z.subschemeι ≫ e.inv := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc, e.hom_inv_id,
      Category.comp_id]
  have hsnd : IsIso (Limits.pullback.snd e.hom Z.subschemeι) := inferInstance
  have hci : IsClosedImmersion (Limits.pullback.fst e.hom Z.subschemeι) := by
    rw [hsq]; infer_instance
  obtain ⟨φ, hφ, hcomm⟩ :=
    closed_immersion_ker_subscheme_iso (Limits.pullback.fst e.hom Z.subschemeι)
      (Z.comap e.hom) rfl
  have := hφ
  have norm_inv_two_complex_le_one : (Z.comap e.hom).subschemeι ≫ e.hom =
      (φ ≫ Limits.pullback.snd e.hom Z.subschemeι) ≫ Z.subschemeι := by
    rw [hcomm, Category.assoc, Category.assoc, Limits.pullback.condition]
  rw [← Category.assoc, norm_inv_two_complex_le_one, Category.assoc]
  have : IsIso (φ ≫ Limits.pullback.snd e.hom Z.subschemeι) := inferInstance
  have : AlgebraicGeometry.Smooth (Z.subschemeι ≫ q) := h
  infer_instance

theorem comap_domain_eq_comap_resLE {X Y : Scheme.{u}} (f : X ⟶ Y) (J : Y.IdealSheafData) (U : Y.Opens) :
    ideal_sheaf_data_restrict (J.comap f) ((Opens.map f.base).obj U) =
      (ideal_sheaf_data_restrict J U).comap (f.resLE U ((Opens.map f.base).obj U) le_rfl) := by
  rw [ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_restrict_eq_comap, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, Scheme.Hom.resLE_comp_ι]

private theorem iso_chart_commutes_with_structure_map {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) {U : Y.Opens} {m : ℕ}
    (c : tale_chart_data q U m) :
    (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl ≫ c.map) ≫ affine_space_structure_morphism k m =
      Scheme.Opens.ι ((Opens.map e.hom.base).obj U) ≫ (e.hom ≫ q) := by
  rw [Category.assoc, c.tale_chart_commute, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]

private theorem iso_chart_map_etale {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) {U : Y.Opens} {m : ℕ}
    (c : tale_chart_data q U m) :
    AlgebraicGeometry.Etale
      (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl ≫ c.map) := by
  have : IsIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := iso_res_le_is_isomorphism e U
  have : AlgebraicGeometry.Etale (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) :=
    inferInstance
  have : AlgebraicGeometry.Etale c.map := c.etale_map
  infer_instance

def tale_chart_data.induced_hom {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) {U : Y.Opens} {m : ℕ}
    (c : tale_chart_data q U m) : tale_chart_data (e.hom ≫ q) ((Opens.map e.hom.base).obj U) m where
  map := e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl ≫ c.map
  tale_chart_commute := iso_chart_commutes_with_structure_map q e c
  etale_map := iso_chart_map_etale q e c

theorem tale_chart_data.chart_subset_comap_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) {U : Y.Opens} {m : ℕ}
    (c : tale_chart_data q U m) (S : Finset (Fin m)) :
    (tale_chart_data.induced_hom q e c).pullback_ideal S =
      (c.pullback_ideal S).comap (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := by
  rw [tale_chart_data.pullback_ideal_eq, tale_chart_data.pullback_ideal_eq]
  show (coordinate_ideal_sheaf_data k m S).comap
      (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl ≫ c.map) = _
  rw [Scheme.IdealSheafData.comap_comp]

theorem covering_property_preserved_under_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData)
    (F : List Y.IdealSheafData) (h : locally_generated_by_chart q Z F) :
    locally_generated_by_chart (e.hom ≫ q) (Z.comap e.hom) (F.map (fun D => D.comap e.hom)) := by
  unfold locally_generated_by_chart at h ⊢
  intro x hx
  have hx1 : x ∈ ideal_sheaf_vanishing_set (Z.comap e.hom) 1 := (ideal_sheaf_vanishing_one_iff_support _ _).2 hx
  rw [nth_level_comap_preimage e Z 1] at hx1
  have hx' : e.hom.base x ∈ Z.support := (ideal_sheaf_vanishing_one_iff_support _ _).1 hx1
  obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h (e.hom.base x) hx'
  refine ⟨(Opens.map e.hom.base).obj U, hU, m, tale_chart_data.induced_hom q e c, a, S, ?_, ?_, ?_, ?_⟩
  · simpa using h1
  · intro i hi hai
    have hi' : i < F.length := by simpa using hi
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (List.map (fun D => D.comap e.hom) F)[i] = (F[i]'hi').comap e.hom := by
      simp
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, comap_domain_eq_comap_resLE, h2 i hi' hai]
    exact Scheme.IdealSheafData.comap_top _
  · intro i hi t hai
    have hi' : i < F.length := by simpa using hi
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (List.map (fun D => D.comap e.hom) F)[i] = (F[i]'hi').comap e.hom := by
      simp
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, comap_domain_eq_comap_resLE, h3 i hi' t hai, tale_chart_data.chart_subset_comap_iso]
  · rw [comap_domain_eq_comap_resLE, h4, tale_chart_data.chart_subset_comap_iso]

theorem ideal_sheaf_data_compat_instance : ideal_sheaf_data_compat_class.{u} where
  smooth_comap_ideal_sheaf_sing_locus_pullback := fun e J n => nth_level_comap_preimage e J n
  smooth_pullback_membership_relation := fun q e Z F h => covering_property_preserved_under_iso q e Z F h
  scheme_morphism_compat := fun q e Z h => smooth_preserved_under_iso q e Z h
  iso_compat := fun π e Z D => blowup_comap_iso_commute π e Z D

end ideal_sheaf_smooth_resolution

end
