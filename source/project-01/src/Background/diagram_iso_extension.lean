import Mathlib
import Background.pushforward_ideal_filtration
import Background.scheme_cover_splicing
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace scheme_tower

private noncomputable def extend_iso_beyond_length {X : Scheme.{u}} (s : scheme_tower X)
    (t₁ t₂ : scheme_tower (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j i : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length) :
    (s.build_combined_tower t₁).obj i ≅ (s.build_combined_tower t₂).obj i :=
  eqToIso (splice_obj_beyond_length_tower_diagram_isomorphism_3 s t₁ hj hij) ≪≫ e j hjl ≪≫
    (eqToIso (splice_obj_beyond_length_tower_diagram_isomorphism_3 s t₂ hj hij)).symm

private theorem extend_iso_hom_formula {X : Scheme.{u}} (s : scheme_tower X)
    (t₁ t₂ : scheme_tower (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j i : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length) :
    (extend_iso_beyond_length s t₁ t₂ e j i hij hj hjl).hom =
      eqToHom (splice_obj_beyond_length_tower_diagram_isomorphism_3 s t₁ hj hij) ≫ (e j hjl).hom ≫
        eqToHom (splice_obj_beyond_length_tower_diagram_isomorphism_3 s t₂ hj hij).symm := rfl

private theorem extend_iso_index_independence {X : Scheme.{u}} (s : scheme_tower X)
    (t₁ t₂ : scheme_tower (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j j' i : ℕ) (h : j = j')
    (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length)
    (hij' : i = s.length + j') (hj' : 0 < j') (j_le_t_len : j' ≤ t₁.length) :
    extend_iso_beyond_length s t₁ t₂ e j i hij hj hjl = extend_iso_beyond_length s t₁ t₂ e j' i hij' hj' j_le_t_len := by
  subst h
  rfl

private noncomputable def extend_iso_full_range {X : Scheme.{u}} (s : scheme_tower X)
    (t₁ t₂ : scheme_tower (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i : ℕ) (hi : i ≤ s.length + t₁.length) :
    (s.build_combined_tower t₁).obj i ≅ (s.build_combined_tower t₂).obj i :=
  if h : i ≤ s.length then
    eqToIso ((concat_obj_leq_length s t₁ h).trans (concat_obj_leq_length s t₂ h).symm)
  else
    extend_iso_beyond_length s t₁ t₂ e (i - s.length) i (by omega) (by omega) (by omega)

private theorem extend_iso_base_hom_formula {X : Scheme.{u}} (s : scheme_tower X)
    (t₁ t₂ : scheme_tower (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i : ℕ) (h : i ≤ s.length) (hi : i ≤ s.length + t₁.length) :
    (extend_iso_full_range s t₁ t₂ e i hi).hom =
      eqToHom ((concat_obj_leq_length s t₁ h).trans (concat_obj_leq_length s t₂ h).symm) := by
  unfold extend_iso_full_range
  simp only [dif_pos h, eqToIso.hom]

private theorem extend_iso_extended_case_agreement {X : Scheme.{u}} (s : scheme_tower X)
    (t₁ t₂ : scheme_tower (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i j : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length)
    (hi : i ≤ s.length + t₁.length) :
    extend_iso_full_range s t₁ t₂ e i hi = extend_iso_beyond_length s t₁ t₂ e j i hij hj hjl := by
  have kernel_nonzero : ¬ i ≤ s.length := by omega
  unfold extend_iso_full_range
  rw [dif_neg kernel_nonzero]
  exact extend_iso_index_independence s t₁ t₂ e (i - s.length) j i (by omega) (by omega) (by omega)
    (by omega) hij hj hjl

theorem diagram_iso_preserves_structure {X : Scheme.{u}} (s : scheme_tower X)
    (t₁ t₂ : scheme_tower (s.obj s.length)) (hlen : t₁.length = t₂.length)
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (house_zero_eq_zero_house_function_and_theta_polynomials : (e 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom)
    (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ (i : ℕ) (hi : i < t₁.length),
      (e (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (e i hi.le).hom)
    (cover_by_balls : ∀ (i : ℕ) (hi : i < t₁.length),
      (t₂.center i).comap (e i hi.le).hom = t₁.center i) :
    (s.build_combined_tower t₁).to_sphereLike.filtration_isomorphic (s.build_combined_tower t₂).to_sphereLike := by
  have h_tower_length_eq : (s.build_combined_tower t₁).length = (s.build_combined_tower t₂).length := by
    rw [concat_length_eq, concat_length_eq, hlen]
  refine diagram_isomorphism_implies_equivalence (s.build_combined_tower t₁) (s.build_combined_tower t₂) h_tower_length_eq
    (fun i hi => extend_iso_full_range s t₁ t₂ e i (hi.trans_eq (concat_length_eq s t₁))) ?_ ?_ ?_
  · simp only [extend_iso_base_hom_formula s t₁ t₂ e 0 (Nat.zero_le s.length), concat_iso_zero_hom,
      eqToHom_trans_assoc]
  · intro i hi
    have hi' : i < s.length + t₁.length := hi.trans_eq (concat_length_eq s t₁)
    rcases lt_trichotomy i s.length with hlt | heq | hgt
    · have h1 : i + 1 ≤ s.length := by omega
      simp only [extend_iso_base_hom_formula s t₁ t₂        e (i + 1) h1, extend_iso_base_hom_formula s t₁ t₂ e i hlt.le,
        concat_map_lt_length s t₂ hlt, concat_map_lt_length       s t₁ hlt,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    · subst heq
      have t1_length_pos : 0 < t₁.length := by omega
      have base_change_bound : 1 ≤ t₁.length := by omega
      have hm0 : (e 1 base_change_bound).hom ≫ t₂.map 0 = t₁.map 0 ≫ (e 0 (Nat.zero_le _)).hom :=
        map_commutes_homogeneous_component_linear_forms_and_integrality_conditions 0 t1_length_pos
      simp only [extend_iso_extended_case_agreement s t₁ t₂ e (s.length + 1) 1 rfl Nat.one_pos base_change_bound, extend_iso_hom_formula,
        extend_iso_base_hom_formula s t₁ t₂ e s.length le_rfl, concat_map_at_length,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hm0, reassoc_of% house_zero_eq_zero_house_function_and_theta_polynomials]
    · have hj1 : 0 < i - s.length := by omega
      have hj2 : i - s.length ≤ t₁.length := by omega
      have h_coe_eq_j : i - s.length < t₁.length := by omega
      simp only [extend_iso_extended_case_agreement s t₁ t₂ e (i    + 1) (i - s.length + 1) (by omega) (by omega) (by omega),
        extend_iso_extended_case_agreement s t₁ t₂ e i (i - s.length) (by omega) hj1 hj2, extend_iso_hom_formula,
        concat_map_gt_length s t₂ hgt, concat_map_gt_length        s t₁ hgt,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions (i - s.length) h_coe_eq_j)]
  · intro i hi
    have hi' : i < s.length + t₁.length := hi.trans_eq (concat_length_eq s t₁)
    rcases lt_trichotomy i s.length with hlt | heq | hgt
    · simp only [extend_iso_base_hom_formula s t₁ t₂ e i hlt.le, center_of_append_below_length s t₂ hlt,
        center_of_append_below_length s t₁ hlt, ← Scheme.IdealSheafData.comap_comp, eqToHom_trans]
    · subst heq
      have t1_length_pos : 0 < t₁.length := by omega
      have hz2 : t₁.isoZero.inv ≫ (e 0 (Nat.zero_le _)).hom = t₂.isoZero.inv := by
        rw [Iso.inv_comp_eq, ← house_zero_eq_zero_house_function_and_theta_polynomials, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      simp only [extend_iso_base_hom_formula s t₁ t₂ e s.length le_rfl, center_of_append_at_length,
        ← Scheme.IdealSheafData.comap_comp, eqToHom_trans_assoc]
      rw [← cover_by_balls 0 t1_length_pos]
      simp only [← Scheme.IdealSheafData.comap_comp, Category.assoc, hz2]
    · have hj1 : 0 < i - s.length := by omega
      have hj2 : i - s.length ≤ t₁.length := by omega
      have h_coe_eq_j : i - s.length < t₁.length := by omega
      simp only [extend_iso_extended_case_agreement s t₁ t₂ e i (i  - s.length) (by omega) hj1 hj2, extend_iso_hom_formula,
        center_of_append_above_length s t₂ hgt, center_of_append_above_length        s t₁ hgt,
        ← Scheme.IdealSheafData.comap_comp,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← cover_by_balls (i - s.length) h_coe_eq_j]
      simp only [← Scheme.IdealSheafData.comap_comp]

theorem order_preserving_on_covered_scheme {X : Scheme.{u}} (s : scheme_tower X)
    (t₁ t₂ : scheme_tower (s.obj s.length)) (h : t₁.to_sphereLike.filtration_isomorphic t₂.to_sphereLike) :
    (s.build_combined_tower t₁).to_sphereLike.filtration_isomorphic (s.build_combined_tower t₂).to_sphereLike := by
  obtain ⟨hlen, e, house_zero_eq_zero_house_function_and_theta_polynomials, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, cover_by_balls⟩ := h
  have l_ne_one : t₁.to_sphereLike.length = t₁.length := to_sphereLike_length t₁
  have path_extension_with_constraints : t₂.to_sphereLike.length = t₂.length := to_sphereLike_length t₂
  refine diagram_iso_preserves_structure s t₁ t₂ (by omega) (fun i hi => e i (by omega)) ?_ ?_ ?_
  · rw [← to_sphereLike_isoZero t₂, ← to_sphereLike_isoZero t₁]
    exact house_zero_eq_zero_house_function_and_theta_polynomials
  · intro i hi
    rw [← to_sphereLike_map t₂ i, ← to_sphereLike_map t₁ i]
    exact map_commutes_homogeneous_component_linear_forms_and_integrality_conditions i (by omega)
  · intro i hi
    rw [← to_sphereLike_center t₂ i, ← to_sphereLike_center t₁ i]
    exact cover_by_balls i (by omega)

end scheme_tower

namespace deformation_data_ideal_sheaf_smooth_resolution

theorem order_preserving_on_covered_scheme {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (T₁ T₂ : deformation_data_ideal_sheaf_smooth_resolution (S.proj S.length ≫ p) (S.ideal S.length) m (S.boundary S.length))
    (hinv : ideal_sheaf_data_compat_class.{u})
    (h : T₁.to_ideal_sheaf_data.toblowup_sequence.filtration_isomorphic T₂.to_ideal_sheaf_data.toblowup_sequence) :
    ((S.build_combined_tower T₁ hinv).to_ideal_sheaf_data.toblowup_sequence).filtration_isomorphic
      ((S.build_combined_tower T₂ hinv).to_ideal_sheaf_data.toblowup_sequence) := by
  rw [lift_preserves_chain, lift_preserves_chain] at h
  have key := scheme_tower.order_preserving_on_covered_scheme S.toscheme_tower T₁.toscheme_tower
    T₂.toscheme_tower h
  rw [lift_preserves_chain, lift_preserves_chain, combined_tower_tower_list_eq,
    combined_tower_tower_list_eq]
  exact key

end deformation_data_ideal_sheaf_smooth_resolution

end ideal_sheaf_smooth_resolution
