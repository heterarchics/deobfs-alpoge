import Mathlib
import Background.blowup_factorization
import Background.stalk_ideal_germ
import Background.pullback_ideal_sheaf_support
import Background.closed_immersion_pullback
import Background.truncation_data_structure
import Background.boundary_pair_structure
import Background.ideal_closure_equivalence
import Background.ideal_sheaf_compatibility
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_comap
import Background.smooth_ideal_multiplicity
import Background.monomial_ideal_ordering
import Background.flat_morphism_tower
import Background.ideal_sheaf_list_equiv
import Background.ideal_sheaf_induction
import Background.monomial_ideal_sheaf
import Background.ideal_sheaf_comap_preservation
import Background.ideal_sheaf_construction
import Background.generic_freeness_sheaf
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

abbrev fiber_product_first_projection (T : torsion_data.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.base_change_along_field_ext L f).scheme ⟶ T.scheme :=
  pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)

abbrev fiber_product_second_projection (T : torsion_data.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.base_change_along_field_ext L f).scheme ⟶ Spec (CommRingCat.of L) :=
  pullback.snd T.stratum_inclusion (spec_map_of_field_hom T.base L f)

private theorem comap_comap_iso_eq_id_rev {A B : Scheme.{u}} (e : A ≅ B) (D : A.IdealSheafData) :
    (D.comap e.inv).comap e.hom = D := by
  rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id]
  simp

private theorem unique_pair_from_relation {X : Scheme.{u}} {E : List X.IdealSheafData}
    {I M N : X.IdealSheafData} (hs : factorization_with_support_condition E I M N)
    (hu : ∀ M' N' : X.IdealSheafData, factorization_with_support_condition E I M' N' → M = M' ∧ N = N') :
    decomposition_second_component E I = N := by
  have hex : ∃ q : X.IdealSheafData × X.IdealSheafData, factorization_with_support_condition E I q.1 q.2 :=
    ⟨(M, N), hs⟩
  have hch : factorization_with_support_condition E I hex.choose.1 hex.choose.2 := hex.choose_spec
  have hNN := (hu _ _ hch).2
  unfold decomposition_second_component find_decomposition_pair
  rw [dif_pos hex]
  exact hNN.symm

private theorem mk_congruence_ideal_sheaf_smooth_resolution {k : Type u} [Field k] {A : Scheme.{u}}
    {p q : A ⟶ Spec (CommRingCat.of k)} {I J : A.IdealSheafData} {m n : ℕ}
    {E F : List A.IdealSheafData} (hp : p = q) (hI : I = J) (hm : m = n) (hE : E = F) :
    torsion_data.mk k A p I m E = torsion_data.mk k A q J n F := by
  subst hp; subst hI; subst hm; subst hE; rfl

private theorem transport_heq_property (F : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : torsion_data.{u})
    {W U : torsion_data.{u}} (h : W = U) (g : W.scheme ⟶ B.scheme) (g' : U.scheme ⟶ B.scheme)
    (hg : HEq g g')
    (hh : stratification_lift g (F W).toblowup_sequence (F B).toblowup_sequence) :
    stratification_lift g' (F U).toblowup_sequence (F B).toblowup_sequence := by
  subst h
  have hgg := eq_of_heq hg
  subst hgg
  exact hh

theorem invariant_under_iso_ideal_sheaf_smooth_resolution {A B : Scheme.{u}} (e : A ≅ B) : scheme_dim A = scheme_dim B := by
  have hh := (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isHomeomorph
  rw [scheme_dim_unfold, scheme_dim_unfold]
  congr 1
  exact hh.topologicalKrullDim_eq

theorem property_preserved_under_iso_ideal_sheaf_smooth_resolution_2 {k : Type u} [Field k] {A B : Scheme.{u}} (e : A ≅ B)
    (s : B ⟶ Spec (CommRingCat.of k)) (J : B.IdealSheafData) (m : ℕ)
    (E : List B.IdealSheafData)
    (h : (torsion_data.mk k B s J m E).good_hypotheses) :
    (torsion_data.mk k A (e.hom ≫ s) (J.comap e.hom) m
      (E.map (fun D : B.IdealSheafData => D.comap e.hom))).good_hypotheses := by
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth s := h.smooth
  have hqc : AlgebraicGeometry.QuasiCompact s := h.quasi_compact_hyp
  exact
    { charZero := h.charZero
      locally_finite_type_13 := inferInstance
      generic_preservation_2 := ideal_sheaf_property_preserved_under_iso e J h.generic_preservation_2
      one_le_mult := h.one_le_mult
      quasi_compact_hyp := inferInstance
      smooth := inferInstance
      tale_covering_3 := stratification_invariant_under_iso s e E h.tale_covering_3 }

theorem fiber_construction_satisfies_condition {T : torsion_data.{u}} (hT : T.good_hypotheses)
    {Y : Scheme.{u}} {g : Y ⟶ T.scheme} (hg : ideal_sheaf_comap_base_compatible T g)
    (S : truncation_data_structure T g) :
    ideal_sheaf_comap_base_compatible S.pullback_data_along_divisor S.left := by
  intro B b pB bounded_rational_matrix_lie_algebra_height_and_submodule EB hvalid uniform_height_bound_for_large_k Q a b' hpb A y
  refine hg B (b ≫ S.index_of_positive_depth_element) pB bounded_rational_matrix_lie_algebra_height_and_submodule EB ?_ ?_ Q a (b' ≫ S.top) ?_ A y
  · exact
      { charZero := hvalid.charZero
        locally_finite_type_13 := hvalid.locally_finite_type_13
        generic_preservation_2 := hvalid.generic_preservation_2
        one_le_mult := hT.one_le_mult
        quasi_compact_hyp := hvalid.quasi_compact_hyp
        smooth := hvalid.smooth
        tale_covering_3 := hvalid.tale_covering_3 }
  · rw [Category.assoc, S.witt_ghost_comp_bound]
    exact uniform_height_bound_for_large_k
  · exact hpb.paste_vert S.isPullback

theorem flat_morphism_fiber_property (hG : boundary_pair_structure.{u}) (T : torsion_data.{u})
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g] (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) :
    boundary_comap_compatibility T g k' q := by
  intro S E hE hV
  have : AlgebraicGeometry.Flat S.left := S.flatness_of_left_morphism
  obtain ⟨M, N, hMN⟩ := hG.h_torsion S.pullback_data_along_divisor S.valid
  have hu1 : ∀ M' N' : S.scheme_4.IdealSheafData,
      factorization_with_support_condition S.boundary S.ideal M' N' → M = M' ∧ N = N' :=
    fun M' N' h' => hG.good_hyp_implication S.pullback_data_along_divisor S.valid M N M' N' hMN h'
  have h1 := preserved_under_flat_comap S.left hMN
  have h_support : factorization_with_support_condition E (S.ideal.comap S.left) (M.comap S.left)
      (N.comap S.left) := (relation_iff_under_equivalence hE _ _ _).1 h1
  have hu2 : ∀ M' N' : S.scheme_2.IdealSheafData,
      factorization_with_support_condition E (S.ideal.comap S.left) M' N' →
        M.comap S.left = M' ∧ N.comap S.left = N' :=
    fun M' N' h' => hG.good_hyp_implication (S.truncation_with_field_extension k' q E) hV (M.comap S.left)
      (N.comap S.left) M' N' h_support h'
  rw [unique_pair_from_relation h_support hu2, unique_pair_from_relation hMN hu1]

theorem flat_morphism_fiber_property_with_threshold (hG : boundary_pair_structure.{u}) (τ : ideal_sheaf_data_compat_class.{u})
    (T : torsion_data.{u}) (hT : T.good_hypotheses) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    [AlgebraicGeometry.Flat g] (hg : ideal_sheaf_comap_base_compatible T g) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) :
    trivialization_smoothness_condition τ T g k' q := by
  intro S local_smoothness E hE log_sum_bound
  have : AlgebraicGeometry.Flat S.left := S.flatness_of_left_morphism
  exact tower_flat_morphism_pullback hG.boundary_theory_cls τ S.pullback_data_along_divisor S.scheme_2 k'
    (S.top ≫ q) S.left E local_smoothness hE.symm log_sum_bound
    (fun B b pB uniform_height_bound_for_large_k bounded_rational_matrix_lie_algebra_height_and_submodule EB boolean_component_weight Q a b' hpb A z =>
      fiber_construction_satisfies_condition hT hg S B b pB bounded_rational_matrix_lie_algebra_height_and_submodule EB boolean_component_weight uniform_height_bound_for_large_k Q a b' hpb A z)

namespace truncation_data_structure

theorem fiber_square_is_pullback {T : torsion_data.{u}} {L : Type u} [Field L]
    {f : T.base →+* L} (S : truncation_data_structure T (fiber_product_first_projection T L f)) :
    IsPullback S.left (S.top ≫ fiber_product_second_projection T L f) S.stratum_inclusion (spec_map_of_field_hom T.base L f) := by
  have h := S.isPullback.paste_vert
    (IsPullback.of_hasPullback T.stratum_inclusion (spec_map_of_field_hom T.base L f))
  rw [S.witt_ghost_comp_bound] at h
  exact h

end truncation_data_structure

theorem bounded_dim_fiber_property (hG : boundary_pair_structure.{u}) (n : ℕ)
    (F h_ideal_sheaf_2 : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hF : full_inductive_property (fun d => d ≤ n) F h_ideal_sheaf_2)
    (T : torsion_data.{u}) (hT : T.good_hypotheses) (hdim : T.dim ≤ n) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) :
    functorial_smoothness_condition F n T (fiber_product_first_projection T L f) L (fiber_product_second_projection T L f) := by
  intro S add_order_eq_n E hE hV hd
  have comap_compat_2 : ideal_sheaf_comap_base_compatible T (fiber_product_first_projection T L f) :=
    generic_fiber_satisfies_comap_compat hG T hT L f
  have hsq : IsPullback S.left (S.top ≫ fiber_product_second_projection T L f) S.stratum_inclusion
      (spec_map_of_field_hom T.base L f) := truncation_data_structure.fiber_square_is_pullback S
  obtain ⟨e, hfst, hsnd⟩ :
      ∃ e : S.scheme_2 ≅ pullback S.stratum_inclusion (spec_map_of_field_hom T.base L f),
        e.hom ≫ pullback.fst S.stratum_inclusion (spec_map_of_field_hom T.base L f) = S.left ∧
          e.hom ≫ pullback.snd S.stratum_inclusion (spec_map_of_field_hom T.base L f) =
            S.top ≫ fiber_product_second_projection T L f :=
    ⟨hsq.isoPullback, hsq.isoPullback_hom_fst, hsq.isoPullback_hom_snd⟩
  have h_inv_comp_fst : e.inv ≫ S.left = pullback.fst S.stratum_inclusion (spec_map_of_field_hom T.base L f) := by
    rw [← hfst, Iso.inv_hom_id_assoc]
  have h_inv_comp_fiber : e.inv ≫ (S.top ≫ fiber_product_second_projection T L f) =
      pullback.snd S.stratum_inclusion (spec_map_of_field_hom T.base L f) := by
    rw [← hsnd, Iso.inv_hom_id_assoc]
  have h_forall_ideal : ∀ A : S.scheme_4.IdealSheafData,
      (A.comap S.left).comap e.inv =
        A.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom T.base L f)) := by
    intro A
    have h : (A.comap S.left).comap e.inv = A.comap (e.inv ≫ S.left) := by simp
    rw [h, h_inv_comp_fst]
  have h_ideal_vanishes : (S.ideal.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom T.base L f))).comap e.hom
      = S.ideal.comap S.left := by
    have h : (S.ideal.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom T.base L f))).comap e.hom
        = S.ideal.comap (e.hom ≫ pullback.fst S.stratum_inclusion (spec_map_of_field_hom T.base L f)) := by simp
    rw [h, hfst]
  have h_inv_map : ∀ l : List S.scheme_4.IdealSheafData,
      List.map (fun D : S.scheme_2.IdealSheafData => D.comap e.inv)
          (List.map (fun D : S.scheme_4.IdealSheafData => D.comap S.left) l)
        = List.map (fun D : S.scheme_4.IdealSheafData =>
            D.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom T.base L f))) l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, ih, h_forall_ideal a]
  have ideal_sheaf_prop_2 : ∀ l : List S.scheme_2.IdealSheafData,
      List.map (fun D : (pullback S.stratum_inclusion (spec_map_of_field_hom T.base L f)).IdealSheafData =>
          D.comap e.hom) (List.map (fun D : S.scheme_2.IdealSheafData => D.comap e.inv) l)
        = l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, ih, comap_comap_iso_eq_id_rev e a]
  have h_dim_eq_sd : S.pullback_data_along_divisor.dim ≤ n := le_trans S.dim_le hdim
  have h_mult_bound_pullback : S.pullback_data_along_divisor.multiplicity_bound_torsion_data_pullback_tower := (torsion_data.multiplicity_bound_iff _).mpr add_order_eq_n
  have h_sup_le_sup : torsion_data.equivalent_non_top (S.pullback_data_along_divisor.base_change_along_field_ext L f).boundary
      (E.map (fun D : S.scheme_2.IdealSheafData => D.comap e.inv)) := by
    have h := torsion_data.equivalent_non_top.map (fun D => D.comap e.inv) (by simp) hE
    rw [h_inv_map] at h
    exact h
  have h0 := property_preserved_under_iso_ideal_sheaf_smooth_resolution_2 (k := L) e.symm (S.top ≫ fiber_product_second_projection T L f)
    (S.ideal.comap S.left) S.mult E hV
  simp only [Iso.symm_hom] at h0
  rw [h_inv_comp_fiber, h_forall_ideal S.ideal] at h0
  have h_sign : ((S.pullback_data_along_divisor.base_change_along_field_ext L f).set_boundary
      (E.map (fun D : S.scheme_2.IdealSheafData => D.comap e.inv))).good_hypotheses := h0
  have dim_formula : ((S.pullback_data_along_divisor.base_change_along_field_ext L f).set_boundary
      (E.map (fun D : S.scheme_2.IdealSheafData => D.comap e.inv))).dim ≤ n := by
    have hde : scheme_dim S.scheme_2 = scheme_dim (pullback S.stratum_inclusion (spec_map_of_field_hom T.base L f)) :=
      invariant_under_iso_ideal_sheaf_smooth_resolution e
    show scheme_dim (pullback S.stratum_inclusion (spec_map_of_field_hom T.base L f)) ≤ n
    rw [← hde]
    exact hd
  have h_pullback_property : ∀ y : ↥(pullback S.stratum_inclusion (spec_map_of_field_hom T.base L f)),
      ideal_sheaf_order (S.ideal.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom T.base L f))) y
        ≤ (S.mult : ℕ∞) := by
    intro y
    have hy := S.ideal_comap_multiplicity_bound hT comap_compat_2 add_order_eq_n (e.inv y)
    have h3 : ideal_sheaf_order ((S.ideal.comap S.left).comap e.symm.hom) y
        = ideal_sheaf_order (S.ideal.comap S.left) (e.symm.hom y) :=
      ideal_sheaf_comap_open_immersion e.symm.hom _ y
    simp only [Iso.symm_hom] at h3
    rw [h_forall_ideal S.ideal] at h3
    rw [h3]
    exact hy
  have h_set_boundary_3 : ((S.pullback_data_along_divisor.base_change_along_field_ext L f).set_boundary
      (E.map (fun D : S.scheme_2.IdealSheafData => D.comap e.inv))).multiplicity_bound_torsion_data_pullback_tower :=
    (torsion_data.multiplicity_bound_iff _).mpr h_pullback_property
  have pullback_pos_def_instance := hF.base_change S.pullback_data_along_divisor S.valid h_dim_eq_sd h_mult_bound_pullback L f
    (E.map (fun D : S.scheme_2.IdealSheafData => D.comap e.inv)) h_sup_le_sup h_sign dim_formula h_set_boundary_3
  have distance_triangle_ineq : ((((S.pullback_data_along_divisor.base_change_along_field_ext L f).set_boundary
        (E.map (fun D : S.scheme_2.IdealSheafData => D.comap e.inv))).pullback_structure
        S.scheme_2 (S.top ≫ fiber_product_second_projection T L f) e.hom).set_boundary E)
      = S.truncation_with_field_extension L (fiber_product_second_projection T L f) E :=
    mk_congruence_ideal_sheaf_smooth_resolution rfl h_ideal_vanishes rfl rfl
  have h_equiv_non_top_3 : torsion_data.equivalent_non_top
      ((((S.pullback_data_along_divisor.base_change_along_field_ext L f).set_boundary
        (E.map (fun D : S.scheme_2.IdealSheafData => D.comap e.inv))).pullback_structure
        S.scheme_2 (S.top ≫ fiber_product_second_projection T L f) e.hom)).boundary E := by
    show torsion_data.equivalent_non_top
      (List.map (fun D : (pullback S.stratum_inclusion (spec_map_of_field_hom T.base L f)).IdealSheafData =>
        D.comap e.hom) (E.map (fun D : S.scheme_2.IdealSheafData => D.comap e.inv))) E
    rw [ideal_sheaf_prop_2]
    exact torsion_data.equivalent_non_top.Le_refl E
  have h_filtration_preserved : (((((S.pullback_data_along_divisor.base_change_along_field_ext L f).set_boundary
        (E.map (fun D : S.scheme_2.IdealSheafData => D.comap e.inv))).pullback_structure
        S.scheme_2 (S.top ≫ fiber_product_second_projection T L f) e.hom)).set_boundary E).good_hypotheses := by
    rw [distance_triangle_ineq]
    exact hV
  have h_endomorphism_preserves_filtration : (((((S.pullback_data_along_divisor.base_change_along_field_ext L f).set_boundary
        (E.map (fun D : S.scheme_2.IdealSheafData => D.comap e.inv))).pullback_structure
        S.scheme_2 (S.top ≫ fiber_product_second_projection T L f) e.hom)).set_boundary E).dim ≤ n := hd
  have h_set_boundary : (((((S.pullback_data_along_divisor.base_change_along_field_ext L f).set_boundary
        (E.map (fun D : S.scheme_2.IdealSheafData => D.comap e.inv))).pullback_structure
        S.scheme_2 (S.top ≫ fiber_product_second_projection T L f) e.hom)).set_boundary E).multiplicity_bound_torsion_data_pullback_tower := by
    rw [distance_triangle_ineq]
    exact (torsion_data.multiplicity_bound_iff _).mpr
      (fun y => S.ideal_comap_multiplicity_bound hT comap_compat_2 add_order_eq_n y)
  have smooth_hom : AlgebraicGeometry.Smooth e.hom := inferInstance
  have h_surjective_6 : AlgebraicGeometry.Surjective e.hom := inferInstance
  have hstrict := @full_inductive_property.h_inductive_step_3 (fun d => d ≤ n) F h_ideal_sheaf_2 hF
    ((S.pullback_data_along_divisor.base_change_along_field_ext L f).set_boundary
      (E.map (fun D : S.scheme_2.IdealSheafData => D.comap e.inv)))
    h_sign dim_formula h_set_boundary_3 S.scheme_2 (S.top ≫ fiber_product_second_projection T L f) e.hom smooth_hom h_surjective_6 hsnd E h_equiv_non_top_3
    h_filtration_preserved h_endomorphism_preserves_filtration h_set_boundary
  have hres := pullback_pos_def_instance.composition_of hstrict
  rw [hfst] at hres
  exact transport_heq_property F S.pullback_data_along_divisor distance_triangle_ineq S.left S.left HEq.rfl hres

theorem bounded_dim_fiber_property_with_threshold (hG : boundary_pair_structure.{u}) (τ : ideal_sheaf_data_compat_class.{u}) (n : ℕ)
    (F h_ideal_sheaf_2 : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hF : full_inductive_property (fun d => d ≤ n) F h_ideal_sheaf_2)
    (T : torsion_data.{u}) (hT : T.good_hypotheses) (hdim : T.dim ≤ n) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) :
    smoothness_data_bundle τ F n T (fiber_product_first_projection T L f) L (fiber_product_second_projection T L f) := by
  have homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat (fiber_product_first_projection T L f) :=
    inferInstanceAs
      (AlgebraicGeometry.Flat (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)))
  exact ⟨bounded_dim_fiber_property hG n F h_ideal_sheaf_2 hF T hT hdim L f, homogeneous_lift_valuation_coefficient_matrix_encoding,
    flat_morphism_fiber_property_with_threshold hG τ T hT (fiber_product_first_projection T L f)
      (generic_fiber_satisfies_comap_compat hG T hT L f) L (fiber_product_second_projection T L f),
    flat_morphism_fiber_property hG T (fiber_product_first_projection T L f) L (fiber_product_second_projection T L f),
    generic_fiber_satisfies_comap_compat hG T hT L f⟩

end ideal_sheaf_smooth_resolution

end
