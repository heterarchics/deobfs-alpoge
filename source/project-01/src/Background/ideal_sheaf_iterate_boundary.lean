import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.etale_presheaf_compat
import Background.stalk_ideal_germ
import Background.smooth_ideal_order
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.boundary_divisor_smooth
import Background.ideal_sheaf_resolution_2
import Background.diagram_sequence_construction
import Background.ideal_sheaf_evaluation
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.ideal_sheaf_smooth_tower
import Background.kernel_closed_immersion
import Background.ideal_tower_pullback
import Background.divisor_cover_construction
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.iterated_blowup_schemes
import Background.ideal_sheaf_stratification
import Background.iterated_comap_ideals
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem nat_cast_succ_ne_le (n : ℕ) : ¬ ((n : ℕ∞) + 1 ≤ (n : ℕ∞)) := by
  rw [ENat.add_one_le_iff (ENat.natCast_ne_top n)]
  exact lt_irrefl _

private def ideal_sheaf_data_iterate {X : Scheme.{u}} (d : scheme_tower X)
    (e_two_arg_function : (d.obj 0).IdealSheafData) (t : ℕ) : (d.obj t).IdealSheafData :=
  Nat.rec (motive := fun n => (d.obj n).IdealSheafData) e_two_arg_function
    (fun n ih => ideal_sheaf_data_ker_of_morphism (d.map n) (d.center n) ih) t

private theorem ideal_sheaf_data_iterate_succ {X : Scheme.{u}} (d : scheme_tower X)
    (e_two_arg_function : (d.obj 0).IdealSheafData) (t : ℕ) :
    ideal_sheaf_data_iterate d e_two_arg_function (t + 1) =
      ideal_sheaf_data_ker_of_morphism (d.map t) (d.center t) (ideal_sheaf_data_iterate d e_two_arg_function t) := rfl

private theorem boundary_length_bound {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : tower_with_ideal_data p I m E) (n : ℕ) :
    n ≤ S.length → E.length ≤ (S.boundary n).length := by
  induction n with
  | zero =>
    intro _
    simp [S.boundary_zero]
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 : (S.boundary (n + 1)).length = (S.boundary n).length + 1 := by
      rw [S.h_tower n (by omega)]
      simp
    omega

private theorem boundary_zero_comap_ideal_sheaf_smooth_resolution_2 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : tower_with_ideal_data p I m E) (j : ℕ) (hj : j < E.length)
    (h : j < (S.boundary 0).length) :
    (S.boundary 0).get ⟨j, h⟩ = (E.get ⟨j, hj⟩).comap S.isoZero.hom := by
  have hb := S.boundary_zero
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_of_eq hb h, List.getElem_map]

private theorem boundary_succ_pushforward {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : tower_with_ideal_data p I m E) (j n : ℕ) (hn : n < S.length)
    (hjn : j < (S.boundary n).length) (h : j < (S.boundary (n + 1)).length) :
    (S.boundary (n + 1)).get ⟨j, h⟩ =
      ideal_sheaf_data_ker_of_morphism (S.blowup_sequence_step n) (S.center n) ((S.boundary n).get ⟨j, hjn⟩) := by
  have hb := S.h_tower n hn
  have hlen : j < (List.map (ideal_sheaf_data_ker_of_morphism (S.blowup_sequence_step n) (S.center n))
      (S.boundary n)).length := by
    rw [List.length_map]
    exact hjn
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_of_eq hb h]
  simp [List.getElem_append_left hlen]

private theorem ideal_factorization_product (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj = T.ideal := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := boundary_divisor_ideal_factorization T hV j hj
  have hex : ideal_sheaf_data_comap (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
      = ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj := by
    rw [ideal_sheaf_data_comap_eq, Scheme.IdealSheafData.comap_id]
  have hA : (T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme) = T.ideal := by
    rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
  have h1 : ∃ B, ideal_sheaf_data_comap (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) ^ T.mult * B
      = (T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme) := by
    refine ⟨J, ?_⟩
    rw [hex, hA]
    exact left_kernel_of_one_minus_eps
  have h2 := ideal_quotient_by_power_spec ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
    (ideal_sheaf_data_comap (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) T.mult h1
  rw [hex, hA] at h2
  unfold ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j
  rw [hex, hA]
  exact h2

theorem closed_immersion_support_image {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) :
    (↑(pushforward_ideal ι Z).support : Set ↥X) = ⇑ι '' (↑Z.support : Set ↥S) :=
  closed_immersion_comap_support_image ι Z

namespace iterated_comap_ideal_preservation

theorem iterate_support_preimage {X : Scheme.{u}} (d : scheme_tower X) (B : (d.obj 0).IdealSheafData)
    (t : ℕ) :
    (↑(iterate_comap_along_diagram d B t).support : Set ↥(d.obj t)) =
      ⇑(d.proj t ≫ d.isoZero.inv) ⁻¹' (↑B.support : Set ↥(d.obj 0)) := by
  induction t with
  | zero =>
    have h0 : d.proj 0 ≫ d.isoZero.inv = 𝟙 (d.obj 0) := by
      rw [scheme_tower.proj_zero_2]
      exact d.isoZero.hom_inv_id
    rw [iterated_comap_zero, h0]
    ext x
    simp only [Set.mem_preimage, Scheme.Hom.id_base, TopCat.id_app]
  | succ t ih =>
    have hcomp : d.proj (t + 1) ≫ d.isoZero.inv
        = d.map t ≫ (d.proj t ≫ d.isoZero.inv) := by
      rw [scheme_tower.proj_succ, Category.assoc]
    ext x
    rw [iterated_comap_succ]
    have hmem : x ∈ (↑((iterate_comap_along_diagram d B t).comap (d.map t)).support :
          Set ↥(d.obj (t + 1))) ↔
        d.map t x ∈ (↑(iterate_comap_along_diagram d B t).support : Set ↥(d.obj t)) :=
      Scheme.IdealSheafData.comap_support_iff
    rw [hmem, ih, hcomp]
    simp only [Set.mem_preimage, Scheme.Hom.comp_apply]

end iterated_comap_ideal_preservation

namespace ideal_sheaf_boundary_tower

theorem boundary_components_disjoint_ideal_sheaf_boundary_tower_3 (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (add_order_eq_n_2 : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) :
    Disjoint ((restricted_ideal_at_boundary_j T j hj).support : Set ↥T.scheme)
      ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme) := by
  have := hV.charZero
  have := hV.smooth
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have v_le_bound_expr := ideal_factorization_product T hV j hj
  have ha : 1 ≤ ideal_sheaf_order (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) x :=
    (multiplicity_pos_iff_support _ _).2 hx2
  have h_place_height_2 : 1 ≤ ideal_sheaf_order (restricted_ideal_at_boundary_j T j hj) x :=
    (multiplicity_pos_iff_support _ _).2 hx1
  have h3 : ideal_sheaf_order T.ideal x
      = (T.mult : ℕ∞) * ideal_sheaf_order (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) x
        + ideal_sheaf_order (restricted_ideal_at_boundary_j T j hj) x := by
    rw [← v_le_bound_expr, order_function_additive T.base T.stratum_inclusion, order_function_power T.base T.stratum_inclusion]
  have hm : (T.mult : ℕ∞) ≤ (T.mult : ℕ∞) * ideal_sheaf_order (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) x := by
    calc (T.mult : ℕ∞) = (T.mult : ℕ∞) * 1 := (mul_one _).symm
      _ ≤ (T.mult : ℕ∞) * ideal_sheaf_order (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) x := by gcongr
  have h_aux_9 : (T.mult : ℕ∞) + 1 ≤ ideal_sheaf_order T.ideal x := by
    rw [h3]
    exact add_le_add hm h_place_height_2
  exact nat_cast_succ_ne_le T.mult (le_trans h_aux_9 (add_order_eq_n_2 x))

private theorem tower_iso_zero_is_identity (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (lifted_filtration_iso_zero_refl (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr)

private theorem constructed_iso_zero_inv_is_id (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).isoZero.inv = 𝟙 T.scheme :=
  congrArg Iso.inv (lifted_filtration_iso_zero_refl (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr)

private theorem constructed_proj_zero_compat (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj 0 ≫ T.stratum_inclusion = T.stratum_inclusion := by
  have h1 : (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj 0 = 𝟙 T.scheme :=
    (scheme_tower.proj_zero_2 _).trans (tower_iso_zero_is_identity hres hno T j hj I₀ E₀ s hpr)
  rw [h1]
  exact Category.id_comp T.stratum_inclusion

private theorem constructed_proj_n_iso_zero_inv_compat (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (n : ℕ) :
    (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj n ≫
        (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).isoZero.inv
      = (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj n := by
  rw [constructed_iso_zero_inv_is_id hres hno T j hj I₀ E₀ s hpr]
  exact Category.comp_id ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj n)

private theorem extended_sequence_length_succ (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) :
    (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).length = s.length + 1 := by
  have h1 : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).length
      = s.length + 1 := by
    rw [scheme_tower.dia_extend_length,
      boundary_subscheme_length_preserved hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr]
  exact h1

private theorem extended_sequence_map_eq (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) (n : ℕ) :
    (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).blowup_sequence_step n =
      (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).map n :=
  deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_map_eq
    ((scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).build_tower_object
      T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds) n

private theorem tower_center_succ_eq_ideal_sheaf_boundary_tower_2 (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) (n : ℕ) :
    (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).center n =
      (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).center n :=
  deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq
    ((scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).build_tower_object
      T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds) n

private theorem tower_zeroth_map_is_identity (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) :
    (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).blowup_sequence_step 0 = 𝟙 T.scheme := by
  rw [extended_sequence_map_eq hres hno T j hj hb s hpr main_conjunction_third_group_holds 0, scheme_tower.dia_extend_map_zero]
  exact tower_iso_zero_is_identity hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr

private theorem tower_succ_map_eq_proj (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) (n : ℕ) :
    (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).blowup_sequence_step (n + 1) =
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).map n :=
  (extended_sequence_map_eq hres hno T j hj hb s hpr main_conjunction_third_group_holds (n + 1)).trans
    (scheme_tower.dia_extend_map_succ (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr) n)

private theorem tower_center_zero_eq (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) :
    (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).center 0 = boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj :=
  (tower_center_succ_eq_ideal_sheaf_boundary_tower_2 hres hno T j hj hb s hpr main_conjunction_third_group_holds 0).trans
    (scheme_tower.center_zero_eq_self (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr))

private theorem tower_center_succ_eq_ideal_sheaf_boundary_tower_3 (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) (n : ℕ) :
    (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).center (n + 1) =
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).center n :=
  (tower_center_succ_eq_ideal_sheaf_boundary_tower_2 hres hno T j hj hb s hpr main_conjunction_third_group_holds (n + 1)).trans
    (scheme_tower.center_succ_eq_d_center (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr) n)

private theorem tower_iso_zero_hom_is_identity (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) :
    (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (scheme_tower.dia_extend_iso_zero (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
    (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr))

private theorem tower_succ_proj_composed (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) (n : ℕ) :
    (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).composed_projection (n + 1) =
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).proj n ≫
        T.stratum_inclusion := by
  have h1 := deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_comp_proj_eq
    ((scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).build_tower_object
      T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds) (n + 1)
  have h2 := scheme_tower.tower_shift_proj_succ (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
    (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr) n
  exact h1.trans (congrArg (fun f => f ≫ T.stratum_inclusion) h2)

private theorem kernel_zeroth_morphism_eq_boundary (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr 0)
      = T.boundary.get ⟨j, hj⟩ := by
  have h2 := ker_boundary_step_zero_comap hres hno T j hj hb s hpr main_conjunction_third_group_holds
  rw [tower_iso_zero_hom_is_identity hres hno T j hj hb s hpr main_conjunction_third_group_holds,
    tower_zeroth_map_is_identity hres hno T j hj hb s hpr main_conjunction_third_group_holds] at h2
  have h3 : ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme)).comap (𝟙 T.scheme)
      = T.boundary.get ⟨j, hj⟩ := by
    rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
  exact h2.trans h3

private theorem boundary_membership_in_support (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary)
    (i : ℕ) (hi : i ≤ s.length + 1)
    (h : j < ((extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).boundary i).length) :
    ideal_sheaf_smooth_over_field ((extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).composed_projection i)
      (((extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).boundary i).get ⟨j, h⟩) := by
  have v_eval_ratio_eq : (T.step_three (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds) i).good_hypotheses :=
    torsion_data.good_hypotheses.step_three generic_freeness_condition_holds hV
      (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds) i
      (by rw [extended_sequence_length_succ hres hno T j hj hb s hpr main_conjunction_third_group_holds]; omega)
  have h2 : j < (T.step_three (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds) i).boundary.length := by
    rw [torsion_data.tower_succ_boundary_eq]
    exact h
  have h3 := boundary_satisfies_predicate
    (T.step_three (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds) i) v_eval_ratio_eq j h2
  rw [torsion_data.tower_succ_eq] at h3
  exact h3

private theorem boundary_succ_get_formula
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) :
    ∀ n, n ≤ s.length →
      ∀ h : j < ((extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).boundary (n + 1)).length,
        ((extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).boundary (n + 1)).get ⟨j, h⟩ =
          ideal_sheaf_data_iterate
            (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)
            (ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
              ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))) n := by
  intro n
  induction n with
  | zero =>
    intro _ h
    have norm_nonneg_z : j < ((extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).boundary 0).length :=
      lt_of_lt_of_le hj
        (boundary_length_bound (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds) 0 (Nat.zero_le _))
    rw [boundary_succ_pushforward (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds) j 0
        (by rw [extended_sequence_length_succ hres hno T j hj hb s hpr main_conjunction_third_group_holds]; omega) norm_nonneg_z h,
      boundary_zero_comap_ideal_sheaf_smooth_resolution_2 (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds) j hj norm_nonneg_z,
      tower_iso_zero_hom_is_identity hres hno T j hj hb s hpr main_conjunction_third_group_holds,
      tower_zeroth_map_is_identity hres hno T j hj hb s hpr main_conjunction_third_group_holds,
      tower_center_zero_eq hres hno T j hj hb s hpr main_conjunction_third_group_holds]
    rfl
  | succ n ih =>
    intro hn h
    have hn1 : j < ((extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).boundary (n + 1)).length :=
      lt_of_lt_of_le hj (boundary_length_bound (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds) (n + 1)
        (by rw [extended_sequence_length_succ hres hno T j hj hb s hpr main_conjunction_third_group_holds]; omega))
    rw [boundary_succ_pushforward (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds) j (n + 1)
        (by rw [extended_sequence_length_succ hres hno T j hj hb s hpr main_conjunction_third_group_holds]; omega) hn1 h,
      ih (by omega) hn1,
      tower_succ_map_eq_proj hres hno T j hj hb s hpr main_conjunction_third_group_holds n,
      tower_center_succ_eq_ideal_sheaf_boundary_tower_3 hres hno T j hj hb s hpr main_conjunction_third_group_holds n]
    rfl

private theorem proj_maps_support_into_ideal_support (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism) :
    ∀ n, n ≤ s.length → ∀ y : ↥((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).obj n),
      y ∈ (↑((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).ideal n).support :
          Set ↥((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).obj n)) →
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proj n y ∈
        (↑(boundary_step_with_provided_data T j hj).ideal.support : Set ↥(boundary_step_with_provided_data T j hj).scheme) := by
  intro n
  induction n with
  | zero =>
    intro _ y hy
    have h1 : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).ideal 0
        = (boundary_step_with_provided_data T j hj).ideal.comap (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).isoZero.hom :=
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).derivation_closed_ideal_is_zero
    rw [h1] at hy
    have h2 : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).isoZero.hom y ∈
        (↑(boundary_step_with_provided_data T j hj).ideal.support : Set ↥(boundary_step_with_provided_data T j hj).scheme) :=
      Scheme.IdealSheafData.comap_support_iff.mp hy
    have h3 : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proj 0
        = (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).isoZero.hom :=
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proj_zero
    rw [h3]
    exact h2
  | succ n ih =>
    intro hn y hy
    have hn' : n < (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).length := by
      rw [deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved]
      omega
    have h2 := (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).tower_index_bound n hn'
    have h1 : (1 : ℕ∞) ≤ ideal_sheaf_order ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).ideal (n + 1)) y :=
      (multiplicity_pos_iff_support _ _).2 hy
    have h5 : ideal_sheaf_order (ideal_sheaf_data_comap ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).map n)
            ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).center n) ^ (boundary_step_with_provided_data T j hj).mult) y
          + ideal_sheaf_order ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).ideal (n + 1)) y
        ≤ ideal_sheaf_order (ideal_sheaf_data_comap ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).map n)
            ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).center n) ^ (boundary_step_with_provided_data T j hj).mult
            * (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).ideal (n + 1)) y := by
      apply ideal_sheaf_order_mul_le_add
    rw [h2] at h5
    have reduction_coordinate_height_dichotomy : (1 : ℕ∞) ≤ ideal_sheaf_order (((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).ideal n).comap
        ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).map n)) y :=
      le_trans (le_trans h1 le_add_self) h5
    have h7 : y ∈ (↑(((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).ideal n).comap
        ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).map n)).support :
          Set ↥((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).obj (n + 1))) :=
      (multiplicity_pos_iff_support _ _).1 reduction_coordinate_height_dichotomy
    have z_sub_x_ne_zero : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).map n y ∈
        (↑((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).ideal n).support :
          Set ↥((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).obj n)) :=
      Scheme.IdealSheafData.comap_support_iff.mp h7
    have h_sub_ne_zero := ih (by omega) _ z_sub_x_ne_zero
    have eval_sum_result : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proj (n + 1)
        = (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).map n ≫ (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proj n :=
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proj_succ n
    rw [eval_sum_result]
    exact h_sub_ne_zero

private theorem center_and_complement_disjoint
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.good_hypotheses)
    (add_order_eq_n_2 : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (ideal_restriction_norm_bound : (boundary_step_with_provided_data T j hj).good_hypotheses)
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (hcomp : ∀ t ≤ s.length,
      boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr t ≫
          (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).proj t =
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
    (n : ℕ) (hn : n < s.length) :
    Disjoint
      (↑((boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
          (restricted_boundary_at_j T j hj) s hpr).center n).support :
        Set ↥((boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).obj n))
      (↑(iterated_comap_ideal_preservation.iterate_comap_along_diagram
          (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)
          (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) n).support :
        Set ↥((boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
          (restricted_boundary_at_j T j hj) s hpr).obj n)) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [support_image_under_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
    (restricted_boundary_at_j T j hj) s hpr n] at hy1
  obtain ⟨z, hz, rfl⟩ := hy1
  have hn' : n < (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).length := by
    rw [deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved]
    exact hn
  have h_deform := (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).h_tower_cond n hn' hz
  rw [ideal_sheaf_vanishing_set_mem] at h_deform
  have hz2 : (1 : ℕ∞) ≤ ideal_sheaf_order ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).ideal n) z :=
    le_trans (by exact_mod_cast ideal_restriction_norm_bound.one_le_mult) h_deform
  have hzs : z ∈ (↑((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).ideal n).support :
      Set ↥((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).obj n)) :=
    (multiplicity_pos_iff_support _ _).1 hz2
  have hw1 := proj_maps_support_into_ideal_support T j hj s n (le_of_lt hn) z hzs
  have exists_lift_with_decomposition : (T.boundary.get ⟨j, hj⟩).subschemeι ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proj n z)
      ∈ (↑(restricted_ideal_at_boundary_j T j hj).support : Set ↥T.scheme) :=
    Scheme.IdealSheafData.comap_support_iff.mp hw1
  have hsupp := iterated_comap_ideal_preservation.iterate_support_preimage
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)
      (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) n
  rw [constructed_proj_n_iso_zero_inv_compat hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
    (restricted_boundary_at_j T j hj) s hpr n] at hsupp
  rw [hsupp] at hy2
  have hz' : z ∈ ⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
        (restricted_boundary_at_j T j hj) s hpr n ≫
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).proj n) ⁻¹'
      (↑(boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme) := hy2
  rw [hcomp n (le_of_lt hn)] at hz'
  exact (Set.disjoint_left.1
    (boundary_components_disjoint_ideal_sheaf_boundary_tower_3 T hV add_order_eq_n_2 j hj)) exists_lift_with_decomposition hz'

theorem kernel_in_support_of_projection (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (ideal_pullback_compat_2 : ideal_pullback_compatibility.{u})
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.good_hypotheses)
    (add_order_eq_n_2 : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (ideal_restriction_norm_bound : (boundary_step_with_provided_data T j hj).good_hypotheses)
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcomp : ∀ t ≤ s.length,
      boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr t ≫
          (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).proj t =
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :
    ∀ t ≤ s.length,
      ideal_sheaf_smooth_over_field ((extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).composed_projection (t + 1))
        (AlgebraicGeometry.Scheme.Hom.ker
          (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr t)) := by
  classical
  have := hV.charZero
  have := hV.smooth
  have hL : s.length ≤ (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
      (restricted_boundary_at_j T j hj) s hpr).length :=
    le_of_eq (boundary_subscheme_length_preserved hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
      (restricted_boundary_at_j T j hj) s hpr).symm
  have infimum_bound : ∀ t, t ≤ s.length → IsLocallyNoetherian
      ((boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).obj t) := by
    intro t h_norm_sq_nonneg
    have : AlgebraicGeometry.IsNoetherian
        ((boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).obj t) :=
      lifted_filtration_noetherian (T.boundary.get ⟨j, hj⟩).subschemeι
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr t
        (le_of_le_of_eq h_norm_sq_nonneg (deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved s).symm)
    infer_instance
  have eval_homogeneous_scaling_integral_nullstellensatz : ∀ t, t ≤ s.length → AlgebraicGeometry.Smooth
      ((boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).proj t ≫
        T.stratum_inclusion) := by
    intro t h_norm_sq_nonneg
    have h1 := tower_with_ideal_data.strat_morphisms_are_smooth generic_freeness_condition_holds hV
      (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds) (t + 1)
      (by rw [extended_sequence_length_succ hres hno T j hj hb s hpr main_conjunction_third_group_holds]; omega)
    rw [tower_succ_proj_composed hres hno T j hj hb s hpr main_conjunction_third_group_holds t] at h1
    exact h1
  intro t ht
  rw [tower_succ_proj_composed hres hno T j hj hb s hpr main_conjunction_third_group_holds t]
  refine iterated_comap_ideal_preservation.smooth_preservation_under_factorization T.stratum_inclusion
    (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)
    s.length hL infimum_bound eval_homogeneous_scaling_integral_nullstellensatz
    (fun n => AlgebraicGeometry.Scheme.Hom.ker
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr n))
    (ideal_sheaf_data_iterate
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)
      (ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
        ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))))
    (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  · rw [kernel_zeroth_morphism_eq_boundary hres hno T j hj hb s hpr main_conjunction_third_group_holds]
    exact (ideal_sheaf_eval_boundary.boundary_colon_mul_eq_boundary T hV j hj).symm
  · exact ideal_sheaf_eval_boundary.boundary_colon_support_disjoint T hV j hj
  · intro n hn
    exact lifted_filtration_kernel_formula (T.boundary.get ⟨j, hj⟩).subschemeι
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr n
      (by rw [deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved]; exact hn)
  · intro n _
    exact ideal_sheaf_data_iterate_succ _ _ n
  · rw [constructed_proj_zero_compat hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
      (restricted_boundary_at_j T j hj) s hpr]
    exact ideal_sheaf_eval_boundary.boundary_colon_membership T hV j hj
  · intro n hn
    have hlt : j < ((extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).boundary (n + 1)).length :=
      lt_of_lt_of_le hj (boundary_length_bound (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds) (n + 1)
        (by rw [extended_sequence_length_succ hres hno T j hj hb s hpr main_conjunction_third_group_holds]; omega))
    have h1 := boundary_membership_in_support hres hno T hV j hj hb s hpr main_conjunction_third_group_holds (n + 1)
      (by omega) hlt
    rw [boundary_succ_get_formula hres hno T j hj hb s hpr main_conjunction_third_group_holds n hn hlt,
      tower_succ_proj_composed hres hno T j hj hb s hpr main_conjunction_third_group_holds n] at h1
    exact h1
  · intro n hn
    exact center_and_complement_disjoint hres hno T hV add_order_eq_n_2 j hj
      ideal_restriction_norm_bound s hpr hcomp n hn

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
