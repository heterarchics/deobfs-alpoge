import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.noetherian_affine_morphisms
import Background.closed_immersion_pullback
import Background.comap_subscheme_isomorphism
import Background.ideal_sheaf_conditions
import Background.ideal_sheaf_conditions_2
import Background.borel_dimension_induction
import Background.boundary_step_multiplicity
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.resolution_sheaf_data
import Background.divisor_cover_construction
import Background.ideal_sheaf_construction
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.affine_embedding_tower
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

abbrev extract_scheme_hom_from_boundary_data (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) :
    T.ultrafilter_limit_homomorphism :=
  ((boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).build_tower_object
      T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data

abbrev extract_scheme_hom_from_boundary_data_alt (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) :
    T.ultrafilter_limit_homomorphism :=
  ((scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).build_tower_object
      T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data

end ideal_sheaf_boundary_tower

structure boundary_construction_properties_ideal_sheaf_smooth_resolution_3 (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) : Prop where
  boundary_construction_property :
    ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
        ((ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme))
  ker_boundary_step_zero :
    ∀ (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
      (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
      (main_conjunction_third_group_holds : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
          (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
            T.stratum_inclusion T.ideal T.mult T.boundary),
      AlgebraicGeometry.Scheme.Hom.ker
          (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
            (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr 0) =
        (T.boundary.get ⟨j, hj⟩).comap
          (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds).isoZero.hom
  ker_boundary_step_zero_comap :
    ∀ (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
      (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
      (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
      (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
          (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
            (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).tower_conditions
            T.stratum_inclusion T.ideal T.mult T.boundary),
      AlgebraicGeometry.Scheme.Hom.ker
          (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
            (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr 0) =
        ((T.boundary.get ⟨j, hj⟩).comap
            (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).isoZero.hom).comap
          ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).blowup_sequence_step 0)
  h_boundary_prop_2 :
    ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ (j : ℕ) (hj : j < T.boundary.length) (S : T.ultrafilter_limit_homomorphism),
      ideal_sheaf_smooth_over_field (S.composed_projection 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
  chain_step_subset_boundary_preimage :
    ∀ (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
      (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
      (main_conjunction_third_group_holds : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
          (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
            T.stratum_inclusion T.ideal T.mult T.boundary),
      ∀ t < s.length,
        s.boundary_support_union t ⊆
          ⇑(ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
              (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr t) ⁻¹'
            ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds).boundary_support_union_excluding j t)
  extended_chain_step_subset_boundary_preimage :
    ∀ (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
      (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
      (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
      (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
          (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
            (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).tower_conditions
            T.stratum_inclusion T.ideal T.mult T.boundary),
      ∀ t < s.length,
        s.boundary_support_union t ⊆
          ⇑(ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr t) ⁻¹'
            ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).boundary_support_union_excluding j (t + 1))
  one_le_mult : ∀ T : torsion_data.{u}, T.good_hypotheses → 1 ≤ T.mult
  boundary_prop_2 :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
      T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ →
        (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses →
        ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
          (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
          (main_conjunction_third_group_holds : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
              (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
                T.stratum_inclusion T.ideal T.mult T.boundary),
        ∀ t ≤ s.length,
          ideal_sheaf_smooth_over_field ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds).composed_projection t)
            (AlgebraicGeometry.Scheme.Hom.ker
              (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
                (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr t))
  boundary_prop_4 :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
      T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ →
        ∀ (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)),
        (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses →
        ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
          (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
          (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
              (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).tower_conditions
                T.stratum_inclusion T.ideal T.mult T.boundary),
        ∀ t ≤ s.length,
          ideal_sheaf_smooth_over_field ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).composed_projection (t + 1))
            (AlgebraicGeometry.Scheme.Hom.ker
              (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr t))
  eval_decompose_via_construction :
    ∀ (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
      (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
      (main_conjunction_third_group_holds : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
          (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
            T.stratum_inclusion T.ideal T.mult T.boundary),
      ∀ t : ℕ,
        s.composed_projection t =
          ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
              (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr t ≫
            (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds).composed_projection t
  eval_decompose_shifted_index :
    ∀ (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
      (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
      (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
      (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
          (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
            (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).tower_conditions
            T.stratum_inclusion T.ideal T.mult T.boundary),
      ∀ t : ℕ,
        s.composed_projection t =
          ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr t ≫
            (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).composed_projection (t + 1)
  field_prop :
    ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
      (I : X.IdealSheafData),
      ((pushforward_ideal f I).support : Set ↥Y) ⊆
        ((AlgebraicGeometry.Scheme.Hom.ker f).support : Set ↥Y)
  boundary_prop_3 :
    ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ((ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme) ⊆
        ((T.boundary.get ⟨j, hj⟩).support : Set ↥T.scheme)

private def ideal_sheaf_data_compatibility_condition (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (S : T.ultrafilter_limit_homomorphism) : Prop :=
  ∃ (D : (t : ℕ) → (S.blowup_sequence_term t).IdealSheafData) (b : Bool),
    (∀ t ≤ S.length, ideal_sheaf_smooth_over_field (S.composed_projection t) (D t)) ∧
    D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom ∧
    (∀ t < S.length,
        ((S.center t).support : Set ↥(S.blowup_sequence_term t)) ⊆ ((D t).support : Set ↥(S.blowup_sequence_term t))) ∧
    (b = true →
      0 < S.length ∧
      IsOpen (⇑(D 0).subschemeι ⁻¹' (((S.center 0).support : Set ↥(S.blowup_sequence_term 0)))) ∧
      D 1 = (D 0).comap (S.blowup_sequence_step 0)) ∧
    (∀ t < S.length, (b = true → t ≠ 0) →
        D (t + 1) = ideal_sheaf_data_ker_of_morphism (S.blowup_sequence_step t) (S.center t) (D t)) ∧
    (ideal_sheaf_vanishing_set S.terminal_ideal T.mult ∩ ((D S.length).support : Set ↥(S.blowup_sequence_term S.length)) = ∅) ∧
    (∀ t < S.length, (b = true → t ≠ 0) →
      ∃ J : (D t).subscheme.IdealSheafData,
        gen_generic_preservation J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.boundary_support_union_excluding j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        ideal_sheaf_relation (D t).subscheme ((D t).subschemeι ≫ S.composed_projection t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.boundary_support_union_excluding j t)
          ((S.center t).comap (D t).subschemeι))

private theorem ideal_sheaf_data_main_inductive_step {T : torsion_data.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.ultrafilter_limit_homomorphism) (len : ℕ) (D : (t : ℕ) → (S.blowup_sequence_term t).IdealSheafData) (hlen : S.length = len)
    (h1 : ∀ t ≤ len, ideal_sheaf_smooth_over_field (S.composed_projection t) (D t))
    (h2 : D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3 : ∀ t < len, ((S.center t).support : Set ↥(S.blowup_sequence_term t)) ⊆ ((D t).support : Set ↥(S.blowup_sequence_term t)))
    (h5 : ∀ t < len, D (t + 1) = ideal_sheaf_data_ker_of_morphism (S.blowup_sequence_step t) (S.center t) (D t))
    (reduction_coordinate_height_dichotomy : ideal_sheaf_vanishing_set (S.ideal len) T.mult ∩ ((D len).support : Set ↥(S.blowup_sequence_term len)) = ∅)
    (h7 : ∀ t < len, ∃ J : (D t).subscheme.IdealSheafData,
        gen_generic_preservation J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.boundary_support_union_excluding j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        ideal_sheaf_relation (D t).subscheme ((D t).subschemeι ≫ S.composed_projection t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.boundary_support_union_excluding j t)
          ((S.center t).comap (D t).subschemeι)) :
    ideal_sheaf_data_compatibility_condition T j hj S := by
  subst hlen
  refine ⟨D, false, h1, h2, h3, fun h_place_height_2 => Bool.noConfusion h_place_height_2, fun t ht _ => h5 t ht, ?_,
    fun t ht _ => h7 t ht⟩
  rw [tower_with_ideal_data.terminal_ideal_unfold]
  exact reduction_coordinate_height_dichotomy

private theorem ideal_sheaf_data_main_succ_step {T : torsion_data.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.ultrafilter_limit_homomorphism) (len : ℕ) (hlen : S.length = len + 1)
    (norm_quotient_bound : (S.blowup_sequence_term 0).IdealSheafData) (left_minus_right_mul : (t : ℕ) → (S.blowup_sequence_term (t + 1)).IdealSheafData)
    (witness_exists_5 : ideal_sheaf_smooth_over_field (S.composed_projection 0) norm_quotient_bound)
    (h1b : ∀ t ≤ len, ideal_sheaf_smooth_over_field (S.composed_projection (t + 1)) (left_minus_right_mul t))
    (h2 : norm_quotient_bound = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3a : ((S.center 0).support : Set ↥(S.blowup_sequence_term 0)) ⊆ (norm_quotient_bound.support : Set ↥(S.blowup_sequence_term 0)))
    (b_norm_bound : ∀ t < len, ((S.center (t + 1)).support : Set ↥(S.blowup_sequence_term (t + 1))) ⊆
        ((left_minus_right_mul t).support : Set ↥(S.blowup_sequence_term (t + 1))))
    (h4 : IsOpen (⇑norm_quotient_bound.subschemeι ⁻¹' ((S.center 0).support : Set ↥(S.blowup_sequence_term 0))))
    (h_a4_ne_zero : left_minus_right_mul 0 = norm_quotient_bound.comap (S.blowup_sequence_step 0))
    (h5 : ∀ t < len, left_minus_right_mul (t + 1) =
        ideal_sheaf_data_ker_of_morphism (S.blowup_sequence_step (t + 1)) (S.center (t + 1)) (left_minus_right_mul t))
    (reduction_coordinate_height_dichotomy : ideal_sheaf_vanishing_set (S.ideal (len + 1)) T.mult ∩
                                           ((left_minus_right_mul len).support : Set ↥(S.blowup_sequence_term (len + 1))) = ∅)
    (h7 : ∀ t < len, ∃ J : (left_minus_right_mul t).subscheme.IdealSheafData,
        gen_generic_preservation J ∧
        (∀ x : ↥(left_minus_right_mul t).subscheme,
            (left_minus_right_mul t).subschemeι x ∉ S.boundary_support_union_excluding j (t + 1) →
              ∃ V : (left_minus_right_mul t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal (t + 1)).comap (left_minus_right_mul t).subschemeι).comap V.ι) ∧
        ideal_sheaf_relation (left_minus_right_mul t).subscheme ((left_minus_right_mul t).subschemeι ≫ S.composed_projection (t + 1)) J T.mult
          (⇑(left_minus_right_mul t).subschemeι ⁻¹' S.boundary_support_union_excluding j (t + 1))
          ((S.center (t + 1)).comap (left_minus_right_mul t).subschemeι)) :
    ideal_sheaf_data_compatibility_condition T j hj S := by
  refine ⟨fun t => Nat.rec (motive := fun t => (S.blowup_sequence_term t).IdealSheafData) norm_quotient_bound
      (fun t' _ => left_minus_right_mul t') t, true, ?_, h2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | t) ht
    · exact witness_exists_5
    · rw [hlen] at ht
      exact h1b t (by omega)
  · rintro (_ | t) ht
    · exact h3a
    · rw [hlen] at ht
      exact b_norm_bound t (by omega)
  · intro _
    refine ⟨?_, h4, h_a4_ne_zero⟩
    rw [hlen]
    exact Nat.succ_pos len
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h5 t (by omega)
  · rw [tower_with_ideal_data.terminal_ideal_unfold, hlen]
    exact reduction_coordinate_height_dichotomy
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h7 t (by omega)

private theorem comap_ker_closed_immersion_id {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] (I : X.IdealSheafData) :
    (pushforward_ideal f I).comap f = I :=
  ideal_sheaf_data_map_comap_eq f I

private theorem comap_preserves_empty_support {X Y : Scheme.{u}} (e : X ≅ Y)
    (I : Y.IdealSheafData) (m : ℕ) (h : ideal_sheaf_vanishing_set I m = (∅ : Set ↥Y)) :
    ideal_sheaf_vanishing_set (I.comap e.hom) m = (∅ : Set ↥X) := by
  rw [nth_level_comap_preimage, h, Set.preimage_empty]

private theorem factor_through_kernel_closed_immersion {k : Type u} [Field k]
    {X Y : Scheme.{u}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
    (ideal_comap_inl : X ⟶ Spec (CommRingCat.of k)) (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k))
    (I Z : X.IdealSheafData) (m : ℕ) (Mem : Set ↥X) (h_set_y : Set ↥Y)
    (ideal_sheaf_data_5 ZY : Y.IdealSheafData)
    (hp : ideal_comap_inl = f ≫ indexed_family_pullback_along_sigma)
    (theta_spanning : Mem ⊆ ⇑f ⁻¹' h_set_y)
    (hIY : ideal_sheaf_data_5.comap f = I)
    (morphism_eq_z : ZY = pushforward_ideal f Z)
    (hnz : gen_generic_preservation I)
    (h_analytic_at_11 : ideal_sheaf_relation X ideal_comap_inl I m Mem Z) :
    ∃ J : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.IdealSheafData,
      gen_generic_preservation J ∧
      (∀ x : ↥(AlgebraicGeometry.Scheme.Hom.ker f).subscheme,
          (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x ∉ h_set_y →
            ∃ V : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens, x ∈ V ∧
              J.comap V.ι =
                (ideal_sheaf_data_5.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι).comap V.ι) ∧
      ideal_sheaf_relation (AlgebraicGeometry.Scheme.Hom.ker f).subscheme
        ((AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ indexed_family_pullback_along_sigma) J m
        (⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' h_set_y)
        (ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι) := by
  have hpe : (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ indexed_family_pullback_along_sigma =
      (closed_immersion_ker_isomorphic_to_source f).hom ≫ ideal_comap_inl := by
    rw [hp, ← Category.assoc, closed_immersion_ker_iso_composed_with_f]
  have fiber_product_construction : I.comap (closed_immersion_ker_isomorphic_to_source f).hom =
      ideal_sheaf_data_5.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι := by
    rw [← hIY, ← closed_immersion_ker_iso_composed_with_f f, Scheme.IdealSheafData.comap_comp]
  refine ⟨I.comap (closed_immersion_ker_isomorphic_to_source f).hom,
    ideal_sheaf_property_preserved_under_iso (closed_immersion_ker_isomorphic_to_source f) I hnz, ?_, ?_⟩
  · intro x _
    refine ⟨⊤, trivial, ?_⟩
    exact congrArg
      (fun J => J.comap (⊤ : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens).ι) fiber_product_construction
  · have h_ideal_sheaf_pred := ideal_sheaf_relation.predicate_invariant_under_iso_eq_ideal_sheaf_smooth_resolution_3 (closed_immersion_ker_isomorphic_to_source f) hpe h_analytic_at_11
    have hsub : ⇑(closed_immersion_ker_isomorphic_to_source f).hom ⁻¹' Mem ⊆
        ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' h_set_y := by
      intro x hx
      rw [Set.mem_preimage] at hx
      have h2 := theta_spanning hx
      rw [Set.mem_preimage] at h2
      have corollary_Q : ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x
          = ⇑f (⇑(closed_immersion_ker_isomorphic_to_source f).hom x) := by
        rw [← closed_immersion_ker_iso_composed_with_f f]
        simp
      rw [Set.mem_preimage, corollary_Q]
      exact h2
    have h_comap_ker : ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι
        = Z.comap (closed_immersion_ker_isomorphic_to_source f).hom := by
      rw [morphism_eq_z, ← closed_immersion_ker_iso_composed_with_f f, Scheme.IdealSheafData.comap_comp,
        comap_ker_closed_immersion_id f Z]
    rw [h_comap_ker]
    exact ideal_sheaf_mem_enlarge hsub h_ideal_sheaf_pred

private theorem ideal_sheaf_data_base_case {T : torsion_data.{u}} (j : ℕ)
    (hj : j < T.boundary.length) (S : T.ultrafilter_limit_homomorphism) (hlen : S.length = 0)
    (eval_homogeneous_scaling_integral_nullstellensatz : ideal_sheaf_smooth_over_field (S.composed_projection 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom))
    (hcs : ideal_sheaf_vanishing_set T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    ideal_sheaf_data_compatibility_condition T j hj S := by
  refine ideal_sheaf_data_main_inductive_step j hj S 0
    (fun t => Nat.rec (motive := fun t => (S.blowup_sequence_term t).IdealSheafData)
      ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom) (fun _ _ => ⊤) t) hlen ?_ rfl ?_ ?_ ?_ ?_
  · intro t ht
    obtain rfl : t = 0 := Nat.le_zero.mp ht
    exact eval_homogeneous_scaling_integral_nullstellensatz
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · have hz : ideal_sheaf_vanishing_set (S.ideal 0) T.mult = (∅ : Set ↥(S.blowup_sequence_term 0)) := by
      rw [tower_with_ideal_data.derivation_closed_ideal_is_zero]
      exact comap_preserves_empty_support S.isoZero T.ideal T.mult hcs
    rw [hz, Set.empty_inter]
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)

private theorem kernel_of_succ_eq_step_map (hres : existence_of_factorization_through_closed_immersion.{u})
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData)
    (s : (ideal_sheaf_boundary_tower.substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (t : ℕ) (ht : t < s.length) :
    AlgebraicGeometry.Scheme.Hom.ker
        (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres noetherian_preservation_instance_exists T j hj I₀ E₀ s hpr
          (t + 1)) =
      ideal_sheaf_data_ker_of_morphism
        ((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj I₀ E₀ s hpr).map t)
        ((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj I₀ E₀ s hpr).center t)
        (AlgebraicGeometry.Scheme.Hom.ker
          (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres noetherian_preservation_instance_exists T j hj I₀ E₀ s hpr
            t)) := by
  have hlt : t < (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.length := by
    rw [show (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.length = s.length from
      deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved s]
    exact ht
  exact lifted_filtration_kernel_formula (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres noetherian_preservation_instance_exists hpr t hlt

private def ideal_sheaf_data_from_kernel (hres : existence_of_factorization_through_closed_immersion.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
        (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
          T.stratum_inclusion T.ideal T.mult T.boundary) (t : ℕ) :
    ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr main_conjunction_third_group_holds).blowup_sequence_term
      t).IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres noetherian_preservation_instance_exists T j hj
      (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr t)

private theorem kernel_tower_length_preserved (hres : existence_of_factorization_through_closed_immersion.{u})
    (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
        (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
          T.stratum_inclusion T.ideal T.mult T.boundary) :
    (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr main_conjunction_third_group_holds).length =
      s.length :=
  ideal_sheaf_boundary_tower.boundary_subscheme_length_preserved hres noetherian_preservation_instance_exists T j hj
    (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr

private theorem kernel_tower_satisfies_comap_condition (hres : existence_of_factorization_through_closed_immersion.{u})
    (h_degree_cond : boundary_construction_properties_ideal_sheaf_smooth_resolution_3 hres noetherian_preservation_instance_exists)
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.good_hypotheses)
    (hO : T.multiplicity_bound_torsion_data_pullback_tower) (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤)
    (v_eval_ratio_eq : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses)
    (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
        (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
          T.stratum_inclusion T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      ideal_sheaf_smooth_over_field
        ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr main_conjunction_third_group_holds).composed_projection t)
        (ideal_sheaf_data_from_kernel hres T j hj s hpr main_conjunction_third_group_holds t) :=
  h_degree_cond.boundary_prop_2 T hV hO hD j hj htop v_eval_ratio_eq s hpr main_conjunction_third_group_holds

private theorem kernel_tower_zero_matches_boundary (hres : existence_of_factorization_through_closed_immersion.{u})
    (h_degree_cond : boundary_construction_properties_ideal_sheaf_smooth_resolution_3 hres noetherian_preservation_instance_exists)
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
        (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
          T.stratum_inclusion T.ideal T.mult T.boundary) :
    ideal_sheaf_data_from_kernel hres T j hj s hpr main_conjunction_third_group_holds 0 =
      (T.boundary.get ⟨j, hj⟩).comap
        (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr
          main_conjunction_third_group_holds).isoZero.hom :=
  h_degree_cond.ker_boundary_step_zero T j hj s hpr main_conjunction_third_group_holds

private theorem kernel_tower_center_eq_ker_image (hres : existence_of_factorization_through_closed_immersion.{u})
    (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
        (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
          T.stratum_inclusion T.ideal T.mult T.boundary) (t : ℕ) :
    (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr main_conjunction_third_group_holds).center t =
      pushforward_ideal (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres noetherian_preservation_instance_exists T j hj
        (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr t)
        (s.center t) :=
  ideal_sheaf_boundary_tower.boundary_subscheme_center_identity hres noetherian_preservation_instance_exists
    T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr t

private theorem kernel_tower_center_support_contained (hres : existence_of_factorization_through_closed_immersion.{u})
    (h_degree_cond : boundary_construction_properties_ideal_sheaf_smooth_resolution_3 hres noetherian_preservation_instance_exists)
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
        (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
          T.stratum_inclusion T.ideal T.mult T.boundary) (t : ℕ) :
    (((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr
          main_conjunction_third_group_holds).center t).support :
        Set ↥((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr
          main_conjunction_third_group_holds).blowup_sequence_term t)) ⊆
      ((ideal_sheaf_data_from_kernel hres T j hj s hpr main_conjunction_third_group_holds t).support :
        Set ↥((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr
          main_conjunction_third_group_holds).blowup_sequence_term t)) := by
  have := ideal_sheaf_boundary_tower.boundary_morphism_is_closed_immersion hres
    noetherian_preservation_instance_exists T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
    (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr t
  rw [kernel_tower_center_eq_ker_image hres T j hj s hpr main_conjunction_third_group_holds t]
  exact h_degree_cond.field_prop _ _
    (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres noetherian_preservation_instance_exists T j hj
      (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr t) (s.center t)

private theorem kernel_tower_succ_step_recurrence (hres : existence_of_factorization_through_closed_immersion.{u})
    (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
        (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
          T.stratum_inclusion T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      ideal_sheaf_data_from_kernel hres T j hj s hpr main_conjunction_third_group_holds (t + 1) =
        ideal_sheaf_data_ker_of_morphism
          (((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
                (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s
                hpr).build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary
              main_conjunction_third_group_holds).to_ideal_sheaf_data.blowup_sequence_step t)
          (((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
                (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s
                hpr).build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary
              main_conjunction_third_group_holds).to_ideal_sheaf_data.center t)
          (ideal_sheaf_data_from_kernel hres T j hj s hpr main_conjunction_third_group_holds t) := by
  intro t ht
  rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_map_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq]
  exact kernel_of_succ_eq_step_map hres T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
    (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr t ht

private theorem kernel_tower_empty_support_intersection
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.good_hypotheses)
    (hO : T.multiplicity_bound_torsion_data_pullback_tower) (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤)
    (v_eval_ratio_eq : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses)
    (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
        (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
          T.stratum_inclusion T.ideal T.mult T.boundary)
    (hfin : ideal_sheaf_vanishing_set (s.ideal s.length) T.mult = ∅) :
    ideal_sheaf_vanishing_set
        ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr main_conjunction_third_group_holds).ideal
          s.length) T.mult ∩
      ((ideal_sheaf_data_from_kernel hres T j hj s hpr main_conjunction_third_group_holds s.length).support :
        Set ↥((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr
          main_conjunction_third_group_holds).blowup_sequence_term s.length)) = ∅ :=
  second_deriv_bound.locus_disjoint_kernel_support_inductive T hV hO hD j hj htop v_eval_ratio_eq s hpr hfin

private theorem local_ideal_sheaf_data_existence (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (h_degree_cond : boundary_construction_properties_ideal_sheaf_smooth_resolution_3 hres noetherian_preservation_instance_exists)
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.good_hypotheses)
    (hO : T.multiplicity_bound_torsion_data_pullback_tower) (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤)
    (v_eval_ratio_eq : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses)
    (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
        (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
          T.stratum_inclusion T.ideal T.mult T.boundary)
    (h_analytic_at_11 : ∀ t < s.length,
      ideal_sheaf_relation (s.blowup_sequence_term t) (s.composed_projection t) (s.ideal t) T.mult (s.boundary_support_union t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (ideal_sheaf_data_from_kernel hres T j hj s hpr main_conjunction_third_group_holds t).subscheme.IdealSheafData,
        gen_generic_preservation J ∧
        (∀ x : ↥(ideal_sheaf_data_from_kernel hres T j hj s hpr main_conjunction_third_group_holds t).subscheme,
            (ideal_sheaf_data_from_kernel hres T j hj s hpr main_conjunction_third_group_holds t).subschemeι x ∉
                (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr
                  main_conjunction_third_group_holds).boundary_support_union_excluding j t →
              ∃ V : (ideal_sheaf_data_from_kernel hres T j hj s hpr main_conjunction_third_group_holds t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr
                      main_conjunction_third_group_holds).ideal t).comap
                    (ideal_sheaf_data_from_kernel hres T j hj s hpr main_conjunction_third_group_holds t).subschemeι).comap V.ι) ∧
        ideal_sheaf_relation (ideal_sheaf_data_from_kernel hres T j hj s hpr main_conjunction_third_group_holds t).subscheme
          ((ideal_sheaf_data_from_kernel hres T j hj s hpr main_conjunction_third_group_holds t).subschemeι ≫
            (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr
              main_conjunction_third_group_holds).composed_projection t) J T.mult
          (⇑(ideal_sheaf_data_from_kernel hres T j hj s hpr main_conjunction_third_group_holds t).subschemeι ⁻¹'
            (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr
              main_conjunction_third_group_holds).boundary_support_union_excluding j t)
          (((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr
            main_conjunction_third_group_holds).center t).comap (ideal_sheaf_data_from_kernel hres T j hj s hpr main_conjunction_third_group_holds t).subschemeι) := by
  intro t ht
  have := ideal_sheaf_boundary_tower.boundary_morphism_is_closed_immersion hres
    noetherian_preservation_instance_exists T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
    (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr t
  exact factor_through_kernel_closed_immersion
    (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres noetherian_preservation_instance_exists T j hj
      (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr t)
    (s.composed_projection t)
    ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr main_conjunction_third_group_holds).composed_projection t)
    (s.ideal t) (s.center t) T.mult (s.boundary_support_union t)
    ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr
      main_conjunction_third_group_holds).boundary_support_union_excluding j t)
    ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr main_conjunction_third_group_holds).ideal t)
    ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr main_conjunction_third_group_holds).center t)
    (h_degree_cond.eval_decompose_via_construction T j hj s hpr main_conjunction_third_group_holds t)
    (h_degree_cond.chain_step_subset_boundary_preimage T j hj s hpr main_conjunction_third_group_holds t ht)
    (second_deriv_bound.h_multiplicity_bound_4 T hV hO hD j hj htop v_eval_ratio_eq s hpr t (le_of_lt ht))
    (kernel_tower_center_eq_ker_image hres T j hj s hpr main_conjunction_third_group_holds t)
    (tower_with_ideal_data.ideal_property_2 generic_freeness_condition_holds v_eval_ratio_eq s t (le_of_lt ht))
    (h_analytic_at_11 t ht)

private theorem boundary_covering_property (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (h_degree_cond : boundary_construction_properties_ideal_sheaf_smooth_resolution_3 hres noetherian_preservation_instance_exists)
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.good_hypotheses)
    (hO : T.multiplicity_bound_torsion_data_pullback_tower) (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤)
    (v_eval_ratio_eq : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses)
    (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
        (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
          T.stratum_inclusion T.ideal T.mult T.boundary)
    (h_analytic_at_11 : ∀ t < s.length,
      ideal_sheaf_relation (s.blowup_sequence_term t) (s.composed_projection t) (s.ideal t) T.mult (s.boundary_support_union t) (s.center t))
    (hfin : ideal_sheaf_vanishing_set (s.ideal s.length) T.mult = ∅) :
    ideal_sheaf_data_compatibility_condition T j hj
      (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data hres noetherian_preservation_instance_exists T j hj s hpr main_conjunction_third_group_holds) :=
  ideal_sheaf_data_main_inductive_step j hj _ s.length (ideal_sheaf_data_from_kernel hres T j hj s hpr main_conjunction_third_group_holds)
    (kernel_tower_length_preserved hres T j hj s hpr main_conjunction_third_group_holds)
    (kernel_tower_satisfies_comap_condition hres h_degree_cond T hV hO hD j hj htop v_eval_ratio_eq s hpr main_conjunction_third_group_holds)
    (kernel_tower_zero_matches_boundary hres h_degree_cond T j hj s hpr main_conjunction_third_group_holds)
    (fun t _ => kernel_tower_center_support_contained hres h_degree_cond T j hj s hpr main_conjunction_third_group_holds t)
    (kernel_tower_succ_step_recurrence hres T j hj s hpr main_conjunction_third_group_holds)
    (kernel_tower_empty_support_intersection hres second_deriv_bound T hV hO hD j hj htop v_eval_ratio_eq s hpr main_conjunction_third_group_holds hfin)
    (local_ideal_sheaf_data_existence hres second_deriv_bound h_degree_cond T hV hO hD j hj htop v_eval_ratio_eq s hpr main_conjunction_third_group_holds h_analytic_at_11)

private def extend_chain_ideal_sheaf_data (hres : existence_of_factorization_through_closed_immersion.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s
          hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) (t : ℕ) :
    ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr main_conjunction_third_group_holds).blowup_sequence_term
      (t + 1)).IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres noetherian_preservation_instance_exists T j hj
      (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr t)

private theorem extended_chain_length_ideal_sheaf_smooth_resolution (hres : existence_of_factorization_through_closed_immersion.{u})
    (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s
          hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) :
    (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr main_conjunction_third_group_holds).length =
      s.length + 1 :=
  congrArg (fun m => m + 1)
    (ideal_sheaf_boundary_tower.boundary_subscheme_length_preserved hres noetherian_preservation_instance_exists T j hj
      (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)

private theorem extended_chain_iso_zero (hres : existence_of_factorization_through_closed_immersion.{u})
    (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s
          hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) :
    (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr main_conjunction_third_group_holds).isoZero =
      Iso.refl T.scheme :=
  scheme_tower.dia_extend_iso_zero (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
    (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
      (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)

private theorem extended_chain_center_zero (hres : existence_of_factorization_through_closed_immersion.{u})
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s
          hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) :
    (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr main_conjunction_third_group_holds).center 0 =
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj :=
  scheme_tower.center_zero_eq_self (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
    (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
      (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)

private theorem boundary_comap_iso_zero_identity (hres : existence_of_factorization_through_closed_immersion.{u})
    (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s
          hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) :
    (T.boundary.get ⟨j, hj⟩).comap
        (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
          main_conjunction_third_group_holds).isoZero.hom = T.boundary.get ⟨j, hj⟩ :=
  (congrArg (fun e => (T.boundary.get ⟨j, hj⟩).comap (Iso.hom e))
      (extended_chain_iso_zero hres T j hj hb s hpr main_conjunction_third_group_holds)).trans
    (Scheme.IdealSheafData.comap_id _)

private theorem center_zero_support_subset_boundary_support (hres : existence_of_factorization_through_closed_immersion.{u})
    (h_degree_cond : boundary_construction_properties_ideal_sheaf_smooth_resolution_3 hres noetherian_preservation_instance_exists)
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.good_hypotheses)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s
          hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) :
    (((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
          main_conjunction_third_group_holds).center 0).support :
        Set ↥((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
          main_conjunction_third_group_holds).blowup_sequence_term 0)) ⊆
      ((((T.boundary.get ⟨j, hj⟩).comap
          (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
            main_conjunction_third_group_holds).isoZero.hom).support) :
        Set ↥((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
          main_conjunction_third_group_holds).blowup_sequence_term 0)) := by
  rw [extended_chain_center_zero hres T j hj hb s hpr main_conjunction_third_group_holds,
    boundary_comap_iso_zero_identity hres T j hj hb s hpr main_conjunction_third_group_holds]
  exact h_degree_cond.boundary_prop_3 T hV j hj

private theorem boundary_comap_center_support_is_open
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (h_degree_cond : boundary_construction_properties_ideal_sheaf_smooth_resolution_3 hres noetherian_preservation_instance_exists)
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.good_hypotheses)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s
          hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) :
    IsOpen (⇑((T.boundary.get ⟨j, hj⟩).comap
        (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
          main_conjunction_third_group_holds).isoZero.hom).subschemeι ⁻¹'
      ((((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
          main_conjunction_third_group_holds).center 0).support) :
        Set ↥((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
          main_conjunction_third_group_holds).blowup_sequence_term 0))) := by
  rw [extended_chain_center_zero hres T j hj hb s hpr main_conjunction_third_group_holds,
    boundary_comap_iso_zero_identity hres T j hj hb s hpr main_conjunction_third_group_holds]
  exact h_degree_cond.boundary_construction_property T hV j hj

private theorem extended_chain_center_successor (hres : existence_of_factorization_through_closed_immersion.{u})
    (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s
          hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) (t : ℕ) :
    (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
        main_conjunction_third_group_holds).center (t + 1) =
      pushforward_ideal (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres noetherian_preservation_instance_exists T j hj
        (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr t)
        (s.center t) :=
  ideal_sheaf_boundary_tower.boundary_subscheme_center_identity hres noetherian_preservation_instance_exists
    T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr t

private theorem successor_center_support_subset_kernel_support (hres : existence_of_factorization_through_closed_immersion.{u})
    (h_degree_cond : boundary_construction_properties_ideal_sheaf_smooth_resolution_3 hres noetherian_preservation_instance_exists)
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s
          hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) (t : ℕ) :
    (((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
          main_conjunction_third_group_holds).center (t + 1)).support :
        Set ↥((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
          main_conjunction_third_group_holds).blowup_sequence_term (t + 1))) ⊆
      ((extend_chain_ideal_sheaf_data hres T j hj hb s hpr main_conjunction_third_group_holds t).support :
        Set ↥((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
          main_conjunction_third_group_holds).blowup_sequence_term (t + 1))) := by
  have := ideal_sheaf_boundary_tower.boundary_morphism_is_closed_immersion hres
    noetherian_preservation_instance_exists T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
    (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr t
  rw [extended_chain_center_successor hres T j hj hb s hpr main_conjunction_third_group_holds t]
  exact h_degree_cond.field_prop _ _
    (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres noetherian_preservation_instance_exists T j hj
      (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr t)
    (s.center t)

private theorem kernel_morphism_decomposition (hres : existence_of_factorization_through_closed_immersion.{u})
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    ∀ t < s.length,
      AlgebraicGeometry.Scheme.Hom.ker
          (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres noetherian_preservation_instance_exists T j hj
            (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr
            (t + 1)) =
        ideal_sheaf_data_ker_of_morphism
          ((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
              (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
                (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).map (t + 1))
          ((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
              (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
                (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).center (t + 1))
          (AlgebraicGeometry.Scheme.Hom.ker
            (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres noetherian_preservation_instance_exists T j hj
              (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr
              t)) := by
  intro t ht
  rw [scheme_tower.dia_extend_map_succ, scheme_tower.center_succ_eq_d_center]
  exact kernel_of_succ_eq_step_map hres T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
    (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr t ht

private theorem ideal_sheaf_data_successor_decomposition (hres : existence_of_factorization_through_closed_immersion.{u})
    (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s
          hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      extend_chain_ideal_sheaf_data hres T j hj hb s hpr main_conjunction_third_group_holds (t + 1) =
        ideal_sheaf_data_ker_of_morphism
          (((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
                (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
                  (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                  (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).build_tower_object
              T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data.blowup_sequence_step (t + 1))
          (((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
                (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
                  (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                  (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).build_tower_object
              T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data.center (t + 1))
          (extend_chain_ideal_sheaf_data hres T j hj hb s hpr main_conjunction_third_group_holds t) := by
  intro t ht
  rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_map_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq]
  exact kernel_morphism_decomposition hres T j hj hb s hpr t ht

private theorem boundary_step_successor_morphism_relation (hres : existence_of_factorization_through_closed_immersion.{u})
    (h_degree_cond : boundary_construction_properties_ideal_sheaf_smooth_resolution_3 hres noetherian_preservation_instance_exists)
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.good_hypotheses)
    (hO : T.multiplicity_bound_torsion_data_pullback_tower) (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13)
    (j : ℕ) (hj : j < T.boundary.length)
    (kernel_nonzero : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤)
    (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (v_eval_ratio_eq : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses)
    (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s
          hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      ideal_sheaf_smooth_over_field
        ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
          main_conjunction_third_group_holds).composed_projection (t + 1))
        (extend_chain_ideal_sheaf_data hres T j hj hb s hpr main_conjunction_third_group_holds t) :=
  h_degree_cond.boundary_prop_4 T hV hO hD j hj kernel_nonzero hb v_eval_ratio_eq s hpr main_conjunction_third_group_holds

private theorem boundary_step_zero_base_case (hres : existence_of_factorization_through_closed_immersion.{u})
    (h_degree_cond : boundary_construction_properties_ideal_sheaf_smooth_resolution_3 hres noetherian_preservation_instance_exists)
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s
          hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary) :
    extend_chain_ideal_sheaf_data hres T j hj hb s hpr main_conjunction_third_group_holds 0 =
      ((T.boundary.get ⟨j, hj⟩).comap
          (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
            main_conjunction_third_group_holds).isoZero.hom).comap
        ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
          main_conjunction_third_group_holds).blowup_sequence_step 0) :=
  h_degree_cond.ker_boundary_step_zero_comap T j hj hb s hpr main_conjunction_third_group_holds

private theorem boundary_terminal_support_disjoint
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.good_hypotheses)
    (hO : T.multiplicity_bound_torsion_data_pullback_tower) (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13)
    (j : ℕ) (hj : j < T.boundary.length)
    (kernel_nonzero : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤)
    (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (v_eval_ratio_eq : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses)
    (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s
          hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary)
    (hfin : ideal_sheaf_vanishing_set (s.ideal s.length) T.mult = ∅) :
    ideal_sheaf_vanishing_set
        ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
          main_conjunction_third_group_holds).ideal (s.length + 1)) T.mult ∩
      ((extend_chain_ideal_sheaf_data hres T j hj hb s hpr main_conjunction_third_group_holds s.length).support :
        Set ↥((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
          main_conjunction_third_group_holds).blowup_sequence_term (s.length + 1))) = ∅ :=
  second_deriv_bound.locus_disjoint_kernel_support_extend T hV hO hD j hj kernel_nonzero hb v_eval_ratio_eq s hpr hfin

private theorem boundary_step_local_factorization (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (h_degree_cond : boundary_construction_properties_ideal_sheaf_smooth_resolution_3 hres noetherian_preservation_instance_exists)
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.good_hypotheses)
    (hO : T.multiplicity_bound_torsion_data_pullback_tower) (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13)
    (j : ℕ) (hj : j < T.boundary.length)
    (kernel_nonzero : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤)
    (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (v_eval_ratio_eq : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses)
    (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s
          hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary)
    (h_analytic_at_11 : ∀ t < s.length,
      ideal_sheaf_relation (s.blowup_sequence_term t) (s.composed_projection t) (s.ideal t) T.mult (s.boundary_support_union t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (extend_chain_ideal_sheaf_data hres T j hj hb s hpr main_conjunction_third_group_holds t).subscheme.IdealSheafData,
        gen_generic_preservation J ∧
        (∀ x : ↥(extend_chain_ideal_sheaf_data hres T j hj hb s hpr main_conjunction_third_group_holds t).subscheme,
            (extend_chain_ideal_sheaf_data hres T j hj hb s hpr main_conjunction_third_group_holds t).subschemeι x ∉
                (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
                  main_conjunction_third_group_holds).boundary_support_union_excluding j (t + 1) →
              ∃ V : (extend_chain_ideal_sheaf_data hres T j hj hb s hpr main_conjunction_third_group_holds t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
                      main_conjunction_third_group_holds).ideal (t + 1)).comap
                    (extend_chain_ideal_sheaf_data hres T j hj hb s hpr main_conjunction_third_group_holds t).subschemeι).comap V.ι) ∧
        ideal_sheaf_relation (extend_chain_ideal_sheaf_data hres T j hj hb s hpr main_conjunction_third_group_holds t).subscheme
          ((extend_chain_ideal_sheaf_data hres T j hj hb s hpr main_conjunction_third_group_holds t).subschemeι ≫
            (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
              main_conjunction_third_group_holds).composed_projection (t + 1)) J T.mult
          (⇑(extend_chain_ideal_sheaf_data hres T j hj hb s hpr main_conjunction_third_group_holds t).subschemeι ⁻¹'
            (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
              main_conjunction_third_group_holds).boundary_support_union_excluding j (t + 1))
          (((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
            main_conjunction_third_group_holds).center (t + 1)).comap
              (extend_chain_ideal_sheaf_data hres T j hj hb s hpr main_conjunction_third_group_holds t).subschemeι) := by
  intro t ht
  have := ideal_sheaf_boundary_tower.boundary_morphism_is_closed_immersion hres
    noetherian_preservation_instance_exists T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
    (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr t
  exact factor_through_kernel_closed_immersion
    (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres noetherian_preservation_instance_exists T j hj
      (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr t)
    (s.composed_projection t)
    ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
      main_conjunction_third_group_holds).composed_projection (t + 1))
    (s.ideal t) (s.center t) T.mult (s.boundary_support_union t)
    ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
      main_conjunction_third_group_holds).boundary_support_union_excluding j (t + 1))
    ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
      main_conjunction_third_group_holds).ideal (t + 1))
    ((ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr
      main_conjunction_third_group_holds).center (t + 1))
    (h_degree_cond.eval_decompose_shifted_index T j hj hb s hpr main_conjunction_third_group_holds t)
    (h_degree_cond.extended_chain_step_subset_boundary_preimage T j hj hb s hpr main_conjunction_third_group_holds t ht)
    (second_deriv_bound.multiplicity_bound T hV hO hD j hj kernel_nonzero hb v_eval_ratio_eq s hpr t (le_of_lt ht))
    (extended_chain_center_successor hres T j hj hb s hpr main_conjunction_third_group_holds t)
    (tower_with_ideal_data.ideal_property_2 generic_freeness_condition_holds v_eval_ratio_eq s t (le_of_lt ht))
    (h_analytic_at_11 t ht)

private theorem boundary_construction_satisfies_property (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (h_degree_cond : boundary_construction_properties_ideal_sheaf_smooth_resolution_3 hres noetherian_preservation_instance_exists)
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.good_hypotheses)
    (hO : T.multiplicity_bound_torsion_data_pullback_tower) (hD : T.finite_type_multiplicity_condition hV.locally_finite_type_13)
    (j : ℕ) (hj : j < T.boundary.length)
    (kernel_nonzero : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤)
    (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (v_eval_ratio_eq : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses)
    (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s
          hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary)
    (h_analytic_at_11 : ∀ t < s.length,
      ideal_sheaf_relation (s.blowup_sequence_term t) (s.composed_projection t) (s.ideal t) T.mult (s.boundary_support_union t) (s.center t))
    (hfin : ideal_sheaf_vanishing_set (s.ideal s.length) T.mult = ∅) :
    ideal_sheaf_data_compatibility_condition T j hj
      (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr main_conjunction_third_group_holds) :=
  ideal_sheaf_data_main_succ_step j hj _ s.length (extended_chain_length_ideal_sheaf_smooth_resolution hres T j hj hb s hpr main_conjunction_third_group_holds)
    ((T.boundary.get ⟨j, hj⟩).comap
      (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr main_conjunction_third_group_holds).isoZero.hom)
    (extend_chain_ideal_sheaf_data hres T j hj hb s hpr main_conjunction_third_group_holds)
    (h_degree_cond.h_boundary_prop_2 T hV j hj
      (ideal_sheaf_boundary_tower.extract_scheme_hom_from_boundary_data_alt hres noetherian_preservation_instance_exists T j hj hb s hpr main_conjunction_third_group_holds))
    (boundary_step_successor_morphism_relation hres h_degree_cond T hV hO hD j hj kernel_nonzero hb v_eval_ratio_eq s hpr main_conjunction_third_group_holds)
    rfl
    (center_zero_support_subset_boundary_support hres h_degree_cond T hV j hj hb s hpr main_conjunction_third_group_holds)
    (fun t _ => successor_center_support_subset_kernel_support hres h_degree_cond T j hj hb s hpr main_conjunction_third_group_holds t)
    (boundary_comap_center_support_is_open hres h_degree_cond T hV j hj hb s hpr main_conjunction_third_group_holds)
    (boundary_step_zero_base_case hres h_degree_cond T j hj hb s hpr main_conjunction_third_group_holds)
    (ideal_sheaf_data_successor_decomposition hres T j hj hb s hpr main_conjunction_third_group_holds)
    (boundary_terminal_support_disjoint hres second_deriv_bound T hV hO hD j hj kernel_nonzero hb v_eval_ratio_eq s hpr main_conjunction_third_group_holds hfin)
    (boundary_step_local_factorization hres second_deriv_bound h_degree_cond T hV hO hD j hj kernel_nonzero hb v_eval_ratio_eq s hpr main_conjunction_third_group_holds h_analytic_at_11)

theorem boundary_chain_existence_by_dimension
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (h_degree_cond : boundary_construction_properties_ideal_sheaf_smooth_resolution_3 hres noetherian_preservation_instance_exists)
    (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hL : tower_induction_hypothesis (fun d => d < n) L O) (j : ℕ) :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.dim ≤ n → T.multiplicity_bound_torsion_data_pullback_tower →
      T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ hj : j < T.boundary.length,
        ∃ (D : (t : ℕ) → (((build_resolution_data hres).borel_apply_strict L j T).blowup_sequence_term t).IdealSheafData)
          (b : Bool),
          (∀ t ≤ ((build_resolution_data hres).borel_apply_strict L j T).length,
              ideal_sheaf_smooth_over_field (((build_resolution_data hres).borel_apply_strict L j T).composed_projection t) (D t)) ∧
          D 0 = (T.boundary.get ⟨j, hj⟩).comap
              ((build_resolution_data hres).borel_apply_strict L j T).isoZero.hom ∧
          (∀ t < ((build_resolution_data hres).borel_apply_strict L j T).length,
              ((((build_resolution_data hres).borel_apply_strict L j T).center t).support :
                  Set ↥(((build_resolution_data hres).borel_apply_strict L j T).blowup_sequence_term t)) ⊆
                ((D t).support : Set ↥(((build_resolution_data hres).borel_apply_strict L j T).blowup_sequence_term t))) ∧
          (b = true →
            0 < ((build_resolution_data hres).borel_apply_strict L j T).length ∧
            IsOpen (⇑(D 0).subschemeι ⁻¹'
              (((((build_resolution_data hres).borel_apply_strict L j T).center 0).support :
                Set ↥(((build_resolution_data hres).borel_apply_strict L j T).blowup_sequence_term 0)))) ∧
            D 1 = (D 0).comap (((build_resolution_data hres).borel_apply_strict L j T).blowup_sequence_step 0)) ∧
          (∀ t < ((build_resolution_data hres).borel_apply_strict L j T).length, (b = true → t ≠ 0) →
              D (t + 1) =
                ideal_sheaf_data_ker_of_morphism (((build_resolution_data hres).borel_apply_strict L j T).blowup_sequence_step t)
                  (((build_resolution_data hres).borel_apply_strict L j T).center t) (D t)) ∧
          (ideal_sheaf_vanishing_set ((build_resolution_data hres).borel_apply_strict L j T).terminal_ideal T.mult ∩
              ((D ((build_resolution_data hres).borel_apply_strict L j T).length).support :
                Set ↥(((build_resolution_data hres).borel_apply_strict L j T).blowup_sequence_term
                  ((build_resolution_data hres).borel_apply_strict L j T).length)) = ∅) ∧
          (∀ t < ((build_resolution_data hres).borel_apply_strict L j T).length, (b = true → t ≠ 0) →
            ∃ J : (D t).subscheme.IdealSheafData,
              gen_generic_preservation J ∧
              (∀ x : ↥(D t).subscheme,
                  (D t).subschemeι x ∉
                      ((build_resolution_data hres).borel_apply_strict L j T).boundary_support_union_excluding j t →
                    ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                      J.comap V.ι =
                        ((((build_resolution_data hres).borel_apply_strict L j T).ideal t).comap
                          (D t).subschemeι).comap V.ι) ∧
              ideal_sheaf_relation (D t).subscheme
                ((D t).subschemeι ≫ ((build_resolution_data hres).borel_apply_strict L j T).composed_projection t) J T.mult
                (⇑(D t).subschemeι ⁻¹'
                  ((build_resolution_data hres).borel_apply_strict L j T).boundary_support_union_excluding j t)
                ((((build_resolution_data hres).borel_apply_strict L j T).center t).comap (D t).subschemeι)) := by
  intro T hV hdim hO hD hj
  have scheme_noetherian_2 : AlgebraicGeometry.IsNoetherian T.scheme :=
    ideal_sheaf_boundary_tower.scheme_is_noetherian_ideal_sheaf_boundary_tower T hV
  show ideal_sheaf_data_compatibility_condition T j hj ((build_resolution_data hres).borel_apply_strict L j T)
  rw [construction_compatibility hres L j T]
  by_cases hcs : ideal_sheaf_vanishing_set T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [ideal_sheaf_boundary_tower.boundary_empty_ideal_fallback hres noetherian_preservation_instance_exists T
      (fun S _ => L S) j hj hcs]
    exact ideal_sheaf_data_base_case j hj
      (trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary)
      (empty_chain_length_zero T.stratum_inclusion T.ideal T.mult T.boundary)
      (h_degree_cond.h_boundary_prop_2 T hV j hj
        (trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary)) hcs
  · have h_vanishing_nonempty_2 : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    rcases ideal_sheaf_boundary_tower.boundary_step_decomposition hres second_deriv_bound L j T hV hj hO hD hcs with
      ⟨htop, hpr, h_kernel_nonzero_9, heq⟩ | ⟨kernel_nonzero, hb, hpr, h_kernel_nonzero_9, heq⟩
    · have v_eval_ratio_eq : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses :=
        second_deriv_bound.multiplicity_bound_3 T hV hO hD j hj htop
      have h_dim_lt_n : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).dim < n :=
        lt_of_lt_of_le (second_deriv_bound.recursive_step_dim_drops T hV h_vanishing_nonempty_2 j hj
          (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T)) hdim
      have hfin : ideal_sheaf_vanishing_set ((L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)).ideal
          (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)).length) T.mult = ∅ := by
        have hr := hL.ideal_sheaf_construction_has_property (ideal_sheaf_boundary_tower.boundary_step_default T j hj) v_eval_ratio_eq h_dim_lt_n
        rw [tower_with_ideal_data.terminal_ideal_is_top_iff, tower_with_ideal_data.terminal_ideal_unfold] at hr
        exact hr
      rw [heq h_kernel_nonzero_9]
      exact boundary_covering_property hres second_deriv_bound h_degree_cond T hV hO hD j hj htop v_eval_ratio_eq
        (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)) hpr h_kernel_nonzero_9
        (fun t ht => hL.cert (ideal_sheaf_boundary_tower.boundary_step_default T j hj) v_eval_ratio_eq h_dim_lt_n t ht) hfin
    · have v_eval_ratio_eq : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses :=
        second_deriv_bound.ih_statement T hV hO hD j hj kernel_nonzero
      have h_dim_lt_n : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).dim < n :=
        lt_of_lt_of_le (second_deriv_bound.recursive_step_dim_drops T hV h_vanishing_nonempty_2 j hj
          (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj)) hdim
      have hfin : ideal_sheaf_vanishing_set ((L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)).ideal
          (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)).length) T.mult = ∅ := by
        have hr := hL.ideal_sheaf_construction_has_property (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj) v_eval_ratio_eq h_dim_lt_n
        rw [tower_with_ideal_data.terminal_ideal_is_top_iff, tower_with_ideal_data.terminal_ideal_unfold] at hr
        exact hr
      rw [heq h_kernel_nonzero_9]
      exact boundary_construction_satisfies_property hres second_deriv_bound h_degree_cond T hV hO hD j hj kernel_nonzero hb v_eval_ratio_eq
        (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)) hpr h_kernel_nonzero_9
        (fun t ht => hL.cert (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj) v_eval_ratio_eq h_dim_lt_n t ht) hfin

end ideal_sheaf_smooth_resolution

end
