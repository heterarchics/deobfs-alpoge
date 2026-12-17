import Mathlib
import Background.pushforward_ideal_filtration
import Background.saturation_ideal_localization
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.scheme_tower_limits
import Background.ideal_sheaf_covering_2
import Background.closed_immersion_pullback
import Background.scheme_cover_splicing
import Background.ideal_sheaf_decomposition
import Background.monomial_ideal_ordering
import Background.ideal_sheaf_local_span
import Background.ideal_sheaf_list_equiv
import Background.ideal_sheaf_pullback_tower
import Background.ideal_sheaf_tower_3
import Background.ideal_sheaf_pullback_iso
import Background.divisor_cover_construction
import Background.filtration_boundary_separation
import Background.ideal_sheaf_support_3
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.thomassen_char_ideal_support
import Background.resolution_singularity_inductive
import Background.ideal_sheaf_pullback_4
import Background.smooth_map_between_strata
import Background.tower_morphism_descent
import Background.ideal_sheaf_congruence
import Background.ideal_sheaf_construction
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace ideal_sheaf_smooth_resolution

def fiber_preservation_property (P : ℕ → Prop) : Prop :=
  ∀ (R : torsion_data.{u}) (L : Type u) [Field L] [CharZero L] (f : R.base →+* L),
    R.good_hypotheses → P R.dim →
    (∀ x : ↥R.scheme, ideal_sheaf_order R.ideal x ≤ (R.mult : ℕ∞)) →
    (∀ hft : AlgebraicGeometry.LocallyOfFiniteType R.stratum_inclusion, R.finite_type_multiplicity_condition hft) →
      (R.base_change_along_field_ext L f).good_hypotheses ∧
      P (R.base_change_along_field_ext L f).dim ∧
      (∀ x : ↥(R.base_change_along_field_ext L f).scheme,
        ideal_sheaf_order (R.base_change_along_field_ext L f).ideal x ≤ (R.mult : ℕ∞)) ∧
      (∀ hft : AlgebraicGeometry.LocallyOfFiniteType (R.base_change_along_field_ext L f).stratum_inclusion,
        (R.base_change_along_field_ext L f).finite_type_multiplicity_condition hft)

theorem torsion_data.fiber_boundary_length_preserved (S : torsion_data.{u}) (L : Type u) [Field L]
    (f : S.base →+* L) :
    (S.base_change_along_field_ext L f).boundary.length = S.boundary.length := by
  have h : (S.base_change_along_field_ext L f).boundary.length
      = (List.map (fun D => D.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f)))
          S.boundary).length :=
    congrArg List.length (S.base_change_boundary_eq L f)
  rw [h]
  simp

namespace boundary_compatibility_filtration

private theorem boundary_index_bound_boundary_compatibility_filtration (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary) (j : ℕ)
    (hj : j < S.boundary.length) :
    j < (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length := by
  have h : (s.boundary s.length).length = S.boundary.length + s.length :=
    s.boundary_length_formula s.length le_rfl
  have h2 : (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length
      = S.boundary.length + s.length := by
    simp [h]
  rw [h2]
  omega

private theorem empty_length_morphism_nonempty {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : blowup_sequence X') (s : blowup_sequence X) (ht : t.length = 0) (hs : s.length = 0) :
    Nonempty (morphism_of_tower_data g t s) :=
  ⟨{ comp := fun i hi =>
        eqToHom (congrArg t.blowup_sequence_term (show i = 0 by omega)) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
          eqToHom (congrArg s.blowup_sequence_term (show (0 : ℕ) = i by omega))
     comp_zero := by simp
     pullback := fun i hi => absurd hi (by omega)
     length_eq := by rw [ht, hs]
     center_eq := fun i hi => absurd hi (by omega) }⟩

private theorem compatible_boundary_length_eq
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (t : deformation_data_ideal_sheaf_smooth_resolution p' I' m' E')
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence) :
    t.length = s.length := by
  have h := D.length_eq
  rwa [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq] at h

private def compatible_boundary_component_morphism
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (t : deformation_data_ideal_sheaf_smooth_resolution p' I' m' E')
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (i : ℕ) (hi : i ≤ t.length) : t.obj i ⟶ s.obj i :=
  D.comp i (t.length_le_underlying hi)

private theorem flat_comap_zero_iso_compat
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (t : deformation_data_ideal_sheaf_smooth_resolution p' I' m' E')
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h0 : 0 ≤ t.length) :
    compatible_boundary_component_morphism s t D 0 h0 ≫ s.isoZero.hom = t.isoZero.hom ≫ g :=
  D.comp_zero

private theorem comap_eq_of_index_eq_boundary_compatibility_filtration {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (H : X.IdealSheafData) (a b : ℕ) (hab : a = b)
    (hh : s.obj a = s.obj b) :
    (divisor_cover_construction.iterate_ideal_sheaf_along_sequence s H b).comap (eqToHom hh) = divisor_cover_construction.iterate_ideal_sheaf_along_sequence s H a := by
  subst hab
  simp

private theorem flat_comap_filtration_step
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat g)
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (t : deformation_data_ideal_sheaf_smooth_resolution p' I' m' E')
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h_family_bound : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (aeval_cone_gen_resultant : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (H : X.IdealSheafData) :
    ∀ (i : ℕ) (hi : i ≤ t.length),
      divisor_cover_construction.iterate_ideal_sheaf_along_sequence t (H.comap g) i
        = (divisor_cover_construction.iterate_ideal_sheaf_along_sequence s H i).comap (compatible_boundary_component_morphism s t D i hi) := by
  have := homogeneous_lift_valuation_coefficient_matrix_encoding
  have hlen := compatible_boundary_length_eq s t D
  intro i
  induction i with
  | zero =>
    intro hi
    rw [divisor_cover_construction.iterate_ideal_sheaf_zero, divisor_cover_construction.iterate_ideal_sheaf_zero,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      flat_comap_zero_iso_compat s t D hi]
  | succ i ih =>
    intro hi
    have hlt : i < t.length := hi
    have hle : i ≤ t.length := le_of_lt hlt
    have := h_family_bound (i + 1) (by omega)
    have := aeval_cone_gen_resultant (i + 1) (by omega)
    have h_flat_8 : AlgebraicGeometry.Flat (compatible_boundary_component_morphism s t D i hle) :=
      D.tower_morphism_components_flat i (t.length_le_underlying hle)
    have := h_flat_8
    have hsq : IsPullback (compatible_boundary_component_morphism s t D (i + 1) hi) (t.map i) (s.map i)
        (compatible_boundary_component_morphism s t D i hle) := by
      have h := D.pullback i (t.length_lt_underlying hlt)
      have key : ∀ (a : t.obj (i + 1) ⟶ t.obj i) (b : s.obj (i + 1) ⟶ s.obj i),
          a = t.map i → b = s.map i →
          IsPullback (compatible_boundary_component_morphism s t D (i + 1) hi) a b (compatible_boundary_component_morphism s t D i hle) →
          IsPullback (compatible_boundary_component_morphism s t D (i + 1) hi) (t.map i) (s.map i) (compatible_boundary_component_morphism s t D i hle) := by
        rintro a b rfl rfl hh
        exact hh
      exact key _ _ (deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_map_eq t i)
        (deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_map_eq s i) h
    have hc : t.center i = (s.center i).comap (compatible_boundary_component_morphism s t D i hle) := by
      have h := D.center_eq i (t.length_lt_underlying hlt)
      have key : ∀ (a : (t.obj i).IdealSheafData) (b : (s.obj i).IdealSheafData),
          a = t.center i → b = s.center i →
          a = b.comap (compatible_boundary_component_morphism s t D i hle) →
          t.center i = (s.center i).comap (compatible_boundary_component_morphism s t D i hle) := by
        rintro a b rfl rfl hh
        exact hh
      exact key _ _ (deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq t i)
        (deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq s i) h
    have key := blowup_comap_flat_pullback_noetherian (s.map i)
      (compatible_boundary_component_morphism s t D i hle) (t.map i) (compatible_boundary_component_morphism s t D (i + 1) hi) hsq (s.center i)
      (divisor_cover_construction.iterate_ideal_sheaf_along_sequence s H i) (s.blowup_map i (by omega))
    rw [divisor_cover_construction.iterate_ideal_sheaf_succ, divisor_cover_construction.iterate_ideal_sheaf_succ, key, ih hle, hc]

private theorem flat_comap_top_filtration
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat g)
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (t : deformation_data_ideal_sheaf_smooth_resolution p' I' m' E')
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h_family_bound : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (aeval_cone_gen_resultant : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (H : X.IdealSheafData)
    (top : t.obj t.length ⟶ s.obj s.length)
    (htop : top = compatible_boundary_component_morphism s t D t.length le_rfl
      ≫ eqToHom (congrArg s.obj (compatible_boundary_length_eq s t D))) :
    divisor_cover_construction.final_ideal_sheaf_data t (H.comap g)
      = (divisor_cover_construction.final_ideal_sheaf_data s H).comap top := by
  have h1 := flat_comap_filtration_step homogeneous_lift_valuation_coefficient_matrix_encoding s t D h_family_bound aeval_cone_gen_resultant H t.length le_rfl
  rw [divisor_cover_construction.final_ideal_sheaf_data_unfold, divisor_cover_construction.final_ideal_sheaf_data_unfold, htop,
    Scheme.IdealSheafData.comap_comp,
    comap_eq_of_index_eq_boundary_compatibility_filtration s H t.length s.length (compatible_boundary_length_eq s t D)
      (congrArg s.obj (compatible_boundary_length_eq s t D))]
  exact h1

private theorem nonempty_comap_extended_filtration
    (hderiv : derivative_comap_commutes.{u}) (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T T' : torsion_data.{u}) (wronskian_vanishing_membership : P T.dim) (p_dim : P T'.dim)
    (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (h_dim_eq_sd : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))]
    (hV' : (S.base_change_along_field_ext L f).good_hypotheses)
    (h_comap_bound : ∀ x : ↥(S.base_change_along_field_ext L f).scheme,
      ideal_sheaf_order (S.base_change_along_field_ext L f).ideal x ≤ ((S.base_change_along_field_ext L f).mult : ℕ∞))
    (dim_bound_2 : (S.base_change_along_field_ext L f).dim ≤ T'.dim)
    (hbc : fiber_preservation_property.{u} P)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (t : deformation_data_ideal_sheaf_smooth_resolution (S.base_change_along_field_ext L f).stratum_inclusion (S.base_change_along_field_ext L f).ideal
      (S.base_change_along_field_ext L f).mult (S.base_change_along_field_ext L f).boundary)
    (locally_finite_type_9 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (h_locally_finite_type_8 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (S.base_change_along_field_ext L f).stratum_inclusion))
    (D : morphism_of_tower_data (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))
      t.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (extra : List (s.obj s.length).IdealSheafData)
    (extra' : List (t.obj t.length).IdealSheafData)
    (extra_eq_map : extra' = extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.top_stratum_inclusion)
    (keep j : ℕ)
    (hVc : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).good_hypotheses)
    (h_extend_scheme_2 : (atlas_tower_lift_construction.extend_scheme_def (S.base_change_along_field_ext L f) t h_locally_finite_type_8
      (stratification_lift_construction.comap_ideal_data_list S L f s t D extra) keep).good_hypotheses)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData (stratification_lift_construction.comap_ideal_data_list S L f s t D extra)
      ((t.boundary t.length).drop keep)).length)
    (hsep : ∀ derivation_structure_standard_etale_charts ∈ (s.boundary s.length).take keep,
      ideal_sheaf_vanishing_set (s.ideal s.length) S.mult ∩ (derivation_structure_standard_etale_charts.support : Set ↥(s.obj s.length)) = ∅)
    (h_separation_bound : ∀ derivation_structure_standard_etale_charts ∈ (t.boundary t.length).take keep,
      ideal_sheaf_vanishing_set (t.ideal t.length) (S.base_change_along_field_ext L f).mult ∩
        (derivation_structure_standard_etale_charts.support : Set ↥(t.obj t.length)) = ∅) :
    Nonempty (morphism_of_tower_data (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))
      (divisor_cover_construction.conditional_resolution_step hinv T' (fun S' _ i => A i S') (S.base_change_along_field_ext L f) t extra'
        keep j).to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.conditional_resolution_step hinv T (fun S' _ i => A i S') S s extra keep
        j).to_ideal_sheaf_data.toblowup_sequence) := by
  subst extra_eq_map
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have hdim := h_nonzero_points_sum.blowup_dim_bounded hV s locally_finite_type_9 extra keep h_dim_eq_sd
  have h_endomorphism_preserves_filtration := h_nonzero_points_sum.blowup_dim_bounded hV' t h_locally_finite_type_8 (stratification_lift_construction.comap_ideal_data_list S L f s t D extra) keep dim_bound_2
  have hP := hmono _ _ hdim wronskian_vanishing_membership
  have hP2 := hmono _ _ h_endomorphism_preserves_filtration p_dim
  have h_forall_scheme : ∀ x : ↥(atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).scheme,
      ideal_sheaf_order (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).ideal x
        ≤ ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).mult : ℕ∞) :=
    (torsion_data.multiplicity_bound_iff _).mp
      (stratification_lift_construction.blowup_result_has_property h_nonzero_points_sum S hV hm hO s locally_finite_type_9 extra keep hVc)
  have quotient_map_ne_bot : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
      (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion,
      (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).finite_type_multiplicity_condition hft :=
    fun _ => stratification_lift_construction.blowup_result_satisfies_condition h_nonzero_points_sum S hV hm hO s locally_finite_type_9 extra keep hVc
  obtain ⟨h_decomp_component, hPb, h_witness_58, h_param_power_bound⟩ :=
    hbc (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep) L f hVc hP h_forall_scheme quotient_map_ne_bot
  exact stratification_lift_construction.existence_of_compatible_stratification_lift S L f s t D hderiv h_nonzero_points_sum hinv P A B j
    (hspec j) T T' extra keep locally_finite_type_9 h_locally_finite_type_8 hV hm hO
    (boundary_resolution_invariance.locally_noetherian_in_tower h_nonzero_points_sum S hV s) hV' h_comap_bound
    (boundary_resolution_invariance.locally_noetherian_in_tower h_nonzero_points_sum (S.base_change_along_field_ext L f) hV' t) hdim hP hVc hj hsep
    h_endomorphism_preserves_filtration hP2 h_extend_scheme_2 hj' h_separation_bound h_decomp_component hPb h_witness_58 h_param_power_bound

private theorem nonempty_comap_boundary_filtration
    (hderiv : derivative_comap_commutes.{u}) (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T T' : torsion_data.{u}) (wronskian_vanishing_membership : P T.dim) (p_dim : P T'.dim)
    (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (h_dim_eq_sd : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))]
    (hV' : (S.base_change_along_field_ext L f).good_hypotheses)
    (h_comap_bound : ∀ x : ↥(S.base_change_along_field_ext L f).scheme,
      ideal_sheaf_order (S.base_change_along_field_ext L f).ideal x ≤ ((S.base_change_along_field_ext L f).mult : ℕ∞))
    (dim_bound_2 : (S.base_change_along_field_ext L f).dim ≤ T'.dim)
    (hbc : fiber_preservation_property.{u} P) :
    ∀ j : ℕ, j ≤ S.boundary.length →
      Nonempty (morphism_of_tower_data (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))
        (divisor_cover_construction.recursive_boundary_sequence hinv T' (fun S' _ i => A i S')
          (S.base_change_along_field_ext L f) j).to_ideal_sheaf_data.toblowup_sequence
        (divisor_cover_construction.recursive_boundary_sequence hinv T (fun S' _ i => A i S') S
          j).to_ideal_sheaf_data.toblowup_sequence) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [atlas_tower_lift_construction.iterate_zero_eq, atlas_tower_lift_construction.iterate_zero_eq]
    exact empty_length_morphism_nonempty _ _ _
      (trivial_tower_complement_length_zero _ _ _ _) (trivial_tower_complement_length_zero _ _ _ _)
  | succ j ih =>
    intro hj
    obtain ⟨D⟩ := ih (by omega)
    rw [atlas_tower_lift_construction.iterate_succ_eq, atlas_tower_lift_construction.iterate_succ_eq]
    have locally_finite_type_9 := stratification_ideal_multiplicity.locally_of_finite_type_2 h_nonzero_points_sum S hV
      (divisor_cover_construction.recursive_boundary_sequence hinv T (fun S' _ i => A i S') S j) _ le_rfl
    have h_locally_finite_type_8 := stratification_ideal_multiplicity.locally_of_finite_type_2 h_nonzero_points_sum (S.base_change_along_field_ext L f) hV'
      (divisor_cover_construction.recursive_boundary_sequence hinv T' (fun S' _ i => A i S') (S.base_change_along_field_ext L f) j) _ le_rfl
    exact nonempty_comap_extended_filtration hderiv h_nonzero_points_sum hinv P hmono A B hspec T T' wronskian_vanishing_membership p_dim S
      hV hO h_dim_eq_sd L f hV' h_comap_bound dim_bound_2 hbc _ _ locally_finite_type_9 h_locally_finite_type_8 D [] [] rfl 0 j
      (boundary_resolution_invariance.holds_boundary_resolution_invariance h_nonzero_points_sum S hV _ locally_finite_type_9)
      (boundary_resolution_invariance.holds_boundary_resolution_invariance h_nonzero_points_sum (S.base_change_along_field_ext L f) hV' _ h_locally_finite_type_8)
      (boundary_index_bound_boundary_compatibility_filtration S _ j (by omega))
      (boundary_index_bound_boundary_compatibility_filtration (S.base_change_along_field_ext L f) _ j
        (by rw [torsion_data.fiber_boundary_length_preserved]; omega))
      (boundary_resolution_invariance.boundary_take_zero_disjoint S _) (boundary_resolution_invariance.boundary_take_zero_disjoint (S.base_change_along_field_ext L f) _)

private theorem comap_with_ideal_sheaf_data
    (hderiv : derivative_comap_commutes.{u}) (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T T' : torsion_data.{u}) (wronskian_vanishing_membership : P T.dim) (p_dim : P T'.dim)
    (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (h_dim_eq_sd : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))]
    (hV' : (S.base_change_along_field_ext L f).good_hypotheses)
    (h_comap_bound : ∀ x : ↥(S.base_change_along_field_ext L f).scheme,
      ideal_sheaf_order (S.base_change_along_field_ext L f).ideal x ≤ ((S.base_change_along_field_ext L f).mult : ℕ∞))
    (dim_bound_2 : (S.base_change_along_field_ext L f).dim ≤ T'.dim)
    (hbc : fiber_preservation_property.{u} P)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion],
      ideal_sheaf_local_covering_condition S.base S.stratum_inclusion S.ideal S.mult H)
    (tale_covering_cond_4 : tale_covering_condition S.stratum_inclusion [H])
    (h_apply_4 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (S.base_change_along_field_ext L f).stratum_inclusion],
      ideal_sheaf_local_covering_condition (S.base_change_along_field_ext L f).base (S.base_change_along_field_ext L f).stratum_inclusion
        (S.base_change_along_field_ext L f).ideal (S.base_change_along_field_ext L f).mult
        (H.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))))
    (tale_covering_cond_5 : tale_covering_condition (S.base_change_along_field_ext L f).stratum_inclusion
      [H.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))])
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (t : deformation_data_ideal_sheaf_smooth_resolution (S.base_change_along_field_ext L f).stratum_inclusion (S.base_change_along_field_ext L f).ideal
      (S.base_change_along_field_ext L f).mult (S.base_change_along_field_ext L f).boundary)
    (D : morphism_of_tower_data (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))
      t.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (hsep : ∀ derivation_structure_standard_etale_charts ∈ (s.boundary s.length).take S.boundary.length,
      ideal_sheaf_vanishing_set (s.ideal s.length) S.mult ∩ (derivation_structure_standard_etale_charts.support : Set ↥(s.obj s.length)) = ∅)
    (h_separation_bound : ∀ derivation_structure_standard_etale_charts ∈ (t.boundary t.length).take S.boundary.length,
      ideal_sheaf_vanishing_set (t.ideal t.length) (S.base_change_along_field_ext L f).mult ∩
        (derivation_structure_standard_etale_charts.support : Set ↥(t.obj t.length)) = ∅) :
    morphism_respects_complexes (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))
      (divisor_cover_construction.conditional_resolution_step hinv T' (fun S' _ i => A i S') (S.base_change_along_field_ext L f) t
        [divisor_cover_construction.final_ideal_sheaf_data t
          (H.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f)))]
        S.boundary.length 0).to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.conditional_resolution_step hinv T (fun S' _ i => A i S') S s
        [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length 0).to_ideal_sheaf_data.toblowup_sequence := by
  have := hV.locally_finite_type_13
  have := hV'.locally_finite_type_13
  have hlen : (S.base_change_along_field_ext L f).boundary.length = S.boundary.length :=
    torsion_data.fiber_boundary_length_preserved S L f
  have locally_finite_type_9 := stratification_ideal_multiplicity.locally_of_finite_type_2 h_nonzero_points_sum S hV s _ le_rfl
  have h_locally_finite_type_8 := stratification_ideal_multiplicity.locally_of_finite_type_2 h_nonzero_points_sum (S.base_change_along_field_ext L f) hV' t _
    le_rfl
  have h_family_bound := boundary_resolution_invariance.locally_noetherian_in_tower h_nonzero_points_sum S hV s
  have aeval_cone_gen_resultant := boundary_resolution_invariance.locally_noetherian_in_tower h_nonzero_points_sum (S.base_change_along_field_ext L f) hV' t
  have htop : stratification_lift_construction.terminal_morphism_of_compatible_pair S L f s t D
      = compatible_boundary_component_morphism s t D t.length le_rfl
        ≫ eqToHom (congrArg s.obj (compatible_boundary_length_eq s t D)) :=
    D.terminal_morphism_unfold
  have hE : (divisor_cover_construction.final_ideal_sheaf_data s H).comap (stratification_lift_construction.terminal_morphism_of_compatible_pair S L f s t D)
      = divisor_cover_construction.final_ideal_sheaf_data t
        (H.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))) :=
    (flat_comap_top_filtration
      ‹AlgebraicGeometry.Flat (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))›
      s t D h_family_bound aeval_cone_gen_resultant H (stratification_lift_construction.terminal_morphism_of_compatible_pair S L f s t D) htop).symm
  have h_comap_ideal_2 : stratification_lift_construction.comap_ideal_data_list S L f s t D [divisor_cover_construction.final_ideal_sheaf_data s H]
      = [divisor_cover_construction.final_ideal_sheaf_data t
          (H.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f)))] := by
    show [(divisor_cover_construction.final_ideal_sheaf_data s H).comap (stratification_lift_construction.terminal_morphism_of_compatible_pair S L f s t D)] = _
    rw [hE]
  have h_covering_condition_4 : tale_covering_condition (s.proj s.length ≫ S.stratum_inclusion)
      ([divisor_cover_construction.final_ideal_sheaf_data s H] ++ (s.boundary s.length).drop S.boundary.length) := by
    rw [divisor_cover_construction.final_ideal_sheaf_data_unfold]
    exact boundary_chain_vanishing_ideal_membership h_nonzero_points_sum S hV hO H hH s
      (stratification_ideal_multiplicity.first_projection_preserves_property S s H tale_covering_cond_4) s.length le_rfl
  have tale_covering_cond_3 : tale_covering_condition (t.proj t.length ≫ (S.base_change_along_field_ext L f).stratum_inclusion)
      (stratification_lift_construction.comap_ideal_data_list S L f s t D [divisor_cover_construction.final_ideal_sheaf_data s H] ++
        (t.boundary t.length).drop S.boundary.length) := by
    rw [h_comap_ideal_2, divisor_cover_construction.final_ideal_sheaf_data_unfold, ← hlen]
    exact boundary_chain_vanishing_ideal_membership h_nonzero_points_sum (S.base_change_along_field_ext L f) hV' h_comap_bound
      (H.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))) h_apply_4 t
      (stratification_ideal_multiplicity.first_projection_preserves_property (S.base_change_along_field_ext L f) t
        (H.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))) tale_covering_cond_5) t.length le_rfl
  have h_validity_preserved_2 := stratification_ideal_multiplicity.validity_preserved_under_construction h_nonzero_points_sum S hV s locally_finite_type_9
    [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length h_covering_condition_4
  have h_validity_preserved := stratification_ideal_multiplicity.validity_preserved_under_construction h_nonzero_points_sum (S.base_change_along_field_ext L f) hV' t h_locally_finite_type_8
    (stratification_lift_construction.comap_ideal_data_list S L f s t D [divisor_cover_construction.final_ideal_sheaf_data s H]) S.boundary.length tale_covering_cond_3
  obtain ⟨D2⟩ := nonempty_comap_extended_filtration hderiv h_nonzero_points_sum hinv P hmono A B hspec T T' wronskian_vanishing_membership
    p_dim S hV hO h_dim_eq_sd L f hV' h_comap_bound dim_bound_2 hbc s t locally_finite_type_9 h_locally_finite_type_8 D [divisor_cover_construction.final_ideal_sheaf_data s H]
    [divisor_cover_construction.final_ideal_sheaf_data t
      (H.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f)))]
    h_comap_ideal_2.symm S.boundary.length 0 h_validity_preserved_2 h_validity_preserved (by simp) (by simp [stratification_lift_construction.comap_ideal_data_list]) hsep h_separation_bound
  exact D2.tower_morphism_implies

theorem comap_full_ideal_sheaf_construction
    (hderiv : derivative_comap_commutes.{u}) (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T T' : torsion_data.{u}) (wronskian_vanishing_membership : P T.dim) (p_dim : P T'.dim)
    (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (h_dim_eq_sd : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))]
    (hV' : (S.base_change_along_field_ext L f).good_hypotheses)
    (h_comap_bound : ∀ x : ↥(S.base_change_along_field_ext L f).scheme,
      ideal_sheaf_order (S.base_change_along_field_ext L f).ideal x ≤ ((S.base_change_along_field_ext L f).mult : ℕ∞))
    (dim_formula : (S.base_change_along_field_ext L f).dim ≤ T'.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion],
      ideal_sheaf_local_covering_condition S.base S.stratum_inclusion S.ideal S.mult H)
    (tale_covering_cond_4 : tale_covering_condition S.stratum_inclusion [H])
    (h_apply_4 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (S.base_change_along_field_ext L f).stratum_inclusion],
      ideal_sheaf_local_covering_condition (S.base_change_along_field_ext L f).base (S.base_change_along_field_ext L f).stratum_inclusion
        (S.base_change_along_field_ext L f).ideal (S.base_change_along_field_ext L f).mult
        (H.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))))
    (tale_covering_cond_5 : tale_covering_condition (S.base_change_along_field_ext L f).stratum_inclusion
      [H.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))])
    (hbc : fiber_preservation_property.{u} P) :
    morphism_respects_complexes (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T' (fun S' _ i => A i S') (S.base_change_along_field_ext L f)
        (H.comap (pullback.fst S.stratum_inclusion
          (spec_map_of_field_hom S.base L f)))).to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S' _ i => A i S') S H).to_ideal_sheaf_data.toblowup_sequence := by
  have hlen : (S.base_change_along_field_ext L f).boundary.length = S.boundary.length :=
    torsion_data.fiber_boundary_length_preserved S L f
  obtain ⟨D⟩ := nonempty_comap_boundary_filtration hderiv h_nonzero_points_sum hinv P hmono A B hspec T T'
    wronskian_vanishing_membership p_dim S hV hO h_dim_eq_sd L f hV' h_comap_bound dim_formula hbc S.boundary.length le_rfl
  have h_boundary_seq := boundary_resolution_invariance.boundary_sequence_satisfaction h_nonzero_points_sum hinv P hmono A B hspec T wronskian_vanishing_membership
    S hV hO h_dim_eq_sd H tale_covering_cond_4 S.boundary.length le_rfl
  have h_seq_satisfaction := boundary_resolution_invariance.boundary_sequence_satisfaction h_nonzero_points_sum hinv P hmono A B hspec T'
    p_dim (S.base_change_along_field_ext L f) hV' h_comap_bound dim_formula
    (H.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))) tale_covering_cond_5
    (S.base_change_along_field_ext L f).boundary.length le_rfl
  rw [hlen] at h_seq_satisfaction
  rw [atlas_tower_lift_construction.full_construction_eq, atlas_tower_lift_construction.full_construction_eq, hlen]
  exact comap_with_ideal_sheaf_data hderiv h_nonzero_points_sum hinv P hmono A B hspec T T' wronskian_vanishing_membership p_dim S hV
    hO h_dim_eq_sd L f hV' h_comap_bound dim_formula hbc H hH tale_covering_cond_4 h_apply_4 tale_covering_cond_5
    (divisor_cover_construction.recursive_boundary_sequence hinv T (fun S' _ i => A i S') S S.boundary.length)
    (divisor_cover_construction.recursive_boundary_sequence hinv T' (fun S' _ i => A i S') (S.base_change_along_field_ext L f)
      S.boundary.length)
    D (boundary_resolution_invariance.boundary_take_n_disjoint_support S _ S.boundary.length h_boundary_seq.1)
    (boundary_resolution_invariance.boundary_take_n_disjoint_support (S.base_change_along_field_ext L f) _ S.boundary.length h_seq_satisfaction.1)

end boundary_compatibility_filtration

end ideal_sheaf_smooth_resolution

end
