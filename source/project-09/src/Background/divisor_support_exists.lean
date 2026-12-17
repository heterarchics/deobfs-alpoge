import Mathlib
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_comap
import Background.scheme_cech_nerve_base
import Background.diagram_morphism_tower
import Background.ideal_sheaf_local_span
import Background.flat_morphism_tower
import Background.ideal_sheaf_restriction_3
import Background.ideal_sheaf_pullback_tower
import Background.ideal_sheaf_pullback_iso
import Background.divisor_cover_construction
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.resolution_singularity_inductive
import Background.ideal_sheaf_pullback_4
import Background.ideal_sheaf_list_relation
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace divisor_existence_support

private theorem apply_congr {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g) (x : ↥A) : f x = g x := by
  subst h; rfl

private theorem support_respects_equality {A : Scheme.{u}} {M : A.IdealSheafData} {x y : ↥A} (h : x = y)
    (hx : y ∈ M.support) : x ∈ M.support := by
  subst h; exact hx

private theorem proj_zero_iso_inv_id {W : Scheme.{u}} (n : ideal_sheaf_smooth_resolution.scheme_tower W) (w : ↥W) :
    (n.proj 0) (n.isoZero.inv w) = w := by
  have h1 := apply_congr (ideal_sheaf_smooth_resolution.scheme_tower.proj_zero_2 n) (n.isoZero.inv w)
  exact h1.trans (Scheme.inv_hom_apply n.isoZero w)

private theorem top_ideal_sheaf_empty_support {A : Scheme.{u}} {M : A.IdealSheafData} (h : M = ⊤)
    (x : ↥A) : x ∉ M.support := by
  have h2 : (↑M.support : Set ↥A) = ∅ :=
    (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty M).mp h
  intro hx
  have hx' : x ∈ (↑M.support : Set ↥A) := hx
  rw [h2] at hx'
  exact hx'

private theorem disjoint_support_contradiction {X' Y W Z : Scheme.{u}} (q : X' ⟶ Y) (pr : W ⟶ Y)
    (M : W.IdealSheafData)
    (homogeneous_polynomial_nonvanishing : ∀ y : ↥W, y ∈ M.support → ∀ x : ↥X', q x ≠ pr y)
    (g : Z ⟶ W) (z : ↥Z) (x : ↥X') (hx : q x = (g ≫ pr) z)
    (hz : g z ∈ M.support) : False :=
  homogeneous_polynomial_nonvanishing (g z) hz x hx

private theorem disjoint_support_composite_contradiction {X' Y W Z Z' : Scheme.{u}} (q : X' ⟶ Y)
    (pr : W ⟶ Y) (M : W.IdealSheafData)
    (homogeneous_polynomial_nonvanishing : ∀ y : ↥W, y ∈ M.support → ∀ x : ↥X', q x ≠ pr y)
    (g : Z ⟶ Z') (h : Z' ⟶ W) (z : ↥Z) (x : ↥X') (hx : q x = (g ≫ (h ≫ pr)) z)
    (hz : h (g z) ∈ M.support) : False :=
  homogeneous_polynomial_nonvanishing (h (g z)) hz x hx

theorem existence_of_divisor_under_conditions
    (P : ℕ → Prop) (w_family : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (smooth_resolution : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j₁ : ℕ)
    (S : torsion_data.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).ideal (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).mult
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary)
    (D : covering_data_ideal_sheaf_smooth_resolution q s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hspec : boundary_step_inductive_hypothesis P j₁ (w_family j₁) smooth_resolution)
    (hV : S.good_hypotheses) (hm : 1 ≤ S.mult)
    (hO : ∀ x : S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (hP : P (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).dim)
    (hVc : (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).good_hypotheses)
    (hj : j₁ < (s.boundary s.length).length)
    (h_forall_lt_length : ((s.boundary s.length).get ⟨j₁, hj⟩).comap D.top_stratum_inclusion = ⊤)
    (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (hdim : (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).dim ≤ T.dim) :
    Nonempty (covering_data_ideal_sheaf_smooth_resolution q s'.to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.conditional_resolution_step hinv T (fun S' _ i => w_family i S') S s [] 0
        j₁).to_ideal_sheaf_data.toblowup_sequence) := by
  classical
  set boundary_point := (s.boundary s.length).get ⟨j₁, hj⟩ with hboundary_elem
  have ideal_map_stalk : s.to_ideal_sheaf_data.stratum_inclusion s.to_ideal_sheaf_data.length = s.toscheme_tower.proj s.length :=
    ideal_sheaf_smooth_resolution.scheme_tower.to_sphereLike_proj s.toscheme_tower s.length
  have homogeneous_polynomial_nonvanishing : ∀ y : ↥(s.obj s.length), y ∈ boundary_point.support →
      ∀ x'' : ↥X', q x'' ≠ (s.toscheme_tower.proj s.length) y := by
    intro y hy x'' hxy
    have hpb := D.covering_data_terminal_pullback
    have hcomm : (s.to_ideal_sheaf_data.stratum_inclusion s.to_ideal_sheaf_data.length) y = q x'' :=
      (apply_congr ideal_map_stalk y).trans hxy.symm
    obtain ⟨w, hw1, -⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y x'' hcomm
    have h3 := apply_congr hpb.isoPullback_inv_fst w
    have h1 : D.top_stratum_inclusion (hpb.isoPullback.inv w) = y := h3.trans hw1
    have h4 : (hpb.isoPullback.inv w) ∈ (boundary_point.comap D.top_stratum_inclusion).support :=
      Scheme.IdealSheafData.comap_support_iff.mpr (support_respects_equality h1 hy)
    exact top_ideal_sheaf_empty_support h_forall_lt_length _ h4
  have hb : (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).boundary = s.boundary s.length := by
    rw [ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.extend_scheme_boundary_eq]
    simp
  have hj' : j₁ < (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).boundary.length := by
    rw [hb]; exact hj
  have exists_index_x : (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).boundary.get ⟨j₁, hj'⟩ = boundary_point := by
    rw [hboundary_elem]
    have hgen : ∀ (L L' : List (s.obj s.length).IdealSheafData), L = L' →
        ∀ (h1 : j₁ < L.length) (h2 : j₁ < L'.length), L.get ⟨j₁, h1⟩ = L'.get ⟨j₁, h2⟩ := by
      rintro L L' rfl h1 h2
      rfl
    exact hgen _ _ hb hj' hj
  have psi_maps_into_b := ideal_sheaf_smooth_resolution.stratification_lift_construction.blowup_result_has_property h_nonzero_points_sum S hV hm hO s hft [] 0 hVc
  have h_intro_var2 := ideal_sheaf_smooth_resolution.stratification_lift_construction.blowup_result_satisfies_condition h_nonzero_points_sum S hV hm hO s hft [] 0 hVc
  obtain ⟨derivation_structure_standard_etale_charts, tower_function_growth_tower_construction, -, hD0, center_eq_comap_3, h_discriminant_bound_2, h_growth_condition, -, -⟩ :=
    hspec.shape (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.extend_scheme_def S s hft [] 0) hVc hP psi_maps_into_b h_intro_var2 hj'
  have class_induction : ∀ r : ℕ,
      r ≤ (w_family j₁ (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).length →
      ∀ z : ↥((w_family j₁ (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).blowup_sequence_term r),
        z ∈ (derivation_structure_standard_etale_charts r).support →
        ((w_family j₁ (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).stratum_inclusion r) z
          ∈ boundary_point.support := by
    intro r
    induction r with
    | zero =>
      intro _ z hz
      rw [hD0, exists_index_x] at hz
      exact support_respects_equality (apply_congr (ideal_sheaf_smooth_resolution.blowup_sequence.tower_iso_zero_at_zero _) z)
        (Scheme.IdealSheafData.comap_support_iff.mp hz)
    | succ r ih =>
      intro hr z hz
      have h_lt_floor : r < (w_family j₁ (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).length := hr
      have hmem : ((w_family j₁ (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).blowup_sequence_step r) z
          ∈ (derivation_structure_standard_etale_charts r).support := by
        by_cases hc : tower_function_growth_tower_construction = true ∧ r = 0
        · obtain ⟨hb1, hb2⟩ := hc
          subst hb2
          obtain ⟨-, -, hD1⟩ := h_discriminant_bound_2 hb1
          have hz' : z ∈ (derivation_structure_standard_etale_charts 1).support := hz
          rw [hD1] at hz'
          exact Scheme.IdealSheafData.comap_support_iff.mp hz'
        · rw [h_growth_condition r h_lt_floor hc] at hz
          exact ideal_sheaf_smooth_resolution.transform_support_subset_preimage _ _ _ hz
      have hnext := ih (le_of_lt h_lt_floor) _ hmem
      exact support_respects_equality (apply_congr (ideal_sheaf_smooth_resolution.blowup_sequence.cosimplicial_object_succ_zeroth_map _ r) z) hnext
  have commute_bound : ∀ nn : ideal_sheaf_smooth_resolution.scheme_tower (s.obj s.length),
      nn = ideal_sheaf_smooth_resolution.scheme_tower.to_diagram
        (w_family j₁ (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).toblowup_sequence →
      ∀ (r : ℕ) (z : ↥(nn.obj r)), z ∈ (nn.center r).support → r < nn.length →
        (nn.proj r) z ∈ boundary_point.support := by
    rintro nn rfl r z hz hr
    have hr' : r < (w_family j₁ (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).length := hr
    have hz2 : z ∈ ((w_family j₁ (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).center r).support :=
      hz
    have hmem := class_induction r (le_of_lt hr') z (center_eq_comap_3 r hr' hz2)
    exact support_respects_equality (apply_congr (ideal_sheaf_smooth_resolution.scheme_tower.shift_proj_eq_original_proj
      (w_family j₁ (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).toblowup_sequence r) z) hmem
  have c : ideal_sheaf_smooth_resolution.covering_data_ideal_sheaf_smooth_resolution q s'.to_sphereLike s.to_sphereLike := by
    rw [← ideal_sheaf_smooth_resolution.deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain s,
        ← ideal_sheaf_smooth_resolution.deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain s']
    exact D
  have hcd : ∀ (tt : ideal_sheaf_smooth_resolution.deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ S.stratum_inclusion)
      (s.ideal s.length) S.mult (s.boundary s.length)),
      (s.build_combined_tower tt hinv).to_sphereLike = (s.toscheme_tower.build_combined_tower tt.toscheme_tower).to_sphereLike := fun tt =>
    congrArg ideal_sheaf_smooth_resolution.scheme_tower.to_sphereLike
      ((ideal_sheaf_smooth_resolution.deformation_data_ideal_sheaf_smooth_resolution.combined_tower_tower_list_eq s tt hinv).trans rfl)
  have main : ∀ (tt : ideal_sheaf_smooth_resolution.deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ S.stratum_inclusion)
        (s.ideal s.length) S.mult (s.boundary s.length)),
      tt.toscheme_tower = ideal_sheaf_smooth_resolution.scheme_tower.to_diagram
        (w_family j₁ (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).toblowup_sequence →
      Nonempty (ideal_sheaf_smooth_resolution.covering_data_ideal_sheaf_smooth_resolution q s'.to_ideal_sheaf_data.toblowup_sequence
        (s.build_combined_tower tt hinv).to_ideal_sheaf_data.toblowup_sequence) := by
    intro tt h_norm_sq_nonneg
    have derivation_valuation_transfer_from_hypotheses := commute_bound tt.toscheme_tower h_norm_sq_nonneg
    rw [ideal_sheaf_smooth_resolution.deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain s',
        ideal_sheaf_smooth_resolution.deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain (s.build_combined_tower tt hinv), hcd tt]
    refine ideal_sheaf_smooth_resolution.covering_data_ideal_sheaf_smooth_resolution.shifted_cover_morphism_exists q s'.toscheme_tower s.toscheme_tower
      tt.toscheme_tower c ?_
    intro i hi1 norm_inv_two_i_complex_le_one z hz x'' hx
    rcases eq_or_lt_of_le hi1 with he | hlt
    · subst he
      rw [ideal_sheaf_smooth_resolution.scheme_tower.center_of_append_at_length] at hz
      rw [ideal_sheaf_smooth_resolution.scheme_tower.proj_of_append_le_length _ _ (le_refl _)] at hx
      have coordinate_satisfies_H := Scheme.IdealSheafData.comap_support_iff.mp hz
      have hz2 := Scheme.IdealSheafData.comap_support_iff.mp coordinate_satisfies_H
      have hy := derivation_valuation_transfer_from_hypotheses 0 _ hz2 (by omega)
      exact disjoint_support_contradiction q (s.toscheme_tower.proj s.length) boundary_point homogeneous_polynomial_nonvanishing _ z x'' hx
        (support_respects_equality (proj_zero_iso_inv_id _ _).symm hy)
    · rw [ideal_sheaf_smooth_resolution.scheme_tower.center_of_append_above_length _ _ hlt] at hz
      rw [ideal_sheaf_smooth_resolution.scheme_tower.proj_of_append_gt_length _ _ hlt] at hx
      have coordinate_satisfies_H := Scheme.IdealSheafData.comap_support_iff.mp hz
      have hy := derivation_valuation_transfer_from_hypotheses (i - s.toscheme_tower.length) _ coordinate_satisfies_H (by omega)
      exact disjoint_support_composite_contradiction q (s.toscheme_tower.proj s.length) boundary_point homogeneous_polynomial_nonvanishing _
        (tt.toscheme_tower.proj (i - s.toscheme_tower.length)) z x'' hx hy
  obtain ⟨main_conjunction_third_group_holds, heq, -⟩ := ideal_sheaf_smooth_resolution.stratification_lift_construction.recursive_step_with_extension h_nonzero_points_sum hinv T P w_family smooth_resolution j₁ hspec
      (fun S' _ i => w_family i S') (fun _ _ _ => rfl) S hV hm hO s [] 0 hft hdim hP hVc
      (by simpa using hj) (fun formal_derivative_coefficientwise rep_zero_witness => ideal_sheaf_smooth_resolution.boundary_resolution_invariance.boundary_take_zero_disjoint S s formal_derivative_coefficientwise rep_zero_witness)
  rw [heq]
  exact main _ (ideal_sheaf_smooth_resolution.scheme_tower.tower_object_underlying_eq _ _ _ _ _ _)

def choose_divisor
    (P : ℕ → Prop) (w_family : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (smooth_resolution : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j₁ : ℕ)
    (S : torsion_data.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).ideal (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).mult
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary)
    (D : covering_data_ideal_sheaf_smooth_resolution q s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hspec : boundary_step_inductive_hypothesis P j₁ (w_family j₁) smooth_resolution)
    (hV : S.good_hypotheses) (hm : 1 ≤ S.mult)
    (hO : ∀ x : S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (hP : P (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).dim)
    (hVc : (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).good_hypotheses)
    (hj : j₁ < (s.boundary s.length).length)
    (h_forall_lt_length : ((s.boundary s.length).get ⟨j₁, hj⟩).comap D.top_stratum_inclusion = ⊤)
    (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (hdim : (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).dim ≤ T.dim) :
    covering_data_ideal_sheaf_smooth_resolution q s'.to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.conditional_resolution_step hinv T (fun S' _ i => w_family i S') S s [] 0
        j₁).to_ideal_sheaf_data.toblowup_sequence :=
  (existence_of_divisor_under_conditions P w_family smooth_resolution j₁ S q s s' D hft h_nonzero_points_sum hspec hV hm hO hP hVc hj h_forall_lt_length
    hinv T hdim).some

end divisor_existence_support

end ideal_sheaf_smooth_resolution

end
