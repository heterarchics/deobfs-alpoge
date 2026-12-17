import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.difference_ideal_sheaf
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.stalk_ideal_transform
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_power_iteration
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_restriction_3
import Background.ideal_sheaf_pullback_tower
import Background.divisor_cover_construction
import Background.filtration_boundary_separation
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.resolution_singularity_inductive
import Background.ideal_sheaf_congruence
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace stratification_ideal_multiplicity

private theorem thomassen_seminvariance_support_characterization (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) :
    ideal_sheaf_vanishing_set A m = ((iterate_ideal_sheaf_op k p A m).support : Set ↥P) := by
  have hlt : m - 1 < m := by omega
  have hd := support_truncation_shift k p A (r := m - 1) (m := m) hlt
  rw [show m - (m - 1) = 1 from by omega] at hd
  ext x
  rw [← hd]
  exact ideal_sheaf_vanishing_one_iff_support _ x

private theorem restriction_equals_comap_inclusion {X : Scheme.{u}} (D : X.IdealSheafData) (V : X.Opens) :
    ideal_sheaf_data_restrict D V = D.comap V.ι := rfl

private theorem support_inclusion_in_stratification_boundary {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (H : X.IdealSheafData) (i : ℕ)
    (x : ↥(s.obj i))
    (hx : x ∈ ((divisor_cover_construction.iterate_ideal_sheaf_along_sequence s H i).support : Set ↥(s.obj i))) :
    x ∈ ((s.toscheme_tower.image_indices i H).support : Set ↥(s.obj i)) := by
  have he := eval_eq_tower_map s H i
  rw [← he]
  exact hx

private theorem smooth_support_subset (k : Type u) [Field k]
    [CharZero k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (A H : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hH : ideal_sheaf_local_covering_condition k p A μ H) :
    ideal_sheaf_vanishing_set A μ ⊆ (H.support : Set ↥P) := by
  intro x hx
  obtain ⟨U, _, hxU, p_j_eq_two_false⟩ := hH x
  rcases p_j_eq_two_false with ⟨hdisj, _⟩ | ⟨_, _, _, hypothesis_name, term_gxhnad⟩
  · exact absurd hxU (Set.disjoint_left.1 hdisj hx)
  · have unitary_inverse_product : x ∈ ((iterate_ideal_sheaf_op k p A μ).support : Set ↥P) := by
      rw [← thomassen_seminvariance_support_characterization k p A μ hμ]
      exact hx
    have hbase : (U.ι).base (⟨x, hxU⟩ : ↥U) = x := rfl
    have h1 : (⟨x, hxU⟩ : ↥U) ∈ ((iterate_ideal_sheaf_op k p A μ).comap U.ι).support := by
      refine AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff.2 ?_
      rw [hbase]
      exact unitary_inverse_product
    have hle : (H.comap U.ι) ≤ ((iterate_ideal_sheaf_op k p A μ).comap U.ι) := by
      rw [← restriction_equals_comap_inclusion, ← restriction_equals_comap_inclusion, hypothesis_name]
      exact term_gxhnad
    have h2 : (⟨x, hxU⟩ : ↥U) ∈ (H.comap U.ι).support :=
      Scheme.IdealSheafData.support_antitone hle h1
    have h3 := AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff.1 h2
    rw [hbase] at h3
    exact h3

private theorem smooth_comap_ideal_empty {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (n : ℕ) (left_kernel_of_one_minus_eps : ideal_sheaf_vanishing_set J n = ∅) :
    ideal_sheaf_vanishing_set (J.comap e.hom) n = ∅ := by
  rw [vanishing_locus_comap e J n, left_kernel_of_one_minus_eps, Set.preimage_empty]

private theorem char_ideal_empty_of_comap_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (n : ℕ) (left_kernel_of_one_minus_eps : ideal_sheaf_vanishing_set (J.comap e.hom) n = ∅) :
    ideal_sheaf_vanishing_set J n = ∅ := by
  rw [vanishing_locus_comap e J n] at left_kernel_of_one_minus_eps
  have hsurj : ∀ y : ↥Y, ∃ x : ↥X, e.hom x = y := by
    intro y
    refine ⟨e.inv y, ?_⟩
    simp
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨x, hx⟩ := hsurj y
  have hmem : x ∈ (⇑e.hom ⁻¹' ideal_sheaf_vanishing_set J n) := by
    simp only [Set.mem_preimage, hx]
    exact hy
  rw [left_kernel_of_one_minus_eps] at hmem
  exact hmem

private theorem char_ideal_empty_merge {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (t : deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : ideal_sheaf_data_compat_class.{u}) (n : ℕ)
    (ht : ∀ i : ℕ, i = t.length → ideal_sheaf_vanishing_set (t.ideal i) n = ∅)
    (hs : t.length = 0 → ∀ i : ℕ, i = s.length → ideal_sheaf_vanishing_set (s.ideal i) n = ∅) :
    ideal_sheaf_vanishing_set ((s.build_combined_tower t hinv).ideal (s.build_combined_tower t hinv).length) n = ∅ := by
  have key : ∀ i : ℕ, i = s.length + t.length →
      ideal_sheaf_vanishing_set ((s.build_combined_tower t hinv).ideal i) n = ∅ := by
    rintro i rfl
    rw [deformation_data_ideal_sheaf_smooth_resolution.combined_tower_ideal_eq]
    rcases Nat.eq_zero_or_pos t.length with hz | hpos
    · have hle : s.length + t.length ≤ s.length := by omega
      have hobj : (s.tow_closure_append_def t).obj (s.length + t.length) = s.obj (s.length + t.length) :=
        deformation_data_ideal_sheaf_smooth_resolution.tow_closure_append_obj_le_length s t hle
      rw [deformation_data_ideal_sheaf_smooth_resolution.pushout_ideal_within_source_length s t hle]
      exact smooth_comap_ideal_empty (eqToIso hobj) _ _                 (hs hz _ (by omega))
    · have hgt : s.length < s.length + t.length := by omega
      have hobj : (s.tow_closure_append_def t).obj (s.length + t.length)
          = t.obj (s.length + t.length - s.length) :=
        deformation_data_ideal_sheaf_smooth_resolution.tow_closure_append_obj_gt_length s t hgt
      rw [deformation_data_ideal_sheaf_smooth_resolution.pushout_ideal_beyond_source_length s t hgt]
      exact smooth_comap_ideal_empty (eqToIso hobj) _ _                 (ht _ (by omega))
  exact key _ (deformation_data_ideal_sheaf_smooth_resolution.concat_length_eq s t hinv)

private theorem char_ideal_empty_main_step (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (P : ℕ → Prop)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (S : torsion_data.{u}) (h_surj_8 : S.good_hypotheses) (h_mem_filter_2 : 1 ≤ S.mult)
    (comap_witness : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.stratum_inclusion))
    (Hc : (s.obj s.length).IdealSheafData)
    (h_continuous_on : @ideal_sheaf_local_covering_condition S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.stratum_inclusion) hft (s.ideal s.length) S.mult Hc)
    (keep : ℕ)
    (hVc : (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).good_hypotheses)
    (h_tau_witness : P (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).dim)
    (hN : ∀ i ≤ (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
          (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).toscheme_tower.length,
        AlgebraicGeometry.IsLocallyNoetherian
          ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
            (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).toscheme_tower.obj i)) :
    ∀ i : ℕ, i = (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep)).length →
      ideal_sheaf_vanishing_set ((A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep)).ideal i)
        (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).mult = ∅ := by
  rintro i rfl
  have := hft
  have := aeval_homogeneous_scaling_span_integrality_transcendence
  have : CharZero S.base := h_surj_8.charZero
  have psi_maps_into_b : (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).multiplicity_bound_torsion_data_pullback_tower :=
    stratification_lift_construction.blowup_result_has_property h_nonzero_points_sum S h_surj_8 h_mem_filter_2 comap_witness s hft [Hc] keep hVc
  have h_intro_var2 : (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).finite_type_multiplicity_condition hVc.locally_finite_type_13 :=
    stratification_lift_construction.blowup_result_satisfies_condition h_nonzero_points_sum S h_surj_8 h_mem_filter_2 comap_witness s hft [Hc] keep hVc
  have hj : 0 < (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).boundary.length := by
    rw [atlas_tower_lift_construction.extend_scheme_boundary_eq]
    simp
  obtain ⟨derivation_structure_standard_etale_charts, bv, _, implication_chain, _, nonarch_absval_prop, denom_clearing, zeta_derivation, _⟩ :=
    (hspec 0).shape (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep) hVc h_tau_witness psi_maps_into_b h_intro_var2 hj
  have terminal_lift_top : @ideal_sheaf_local_covering_condition S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.stratum_inclusion) hft (stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction S s hft) (factorial_times_lcm S.mult) Hc :=
    transfer_ideal_property_stratification_ideal_multiplicity h_nonzero_points_sum S.base (s.proj s.length ≫ S.stratum_inclusion)
      (s.ideal s.length) S.mult h_mem_filter_2 (stratification_lift_construction.ideal_bound_preserved_along_sequence h_nonzero_points_sum S h_surj_8 comap_witness s) Hc h_continuous_on
  have coefficient_growth_bound : @ideal_sheaf_local_covering_condition (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).base _
      (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).scheme
      (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).stratum_inclusion hVc.locally_finite_type_13
      (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).ideal
      (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).mult Hc := by
    rw [atlas_tower_lift_construction.extend_scheme_mult_eq]
    exact @ideal_sheaf_data_congruence S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.stratum_inclusion)
      (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).stratum_inclusion hft hVc.locally_finite_type_13
      (stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction S s hft) (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).ideal Hc Hc
      (factorial_times_lcm S.mult)
      (atlas_tower_lift_construction.extend_scheme_base_eq S s hft [Hc] keep).symm
      (stratification_lift_construction.blowup_ideal_eq_target S s hft [Hc] keep).symm rfl terminal_lift_top
  have h_add_order_eq_2 : ∀ x : ↥(atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).scheme,
      ideal_sheaf_order (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).ideal x
        ≤ (((atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).mult : ℕ) : ℕ∞) :=
    (torsion_data.multiplicity_bound_iff _).1 psi_maps_into_b
  have : CharZero (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).base := hVc.charZero
  have locally_finite := locally_of_finite_type_2 h_nonzero_points_sum (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep)
    hVc (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep)))
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
      (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).length (le_refl _)
  have smooth_extend_scheme := smooth_4 h_nonzero_points_sum (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep)
    hVc (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep)))
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
      (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).length (le_refl _)
  have h_sheaf_step := boundary_chain_ideal_sheaf_data_step h_nonzero_points_sum
    (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep) hVc h_add_order_eq_2 Hc coefficient_growth_bound
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep)))
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
      (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).length (le_refl _)
  have union_subset_2 := @smooth_support_subset
    (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).base _ _ _
    ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).proj
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
          (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).length ≫
      (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).stratum_inclusion) smooth_extend_scheme locally_finite
    ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).ideal
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
        (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).length)
    (divisor_cover_construction.iterate_ideal_sheaf_along_sequence
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))) Hc
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
        (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).length)
    (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).mult hVc.one_le_mult h_sheaf_step
  have h0 : derivation_structure_standard_etale_charts 0 = Hc.comap (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
      (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).toscheme_tower.isoZero.hom := by
    rw [implication_chain]
    rfl
  have reduce_polynomial_identity_to_S : ∀ tt : ℕ, tt < (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
        (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).toscheme_tower.length →
      derivation_structure_standard_etale_charts (tt + 1) = ideal_sheaf_data_ker_of_morphism
                                                  ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
                                                    (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).toscheme_tower.map tt)
                                                  ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
                                                    (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).toscheme_tower.center tt) (derivation_structure_standard_etale_charts tt) ∨
        derivation_structure_standard_etale_charts (tt + 1) = (derivation_structure_standard_etale_charts tt).comap
          ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
            (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).toscheme_tower.map tt) := by
    intro tt h_norm_sq_nonneg
    by_cases hb : bv = true ∧ tt = 0
    · obtain ⟨hb1, hb2⟩ := hb
      subst hb2
      exact Or.inr (nonarch_absval_prop hb1).2.2
    · exact Or.inl (denom_clearing tt h_norm_sq_nonneg hb)
  have support_subset_noetherian_2 := scheme_tower.support_subset_noetherian
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
      (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).toscheme_tower hN Hc derivation_structure_standard_etale_charts h0 reduce_polynomial_identity_to_S
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
      (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep))).length (le_refl _)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx2 := support_inclusion_in_stratification_boundary _ _ _ _ (union_subset_2 hx)
  have hmem : x ∈ ideal_sheaf_vanishing_set (tower_with_ideal_data.terminal_ideal
        (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep)))
        (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep).mult ∩
      (((derivation_structure_standard_etale_charts (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep)).length).support) :
        Set ↥((A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep)).blowup_sequence_term
          (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [Hc] keep)).length)) :=
    ⟨hx, support_subset_noetherian_2 hx2⟩
  rw [zeta_derivation] at hmem
  exact hmem

theorem char_ideal_empty_top_level (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (h : blowup_boundary_convergence.valid_induction_hypothesis P T) :
    ideal_sheaf_vanishing_set
        ((atlas_tower_lift_construction.pullback_state T h.valid hinv (blowup_boundary_convergence.constant_family_selector A T)).ideal
          (atlas_tower_lift_construction.pullback_state T h.valid hinv (blowup_boundary_convergence.constant_family_selector A T)).length)
        (atlas_tower_lift_construction.multiplicity_index T) = ∅ := by
  obtain ⟨hft, hVc, h_tau_witness, main_conjunction_third_group_holds, heq, hcs⟩ := main_existence_finite_type_tower h_nonzero_points_sum hinv P hmono A B hspec T h
  have h_good_hypotheses_5 : (atlas_tower_lift_construction.atlas_chart_object T h.valid).good_hypotheses := restricted_stratum_nonempty h_nonzero_points_sum P T h
  have multiplicity_bound_5 := ideal_multiplicity_bound_stratification_ideal_multiplicity h_nonzero_points_sum P T h
  have alg_geom_smooth : AlgebraicGeometry.Smooth
      ((boundary_chain_full_length T h.valid hinv A).proj (boundary_chain_full_length T h.valid hinv A).length ≫
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion) :=
    smooth_4 h_nonzero_points_sum (atlas_tower_lift_construction.atlas_chart_object T h.valid) h_good_hypotheses_5
      (boundary_chain_full_length T h.valid hinv A) (boundary_chain_full_length T h.valid hinv A).length (le_refl _)
  have h_good_seq_props : @ideal_sheaf_local_covering_condition (atlas_tower_lift_construction.atlas_chart_object T h.valid).base _
      ((boundary_chain_full_length T h.valid hinv A).obj (boundary_chain_full_length T h.valid hinv A).length)
      ((boundary_chain_full_length T h.valid hinv A).proj (boundary_chain_full_length T h.valid hinv A).length ≫
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion) hft
      ((boundary_chain_full_length T h.valid hinv A).ideal (boundary_chain_full_length T h.valid hinv A).length)
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult
      (divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)) :=
    boundary_chain_ideal_sheaf_data_step h_nonzero_points_sum (atlas_tower_lift_construction.atlas_chart_object T h.valid) h_good_hypotheses_5 multiplicity_bound_5
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid) (regularity_from_valid_data h_nonzero_points_sum P T h)
      (boundary_chain_full_length T h.valid hinv A) (boundary_chain_full_length T h.valid hinv A).length (le_refl _)
  have is_open_n : ∀ i ≤ (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
        (A 0 (finite_type_extension T h.valid hinv A hft))).toscheme_tower.length,
      AlgebraicGeometry.IsLocallyNoetherian
        ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
          (A 0 (finite_type_extension T h.valid hinv A hft))).toscheme_tower.obj i) := by
    intro i hi
    exact locally_noetherian_after_construction h_nonzero_points_sum (atlas_tower_lift_construction.atlas_chart_object T h.valid) h_good_hypotheses_5
      (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length hVc
      (A 0 (finite_type_extension T h.valid hinv A hft)) i hi
  have ideal_restriction_norm_bound := char_ideal_empty_main_step h_nonzero_points_sum P A B hspec
    (atlas_tower_lift_construction.atlas_chart_object T h.valid) h_good_hypotheses_5 h_good_hypotheses_5.one_le_mult multiplicity_bound_5
    (boundary_chain_full_length T h.valid hinv A) hft alg_geom_smooth
    (divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)) h_good_seq_props
    (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length hVc h_tau_witness is_open_n
  rw [heq, ← atlas_tower_lift_construction.pullback_mult_simp T h.valid]
  refine char_ideal_empty_merge (boundary_chain_full_length T h.valid hinv A)
    (extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid) (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
      (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds) hinv
    (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult ?_ ?_
  · rintro i rfl
    refine Eq.trans (hcs (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence.length
      (le_refl _)) ?_
    rw [← atlas_tower_lift_construction.extend_scheme_mult_eq (atlas_tower_lift_construction.atlas_chart_object T h.valid)
      (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length]
    exact ideal_restriction_norm_bound _ rfl
  · intro hz i hi
    subst hi
    refine char_ideal_empty_of_comap_iso
      (scheme_tower.to_diagram (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).isoZero
      _ _ ?_
    refine Eq.trans (hcs 0 (Nat.zero_le _)) ?_
    rw [← atlas_tower_lift_construction.extend_scheme_mult_eq (atlas_tower_lift_construction.atlas_chart_object T h.valid)
      (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length]
    exact ideal_restriction_norm_bound 0 hz.symm

private theorem comap_preserves_non_top {X Y : Scheme.{u}} (f : Y ⟶ X)
    (hf : ∀ x : ↥X, ∃ y : ↥Y, f.base y = x) (J : X.IdealSheafData) (left_kernel_of_one_minus_eps : J ≠ ⊤) :
    J.comap f ≠ ⊤ := by
  intro htop
  refine left_kernel_of_one_minus_eps ((Scheme.IdealSheafData.eq_top_iff_support_empty J).2 ?_)
  have h0 : ((J.comap f).support : Set ↥Y) = ∅ :=
    (Scheme.IdealSheafData.eq_top_iff_support_empty (J.comap f)).1 htop
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, hy⟩ := hf x
  have h1 : (1 : ℕ∞) ≤ ideal_sheaf_order J (f.base y) := by
    rw [hy]
    exact (multiplicity_pos_iff_support J x).2 hx
  have h2 : y ∈ ((J.comap f).support : Set ↥Y) :=
    (multiplicity_pos_iff_support (J.comap f) y).1
      (le_trans h1 (comap_ideal_sheaf_stalk_le f J y))
  rw [h0] at h2
  exact (Set.mem_empty_iff_false y).1 h2

private theorem eq_to_hom_surjective_on_points {X Y : Scheme.{u}} (h : X = Y) (x : ↥Y) :
    ∃ y : ↥X, (CategoryTheory.eqToHom h).base y = x := by
  subst h
  refine ⟨x, ?_⟩
  simp

private theorem iso_inv_surjective_on_points {X Y : Scheme.{u}} (e : X ≅ Y) (x : ↥X) :
    ∃ y : ↥Y, e.inv.base y = x := by
  refine ⟨e.hom.base x, ?_⟩
  exact congrArg (fun f : X ⟶ X => f.base x) e.hom_inv_id

private theorem cons_list_positive_length {α : Type*} {L : List α} {a : α} {M : List α}
    (h : L = a :: M) : 0 < L.length := by
  subst h
  exact Nat.succ_pos _

private theorem merge_preserves_non_top_centers {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (t : deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : ideal_sheaf_data_compat_class.{u})
    (hs : ∀ i < s.length, s.center i ≠ ⊤)
    (ht : ∀ i < t.length, t.center i ≠ ⊤) :
    ∀ i < (s.build_combined_tower t hinv).length, (s.build_combined_tower t hinv).center i ≠ ⊤ := by
  intro i hi
  rw [deformation_data_ideal_sheaf_smooth_resolution.concat_length_eq] at hi
  rw [deformation_data_ideal_sheaf_smooth_resolution.combined_tower_tower_list_eq]
  rcases lt_trichotomy i s.length with hlt | hmid | hgt
  · rw [deformation_data_ideal_sheaf_smooth_resolution.pushout_center_below_source_length s t hlt]
    exact comap_preserves_non_top _ (eq_to_hom_surjective_on_points _) _ (hs i hlt)
  · subst hmid
    rw [deformation_data_ideal_sheaf_smooth_resolution.pushout_center_at_source_length s t]
    refine comap_preserves_non_top _ (eq_to_hom_surjective_on_points _) _ ?_
    refine comap_preserves_non_top _ (iso_inv_surjective_on_points _) _ ?_
    exact ht 0 (by omega)
  · rw [deformation_data_ideal_sheaf_smooth_resolution.pushout_center_beyond_source_length s t hgt]
    exact comap_preserves_non_top _ (eq_to_hom_surjective_on_points _) _ (ht _ (by omega))

theorem centers_non_top_top_level (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (h : blowup_boundary_convergence.valid_induction_hypothesis P T) :
    ∀ i < (atlas_tower_lift_construction.pullback_state T h.valid hinv (blowup_boundary_convergence.constant_family_selector A T)).length,
      (atlas_tower_lift_construction.pullback_state T h.valid hinv (blowup_boundary_convergence.constant_family_selector A T)).center i
        ≠ ⊤ := by
  obtain ⟨hft, hVc, hP, main_conjunction_third_group_holds, heq, _⟩ :=
    main_existence_finite_type_tower h_nonzero_points_sum hinv P hmono A B hspec T h
  have hV : (atlas_tower_lift_construction.atlas_chart_object T h.valid).good_hypotheses := restricted_stratum_nonempty h_nonzero_points_sum P T h
  have hO := ideal_multiplicity_bound_stratification_ideal_multiplicity h_nonzero_points_sum P T h
  have psi_maps_into_b : (finite_type_extension T h.valid hinv A hft).multiplicity_bound_torsion_data_pullback_tower :=
    stratification_lift_construction.blowup_result_has_property h_nonzero_points_sum (atlas_tower_lift_construction.atlas_chart_object T h.valid) hV
      hV.one_le_mult hO (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length hVc
  have h_intro_var2 : (finite_type_extension T h.valid hinv A hft).finite_type_multiplicity_condition hVc.locally_finite_type_13 :=
    stratification_lift_construction.blowup_result_satisfies_condition h_nonzero_points_sum (atlas_tower_lift_construction.atlas_chart_object T h.valid) hV
      hV.one_le_mult hO (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length hVc
  have hb : (finite_type_extension T h.valid hinv A hft).boundary =
      divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
          (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid) ::
        ((boundary_chain_full_length T h.valid hinv A).boundary
          (boundary_chain_full_length T h.valid hinv A).length).drop
            (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length :=
    atlas_tower_lift_construction.extend_scheme_boundary_eq (atlas_tower_lift_construction.atlas_chart_object T h.valid)
      (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : 0 < (finite_type_extension T h.valid hinv A hft).boundary.length :=
    cons_list_positive_length hb
  have derivation_valuation_transfer_from_hypotheses := (hspec 0).center_nonempty (finite_type_extension T h.valid hinv A hft) hVc hP psi_maps_into_b h_intro_var2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have second_deriv_bound := boundary_sequence_satisfaction h_nonzero_points_sum hinv P hmono A B hspec T h
    (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length (le_refl _)
  rw [heq]
  refine merge_preserves_non_top_centers _ _ _ (And.left (And.right second_deriv_bound)) ?_
  intro i hi htop
  have hi' : i < (A 0 (finite_type_extension T h.valid hinv A hft)).length := hi
  exact (derivation_valuation_transfer_from_hypotheses i hi').ne_empty
    ((Scheme.IdealSheafData.eq_top_iff_support_empty _).1 htop)

end stratification_ideal_multiplicity

end ideal_sheaf_smooth_resolution

end
