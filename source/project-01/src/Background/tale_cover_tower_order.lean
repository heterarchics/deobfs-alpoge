import Mathlib
import Background.noetherian_preservation
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_power_iteration
import Background.closed_immersion_pullback
import Background.krull_dim_local_bound
import Background.ideal_sheaf_pullback_iso
import Background.etale_ideal_chain_extension
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace tower_ordering_congruence

private theorem tower_eq_of_heq_data {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : X.IdealSheafData} {m₁ m₂ : ℕ}
    {E₁ E₂ : List X.IdealSheafData} (s₁ : tower_with_ideal_data p I₁ m₁ E₁)
    (s₂ : tower_with_ideal_data p I₂ m₂ E₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hE : E₁ = E₂)
    (h : HEq s₁ s₂) : s₁.toblowup_sequence = s₂.toblowup_sequence := by
  subst hI
  subst hm
  subst hE
  rw [eq_of_heq h]

theorem comap_subscheme_morphism_congruence {A B C : Scheme.{u}} (e : A ⟶ B) (J : B.IdealSheafData)
    (f g : B ⟶ C) (h : J.subschemeι ≫ f = J.subschemeι ≫ g) :
    (J.comap e).subschemeι ≫ (e ≫ f) = (J.comap e).subschemeι ≫ (e ≫ g) := by
  have : IsClosedImmersion (Limits.pullback.fst e J.subschemeι) := inferInstance
  have existence_of_differentiable_determinant_function : J.comap e = Scheme.Hom.ker (Limits.pullback.fst e J.subschemeι) := rfl
  have hc := Limits.pullback.condition (f := e) (g := J.subschemeι)
  have key : Limits.pullback.fst e J.subschemeι ≫ (e ≫ f)
      = Limits.pullback.fst e J.subschemeι ≫ (e ≫ g) := by
    calc Limits.pullback.fst e J.subschemeι ≫ (e ≫ f)
        = (Limits.pullback.fst e J.subschemeι ≫ e) ≫ f := by rw [Category.assoc]
      _ = (Limits.pullback.snd e J.subschemeι ≫ J.subschemeι) ≫ f := by rw [hc]
      _ = Limits.pullback.snd e J.subschemeι ≫ (J.subschemeι ≫ f) := by rw [Category.assoc]
      _ = Limits.pullback.snd e J.subschemeι ≫ (J.subschemeι ≫ g) := by rw [h]
      _ = (Limits.pullback.snd e J.subschemeι ≫ J.subschemeι) ≫ g := by rw [Category.assoc]
      _ = (Limits.pullback.fst e J.subschemeι ≫ e) ≫ g := by rw [hc]
      _ = Limits.pullback.fst e J.subschemeι ≫ (e ≫ g) := by rw [Category.assoc]
  rw [existence_of_differentiable_determinant_function, ← closed_immersion_ker_iso_composed_with_f (Limits.pullback.fst e J.subschemeι), Category.assoc,
    Category.assoc, key]

theorem ideal_le_center_of_support_subset (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u}) (T : torsion_data.{u}) (s : T.ultrafilter_limit_homomorphism)
    (i : ℕ) (hi : i < s.length) (J : (s.blowup_sequence_term i).IdealSheafData)
    (left_kernel_of_one_minus_eps : (((s.center i).support : Set ↥(s.blowup_sequence_term i))) ⊆ ((J.support : Set ↥(s.blowup_sequence_term i)))) :
    J ≤ s.center i :=
  opaque_X_property_from_group_data.smooth_resolution_prop T.base (s.blowup_sequence_term i) (s.stratum_inclusion i ≫ T.stratum_inclusion) (s.center i)
    (s.boundary_chart_smooth_morphism i hi) J left_kernel_of_one_minus_eps

theorem tale_cover_preserves_ordering
    (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u})
    (P : ℕ → Prop) (h_anti_mono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : boundary_step_inductive_hypothesis P 0 A B)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion, T.finite_type_multiplicity_condition hft)
    (hlen : 0 < T.boundary.length)
    (V : Scheme.{u}) (q : V ⟶ Spec (CommRingCat.of T.base)) (ψ : V ⟶ T.scheme)
    (hψ : AlgebraicGeometry.Etale ψ) (hq : AlgebraicGeometry.QuasiCompact q)
    (hcomp : ψ ≫ T.stratum_inclusion = q)
    (hcov : ideal_sheaf_vanishing_set T.ideal T.mult ⊆ Set.range ψ.base) :
    (T.pullback_structure V q ψ).good_hypotheses ∧
      morphism_respects_complexes ψ (A (T.pullback_structure V q ψ)).toblowup_sequence (A T).toblowup_sequence := by
  have := hV.charZero
  have hft : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion := hV.locally_finite_type_13
  have : AlgebraicGeometry.QuasiCompact T.stratum_inclusion := hV.quasi_compact_hyp
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := hV.smooth
  have : AlgebraicGeometry.Etale ψ := hψ
  have : AlgebraicGeometry.QuasiCompact q := hq
  have : AlgebraicGeometry.Smooth ψ := inferInstance
  have := hV.noetherian_scheme_from_condition
  have : AlgebraicGeometry.IsLocallyNoetherian T.scheme := inferInstance
  have auxiliary_inequality_main_result : (T.pullback_structure V q ψ).good_hypotheses := opaque_X_property_from_group_data.ih_2 T hV V q ψ hcomp
  have locally_finite_type_2 : AlgebraicGeometry.LocallyOfFiniteType q := auxiliary_inequality_main_result.locally_finite_type_13
  have product_in_graded_ideal : T.multiplicity_bound_torsion_data_pullback_tower := (T.multiplicity_bound_iff).2 hO
  have hP' : P (T.pullback_structure V q ψ).dim := by
    refine h_anti_mono _ _ ?_ hP
    exact opaque_X_property_from_group_data.etale_dim_le_of_finite_dim V T.scheme ψ hV.scheme_krull_dim_lt_top
  have h_comap_bound : (T.pullback_structure V q ψ).multiplicity_bound_torsion_data_pullback_tower := by
    rw [torsion_data.multiplicity_bound_iff]
    intro x
    exact le_of_eq_of_le (smooth_comap_ideal_sheaf_stalk_eq T.base T.stratum_inclusion ψ T.ideal x) (hO _)
  have h_intro_var2 : ideal_sheaf_power_condition T.base T.stratum_inclusion T.ideal T.mult := hD hft
  have h_remainder_25 : ideal_sheaf_power_condition T.base q (T.ideal.comap ψ) T.mult :=
    opaque_X_property_from_group_data.multiplicity_comap_smooth_smooth_ideal_main_results T hV V q ψ hcomp h_intro_var2
  have hD' : ∀ h_lft : AlgebraicGeometry.LocallyOfFiniteType (T.pullback_structure V q ψ).stratum_inclusion,
      (T.pullback_structure V q ψ).finite_type_multiplicity_condition h_lft := fun _ => h_remainder_25
  have hj' : 0 < (T.pullback_structure V q ψ).boundary.length := by
    simpa [torsion_data.pullback_boundary] using hlen
  have pullback_pos_def_instance : stratification_lift ψ (A (T.pullback_structure V q ψ)).toblowup_sequence (A T).toblowup_sequence :=
    hspec.boundary_step_smooth_base_change T hV hP product_in_graded_ideal (hD _) hlen V q ψ hcomp auxiliary_inequality_main_result hP' h_comap_bound (hD' _) hj'
  refine ⟨auxiliary_inequality_main_result, opaque_X_property_from_group_data.tower_morphism_implies V T.scheme ψ _ _ pullback_pos_def_instance ?_ ?_⟩
  · intro i hi
    exact hspec.center_nonempty T hV hP product_in_graded_ideal (hD _) hlen i hi
  · intro i hi x hx
    exact hcov (opaque_X_property_from_group_data.ideal_membership_from_center_support T hV (A T) i hi x hx)

theorem boundary_head_replacement_ordering
    (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u})
    (P : ℕ → Prop) (h_anti_mono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : boundary_step_inductive_hypothesis P 0 A B)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion, T.finite_type_multiplicity_condition hft)
    (h_one_le_mul : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion],
      ideal_sheaf_convergence_condition T.base T.stratum_inclusion T.ideal T.mult)
    (N : List T.scheme.IdealSheafData) (H₁ H₂ : T.scheme.IdealSheafData)
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : T.boundary = H₁ :: N)
    (hV₂ : (T.set_boundary (H₂ :: N)).good_hypotheses)
    (hH₁ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion],
      ideal_sheaf_local_covering_condition T.base T.stratum_inclusion T.ideal T.mult H₁)
    (hH₂ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion],
      ideal_sheaf_local_covering_condition T.base T.stratum_inclusion T.ideal T.mult H₂) :
    (A T).toblowup_sequence.filtration_isomorphic (A (T.set_boundary (H₂ :: N))).toblowup_sequence := by
  have := hV.charZero
  have hft : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion := hV.locally_finite_type_13
  have : AlgebraicGeometry.QuasiCompact T.stratum_inclusion := hV.quasi_compact_hyp
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := hV.smooth
  have h_covering_cond_5 : tale_covering_condition T.stratum_inclusion (H₁ :: N) := by
    rw [← homogeneous_poly_eval_bound_galois_valuation_analytic_structure]; exact hV.tale_covering_3
  have h_covering_7 : tale_covering_condition T.stratum_inclusion (H₂ :: N) := hV₂.tale_covering_3
  obtain ⟨V, ψ₁, ψ₂, hψ₁, hψ₂, hqc, locally_finite_type_2, h_psi_bound_4, submodule_prop, h_extra_42, hidl, h_height_def_2, hNN, hmax⟩ :=
    opaque_X_property_from_group_data.localization_existence T.base T.scheme T.stratum_inclusion T.ideal T.mult hV.one_le_mult h_one_le_mul hO
      N H₁ H₂ h_covering_cond_5 h_covering_7 hH₁ hH₂
  have : AlgebraicGeometry.Etale ψ₁ := hψ₁
  have : AlgebraicGeometry.Etale ψ₂ := hψ₂
  have : AlgebraicGeometry.QuasiCompact (ψ₁ ≫ T.stratum_inclusion) := hqc
  have h_stratum_eq : ψ₂ ≫ (T.set_boundary (H₂ :: N)).stratum_inclusion = ψ₁ ≫ T.stratum_inclusion := h_psi_bound_4.symm
  obtain ⟨h_pair, h_result_24⟩ :=
    tale_cover_preserves_ordering opaque_X_property_from_group_data P h_anti_mono A B hspec T hV hP hO hD
      (by simp [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]) V (ψ₁ ≫ T.stratum_inclusion) ψ₁ hψ₁ hqc rfl submodule_prop
  obtain ⟨h_pair_5, h_obtained_15⟩ :=
    tale_cover_preserves_ordering opaque_X_property_from_group_data P h_anti_mono A B hspec (T.set_boundary (H₂ :: N)) hV₂
      (by rw [torsion_data.extend_dim_eq]; exact hP) (fun x => hO x) (fun h2 => hD h2)
      (by simp [torsion_data.extend_boundary_eq])
      V (ψ₁ ≫ T.stratum_inclusion) ψ₂ hψ₂ hqc h_stratum_eq h_extra_42
  have : AlgebraicGeometry.Smooth (ψ₁ ≫ T.stratum_inclusion) := h_pair.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType (ψ₁ ≫ T.stratum_inclusion) := locally_finite_type_2
  have map_comap_boundary : List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₂) (H₂ :: N) := by
    rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
    simp only [List.map_cons]
    rw [h_height_def_2, hNN]
  have h_indep_family : T.pullback_structure V (ψ₁ ≫ T.stratum_inclusion) ψ₁
      = (T.set_boundary (H₂ :: N)).pullback_structure V (ψ₁ ≫ T.stratum_inclusion) ψ₂ := by
    show torsion_data.mk T.base V (ψ₁ ≫ T.stratum_inclusion) (T.ideal.comap ψ₁) T.mult
        (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary)
      = torsion_data.mk T.base V (ψ₁ ≫ T.stratum_inclusion) (T.ideal.comap ψ₂) T.mult
        (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₂) (H₂ :: N))
    rw [hidl, map_comap_boundary]
  have h_integrality_3 : (A (T.pullback_structure V (ψ₁ ≫ T.stratum_inclusion) ψ₁)).toblowup_sequence
      = (A ((T.set_boundary (H₂ :: N)).pullback_structure V (ψ₁ ≫ T.stratum_inclusion) ψ₂)).toblowup_sequence :=
    tower_eq_of_heq_data _ _ hidl rfl map_comap_boundary (congr_arg_heq A h_indep_family)
  rw [← h_integrality_3] at h_obtained_15
  obtain ⟨c, hc0, c_le_bound, hcle⟩ :=
    opaque_X_property_from_group_data.chain_ideal_ext T.base V (ψ₁ ≫ T.stratum_inclusion) (T.ideal.comap ψ₁) T.mult hV.one_le_mult
      (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary)
      (A (T.pullback_structure V (ψ₁ ≫ T.stratum_inclusion) ψ₁))
      (fun i hi => opaque_X_property_from_group_data.locally_noetherian_in_tower (T.pullback_structure V (ψ₁ ≫ T.stratum_inclusion) ψ₁) h_pair
        (A (T.pullback_structure V (ψ₁ ≫ T.stratum_inclusion) ψ₁)) i hi)
      (fun i hi J left_kernel_of_one_minus_eps => ideal_le_center_of_support_subset opaque_X_property_from_group_data (T.pullback_structure V (ψ₁ ≫ T.stratum_inclusion) ψ₁)
        (A (T.pullback_structure V (ψ₁ ≫ T.stratum_inclusion) ψ₁)) i hi J left_kernel_of_one_minus_eps)
  refine blowup_sequence.branch_uniqueness (A T).toblowup_sequence
    (A (T.set_boundary (H₂ :: N))).toblowup_sequence opaque_X_property_from_group_data.main_result_122 h_result_24 h_obtained_15 ?_ ?_ ?_ ?_ c ?_ c_le_bound hcle
  · intro i hi x hx
    exact submodule_prop (opaque_X_property_from_group_data.ideal_membership_from_center_support T hV (A T) i hi x hx)
  · intro i hi x hx
    exact h_extra_42 (opaque_X_property_from_group_data.ideal_membership_from_center_support (T.set_boundary (H₂ :: N)) hV₂
      (A (T.set_boundary (H₂ :: N))) i hi x hx)
  · intro i hi J left_kernel_of_one_minus_eps
    exact ideal_le_center_of_support_subset opaque_X_property_from_group_data T (A T) i hi J (SetLike.coe_subset_coe.mpr left_kernel_of_one_minus_eps)
  · intro i hi J left_kernel_of_one_minus_eps
    exact ideal_le_center_of_support_subset opaque_X_property_from_group_data (T.set_boundary (H₂ :: N)) (A (T.set_boundary (H₂ :: N))) i hi J
      (SetLike.coe_subset_coe.mpr left_kernel_of_one_minus_eps)
  · rw [hc0]
    exact comap_subscheme_morphism_congruence _ _ ψ₁ ψ₂ hmax

end tower_ordering_congruence

end ideal_sheaf_smooth_resolution
