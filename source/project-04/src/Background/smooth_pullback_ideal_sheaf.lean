import Mathlib
import Background.noetherian_preservation
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.koszul_transition_maps
import Background.recursive_pullback_tower
import Background.scheme_tower_limits
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.krull_dim_local_bound
import Background.scheme_cover_splicing
import Background.smooth_chain_reindex
import Background.surjectivity_divisor_map
import Background.etale_ideal_chain_extension
import Background.etale_ideal_sheaf_pushforward
import Background.divisor_cover_construction
import Background.ideal_sheaf_support_3
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.thomassen_char_ideal_support
import Background.scheme_cover_open_immersion
import Background.resolution_singularity_inductive
import Background.ideal_sheaf_pullback_4
import Background.ideal_sheaf_congruence
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def ideal_sheaf_data_etale_pullback_stability : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] {P P' : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (q : P' ⟶ P) [AlgebraicGeometry.Etale q]
    [AlgebraicGeometry.LocallyOfFiniteType (q ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ) (H : P.IdealSheafData),
    ideal_sheaf_local_covering_condition k p A μ H →
      ideal_sheaf_local_covering_condition k (q ≫ p) (A.comap q) μ (H.comap q)

namespace smooth_pullback_recursive_construction

private theorem pullback_fst_stable_under_base_change_smooth_pullback_recursive_construction {X Y : Scheme.{u}} (g : Y ⟶ X) (Q : MorphismProperty Scheme.{u})
    (hQ : Q.IsStableUnderBaseChange) (hg : Q g) : Q (pullback.fst g g) :=
  hQ.of_isPullback (IsPullback.of_hasPullback g g).flip hg

private theorem pullback_snd_stable_under_base_change_smooth_pullback_recursive_construction {X Y : Scheme.{u}} (g : Y ⟶ X) (Q : MorphismProperty Scheme.{u})
    (hQ : Q.IsStableUnderBaseChange) (hg : Q g) : Q (pullback.snd g g) :=
  hQ.of_isPullback (IsPullback.of_hasPullback g g) hg

private theorem composition_stable_under_morphism_property {X Y Z : Scheme.{u}} (f : X ⟶ Y) (p : Y ⟶ Z)
    (Q : MorphismProperty Scheme.{u}) (hQ : Q.IsStableUnderComposition) (hf : Q f) (hp : Q p) :
    Q (f ≫ p) :=
  hQ.comp_mem f p hf hp

private theorem comap_list_map_commute_equal_morphisms {W X Y : Scheme.{u}} (a b : W ⟶ X) (g : X ⟶ Y)
    (hab : a ≫ g = b ≫ g) (L : List Y.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap a)
        (List.map (fun D : Y.IdealSheafData => D.comap g) L)
      = List.map (fun D : X.IdealSheafData => D.comap b)
        (List.map (fun D : Y.IdealSheafData => D.comap g) L) := by
  induction L with
  | nil => simp
  | cons D L ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      have hD : D.comap (a ≫ g) = D.comap (b ≫ g) := by rw [hab]
      simpa using hD

private theorem recursive_construction_heq_respects_eq (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : (S : torsion_data.{u}) → S.dim ≤ T.dim → ℕ → S.tower_data_type)
    {S₁ S₂ : torsion_data.{u}} (hS : S₁ = S₂)
    (H₁ : S₁.scheme.IdealSheafData) (H₂ : S₂.scheme.IdealSheafData) (hH : HEq H₁ H₂) :
    HEq (divisor_cover_construction.boundary_with_ideal_sheaf hinv T rc S₁ H₁).to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T rc S₂ H₂).to_ideal_sheaf_data.toblowup_sequence := by
  subst hS
  have q_exists : H₁ = H₂ := eq_of_heq hH
  subst q_exists
  rfl

private theorem smooth_pullback_preserves_boundary_property (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u})
    (S' : torsion_data.{u})
    (hV : S'.good_hypotheses) {Y : Scheme.{u}} (f : Y ⟶ S'.scheme)
    (hf : AlgebraicGeometry.Smooth f)
    (hq : AlgebraicGeometry.QuasiCompact (f ≫ S'.stratum_inclusion)) :
    tale_covering_condition (f ≫ S'.stratum_inclusion)
      (List.map (fun D : S'.scheme.IdealSheafData => D.comap f) S'.boundary) := by
  have := hf
  have := hq
  have hpb := opaque_X_property_from_group_data.ih_2 S' hV Y (f ≫ S'.stratum_inclusion) f rfl
  have hs : (S'.pullback_structure Y (f ≫ S'.stratum_inclusion) f).stratum_inclusion = f ≫ S'.stratum_inclusion :=
    torsion_data.pullback_map_to_spec S' Y (f ≫ S'.stratum_inclusion) f
  have hb : (S'.pullback_structure Y (f ≫ S'.stratum_inclusion) f).boundary
      = List.map (fun D : S'.scheme.IdealSheafData => D.comap f) S'.boundary :=
    torsion_data.pullback_boundary S' Y (f ≫ S'.stratum_inclusion) f
  have h_regular_embedding_2 := hpb.tale_covering_3
  rw [hs, hb] at h_regular_embedding_2
  exact h_regular_embedding_2

private theorem tale_smooth_pullback_recursive_construction (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u})
    (unitary_inverse_product : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_2.{u}) (h_prop_stmt_3 : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_3.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (wronskian_vanishing_membership : P T.dim)
    (S : torsion_data.{u}) (h_surj_10 : S.good_hypotheses)
    (comap_witness : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (h_scaled_dim_le_n : S.dim ≤ T.dim) (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion],
      ideal_sheaf_local_covering_condition S.base S.stratum_inclusion S.ideal S.mult H)
    (tale_covering_cond_4 : tale_covering_condition S.stratum_inclusion [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (h_smooth_16 : AlgebraicGeometry.Smooth q) (h_flat_6 : AlgebraicGeometry.Flat q)
    (h_surjective_13 : AlgebraicGeometry.Surjective q) (etale_morphism : AlgebraicGeometry.Etale q)
    [AlgebraicGeometry.QuasiCompact (q ≫ S.stratum_inclusion)]
    [AlgebraicGeometry.LocallyOfFiniteType (q ≫ S.stratum_inclusion)]
    (H' : X'.IdealSheafData)
    (local_covering_condition : ideal_sheaf_local_covering_condition S.base (q ≫ S.stratum_inclusion) (S.ideal.comap q) S.mult H')
    (tale_covering : tale_covering_condition (q ≫ S.stratum_inclusion) [H']) :
    morphism_respects_complexes q
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S' _ i => A i S')
        (stratification_lift_construction.reindex_morphism S q) H').to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S' _ i => A i S') S H).to_ideal_sheaf_data.toblowup_sequence := by
  have := h_smooth_16
  have := h_flat_6
  have := h_surjective_13
  have := etale_morphism
  have h_contradiction_2 : AlgebraicGeometry.IsNoetherian S.scheme := h_surj_10.noetherian_scheme_from_condition
  have h_noetherian_6 : AlgebraicGeometry.IsLocallyNoetherian S.scheme := inferInstance
  have hV' : (stratification_lift_construction.reindex_morphism S q).good_hypotheses :=
    opaque_X_property_from_group_data.ih_2 S h_surj_10 X' (q ≫ S.stratum_inclusion) q rfl
  have dim_formula : (stratification_lift_construction.reindex_morphism S q).dim ≤ T.dim :=
    le_trans (opaque_X_property_from_group_data.etale_dim_le_of_finite_dim X' S.scheme q h_surj_10.scheme_krull_dim_lt_top) h_scaled_dim_le_n
  refine boundary_resolution_invariance.resolution_invariance_under_smooth_flat_pullback h_nonzero_points_sum opaque_X_property_from_group_data unitary_inverse_product h_prop_stmt_3 hinv P hmono A B hspec T wronskian_vanishing_membership
    S h_surj_10 comap_witness h_scaled_dim_le_n H hH tale_covering_cond_4 q hV' dim_formula H' ?_ ?_
  · intro _inst
    exact local_covering_condition
  · exact tale_covering

private theorem tale_morphism_recursive_construction_exists (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u})
    (unitary_inverse_product : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_2.{u}) (h_prop_stmt_3 : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_3.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (wronskian_vanishing_membership : P T.dim)
    (S : torsion_data.{u}) (h_surj_10 : S.good_hypotheses)
    (comap_witness : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (h_scaled_dim_le_n : S.dim ≤ T.dim)
    (g : S.scheme ⟶ T.scheme)
    (h_etale_3 : AlgebraicGeometry.Etale g) (h_smooth_2 : AlgebraicGeometry.Smooth g)
    (h_flat_9 : AlgebraicGeometry.Flat g) (h_surjective_12 : AlgebraicGeometry.Surjective g)
    (φ : T.scheme ⟶ Spec (CommRingCat.of S.base)) (hgs : S.stratum_inclusion = g ≫ φ)
    (ideal_sheaf_data_2 : T.scheme.IdealSheafData) (hgi : S.ideal = ideal_sheaf_data_2.comap g)
    (ideal_sheaf_list_3 : List T.scheme.IdealSheafData)
    (hgb : S.boundary = List.map (fun D : T.scheme.IdealSheafData => D.comap g) ideal_sheaf_list_3)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion],
      ideal_sheaf_local_covering_condition S.base S.stratum_inclusion S.ideal S.mult H)
    (tale_covering_cond_4 : tale_covering_condition S.stratum_inclusion [H]) :
    ∃ d : scheme_tower T.scheme,
      morphism_respects_complexes g
        (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S' _ i => A i S') S H).to_ideal_sheaf_data.toblowup_sequence
        d.to_sphereLike := by
  classical
  have := h_surj_10.charZero
  have := h_surj_10.smooth
  have := h_surj_10.locally_finite_type_13
  have := h_surj_10.quasi_compact_hyp
  have := h_etale_3
  have := h_smooth_2
  have := h_flat_9
  have := h_surjective_12
  have h_contradiction_2 : AlgebraicGeometry.IsNoetherian S.scheme := h_surj_10.noetherian_scheme_from_condition
  have noetherian_instance : TopologicalSpace.NoetherianSpace ↥S.scheme := inferInstance
  have quasi_compact_6 : AlgebraicGeometry.QuasiCompact g :=
    ⟨fun U _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have mono_property : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      a ≫ S.stratum_inclusion = b ≫ S.stratum_inclusion := by
    intro W a b hab
    rw [hgs, ← Category.assoc, ← Category.assoc, hab]
  have mono_condition : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      S.ideal.comap a = S.ideal.comap b := by
    intro W a b hab
    have hD : ideal_sheaf_data_2.comap (a ≫ g) = ideal_sheaf_data_2.comap (b ≫ g) := by rw [hab]
    rw [hgi]
    simpa using hD
  have h_morphism_unique : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      List.map (fun D : S.scheme.IdealSheafData => D.comap a) S.boundary
        = List.map (fun D : S.scheme.IdealSheafData => D.comap b) S.boundary := by
    intro W a b hab
    rw [hgb]
    exact comap_list_map_commute_equal_morphisms a b g hab ideal_sheaf_list_3
  have hcol : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      stratification_lift_construction.reindex_morphism S a = stratification_lift_construction.reindex_morphism S b := by
    intro W a b hab
    simp only [stratification_lift_construction.reindex_morphism, torsion_data.pullback_structure]
    rw [mono_property W a b hab, mono_condition W a b hab, h_morphism_unique W a b hab]
  have h_etale_6 : AlgebraicGeometry.Etale (pullback.fst g g) :=
    pullback_fst_stable_under_base_change_smooth_pullback_recursive_construction g (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_etale_2 : AlgebraicGeometry.Etale (pullback.snd g g) :=
    pullback_snd_stable_under_base_change_smooth_pullback_recursive_construction g (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_smooth_23 : AlgebraicGeometry.Smooth (pullback.fst g g) :=
    pullback_fst_stable_under_base_change_smooth_pullback_recursive_construction g (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_smooth_pullback_2 : AlgebraicGeometry.Smooth (pullback.snd g g) :=
    pullback_snd_stable_under_base_change_smooth_pullback_recursive_construction g (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have pullback_fst_surjective : AlgebraicGeometry.Surjective (pullback.fst g g) :=
    pullback_fst_stable_under_base_change_smooth_pullback_recursive_construction g (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_snd_surjective : AlgebraicGeometry.Surjective (pullback.snd g g) :=
    pullback_snd_stable_under_base_change_smooth_pullback_recursive_construction g (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_flat_14 : AlgebraicGeometry.Flat (pullback.fst g g) :=
    pullback_fst_stable_under_base_change_smooth_pullback_recursive_construction g (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have flat_pullback_snd : AlgebraicGeometry.Flat (pullback.snd g g) :=
    pullback_snd_stable_under_base_change_smooth_pullback_recursive_construction g (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_q_plus_one_bound : AlgebraicGeometry.QuasiCompact (pullback.fst g g) :=
    pullback_fst_stable_under_base_change_smooth_pullback_recursive_construction g (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})
      inferInstance inferInstance
  have card_lower_bound_3 : AlgebraicGeometry.QuasiCompact (pullback.snd g g) :=
    pullback_snd_stable_under_base_change_smooth_pullback_recursive_construction g (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})
      inferInstance inferInstance
  have h_smooth_8 : AlgebraicGeometry.Smooth (pullback.fst g g) := h_smooth_23
  have h_smooth_pullback : AlgebraicGeometry.Smooth (pullback.snd g g) := h_smooth_pullback_2
  have quasi_compact_pullback : AlgebraicGeometry.QuasiCompact (pullback.fst g g ≫ S.stratum_inclusion) :=
    composition_stable_under_morphism_property (pullback.fst g g) S.stratum_inclusion
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have h_quasi_compact_13 : AlgebraicGeometry.QuasiCompact (pullback.snd g g ≫ S.stratum_inclusion) :=
    composition_stable_under_morphism_property (pullback.snd g g) S.stratum_inclusion
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have h_locally_finite_type_14 : AlgebraicGeometry.LocallyOfFiniteType (pullback.fst g g ≫ S.stratum_inclusion) :=
    composition_stable_under_morphism_property (pullback.fst g g) S.stratum_inclusion
      (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have h_locally_finite_type_3 : AlgebraicGeometry.LocallyOfFiniteType (pullback.snd g g ≫ S.stratum_inclusion) :=
    composition_stable_under_morphism_property (pullback.snd g g) S.stratum_inclusion
      (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have h_nilpotent_3 : pullback.snd g g ≫ g = pullback.fst g g ≫ g := pullback.condition.symm
  have forall_index_leq : pullback.snd g g ≫ S.stratum_inclusion = pullback.fst g g ≫ S.stratum_inclusion :=
    mono_property (pullback g g) (pullback.snd g g) (pullback.fst g g) h_nilpotent_3
  have h_ideal_vanishes : S.ideal.comap (pullback.snd g g) = S.ideal.comap (pullback.fst g g) :=
    mono_condition (pullback g g) (pullback.snd g g) (pullback.fst g g) h_nilpotent_3
  have h_pullback_prop : stratification_lift_construction.reindex_morphism S (pullback.snd g g)
      = stratification_lift_construction.reindex_morphism S (pullback.fst g g) :=
    hcol (pullback g g) (pullback.snd g g) (pullback.fst g g) h_nilpotent_3
  have h_valid_params_2 : ideal_sheaf_local_covering_condition S.base (pullback.fst g g ≫ S.stratum_inclusion)
      (S.ideal.comap (pullback.fst g g)) S.mult (H.comap (pullback.fst g g)) :=
    h_prop_stmt_3 S.base S.scheme S.stratum_inclusion (pullback g g) (pullback.fst g g) S.ideal S.mult
      h_surj_10.one_le_mult H hH
  have coefficient_growth_bound : ideal_sheaf_local_covering_condition S.base (pullback.snd g g ≫ S.stratum_inclusion)
      (S.ideal.comap (pullback.snd g g)) S.mult (H.comap (pullback.fst g g)) :=
    ideal_sheaf_data_congruence S.base forall_index_leq.symm h_ideal_vanishes.symm rfl h_valid_params_2
  have h_decomp_component : (S.set_boundary [H]).good_hypotheses :=
    { charZero := h_surj_10.charZero
      locally_finite_type_13 := h_surj_10.locally_finite_type_13
      generic_preservation_2 := h_surj_10.generic_preservation_2
      one_le_mult := h_surj_10.one_le_mult
      quasi_compact_hyp := h_surj_10.quasi_compact_hyp
      smooth := h_surj_10.smooth
      tale_covering_3 := tale_covering_cond_4 }
  have h_stage_result : tale_covering_condition (pullback.fst g g ≫ S.stratum_inclusion) [H.comap (pullback.fst g g)] :=
    smooth_pullback_preserves_boundary_property opaque_X_property_from_group_data (S.set_boundary [H]) h_decomp_component (pullback.fst g g) h_smooth_23 quasi_compact_pullback
  have h_covering_condition_3 : tale_covering_condition (pullback.snd g g ≫ S.stratum_inclusion) [H.comap (pullback.fst g g)] := by
    rw [forall_index_leq]
    exact h_stage_result
  have hs1 := tale_smooth_pullback_recursive_construction h_nonzero_points_sum opaque_X_property_from_group_data unitary_inverse_product h_prop_stmt_3 hinv P hmono A B hspec T wronskian_vanishing_membership
    S h_surj_10 comap_witness h_scaled_dim_le_n H hH tale_covering_cond_4 (pullback.fst g g) h_smooth_23 h_flat_14 pullback_fst_surjective h_etale_6
    (H.comap (pullback.fst g g)) h_valid_params_2 h_stage_result
  have pfaffian_as_determinant_of_submatrix := tale_smooth_pullback_recursive_construction h_nonzero_points_sum opaque_X_property_from_group_data unitary_inverse_product h_prop_stmt_3 hinv P hmono A B hspec T wronskian_vanishing_membership
    S h_surj_10 comap_witness h_scaled_dim_le_n H hH tale_covering_cond_4 (pullback.snd g g) h_smooth_pullback_2 flat_pullback_snd h_snd_surjective h_etale_2
    (H.comap (pullback.fst g g)) coefficient_growth_bound h_covering_condition_3
  have hseq : (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S' _ i => A i S')
        (stratification_lift_construction.reindex_morphism S (pullback.snd g g))
        (H.comap (pullback.fst g g))).to_ideal_sheaf_data.toblowup_sequence
      = (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S' _ i => A i S')
        (stratification_lift_construction.reindex_morphism S (pullback.fst g g))
        (H.comap (pullback.fst g g))).to_ideal_sheaf_data.toblowup_sequence :=
    eq_of_heq (recursive_construction_heq_respects_eq hinv T (fun S' _ i => A i S') h_pullback_prop
      (H.comap (pullback.fst g g)) (H.comap (pullback.fst g g))
      (HEq.refl (H.comap (pullback.fst g g))))
  have h_respects_complexes : morphism_respects_complexes (pullback.snd g g)
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S' _ i => A i S')
        (stratification_lift_construction.reindex_morphism S (pullback.fst g g))
        (H.comap (pullback.fst g g))).to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S' _ i => A i S') S H).to_ideal_sheaf_data.toblowup_sequence := by
    rw [← hseq]
    exact pfaffian_as_determinant_of_submatrix
  have h_bc_result : morphism_respects_complexes (pullback.fst g g)
      ((divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S' _ i => A i S')
          S H).to_ideal_sheaf_data.toblowup_sequence.pullback_koszul_complex (pullback.fst g g))
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S' _ i => A i S') S H).to_ideal_sheaf_data.toblowup_sequence :=
    pullback_sequence_relation _ _
  have hbc_result : morphism_respects_complexes (pullback.snd g g)
      ((divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S' _ i => A i S')
          S H).to_ideal_sheaf_data.toblowup_sequence.pullback_koszul_complex (pullback.snd g g))
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S' _ i => A i S') S H).to_ideal_sheaf_data.toblowup_sequence :=
    pullback_sequence_relation _ _
  have e1 := h_bc_result.unique_2 hs1
  have e2 := hbc_result.unique_2 h_respects_complexes
  obtain ⟨s, hs⟩ := exists_tower_under_pullback_condition g
    (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S' _ i => A i S') S H).to_ideal_sheaf_data.toblowup_sequence
    (e1.trans e2.symm)
  exact ⟨scheme_tower.to_diagram s, hs.tower_morphism_iso_target (scheme_tower.chain_membership_witness s).symm⟩

theorem valid_scheme_recursive_construction_exists
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (unitary_inverse_product : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_2.{u})
    (h_prop_stmt_3 : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_3.{u})
    (T : torsion_data.{u}) (h : blowup_boundary_convergence.valid_induction_hypothesis P T) :
    ∃ d : scheme_tower T.scheme,
      morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
        (atlas_tower_lift_construction.pullback_state T h.valid hinv (blowup_boundary_convergence.constant_family_selector A T)).to_sphereLike
        d.to_sphereLike := by
  classical
  obtain ⟨d, hd⟩ :=
    tale_morphism_recursive_construction_exists h_nonzero_points_sum opaque_X_property_from_group_data unitary_inverse_product h_prop_stmt_3 hinv P hmono A B hspec
      T h.dim_bound
      (atlas_tower_lift_construction.atlas_chart_object T h.valid) (stratification_ideal_multiplicity.restricted_stratum_nonempty h_nonzero_points_sum P T h)
      (stratification_ideal_multiplicity.ideal_multiplicity_bound_stratification_ideal_multiplicity h_nonzero_points_sum P T h)
      (h_nonzero_points_sum.restricted_scheme_dim_le_total T h.valid)
      (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
      (atlas_tower_lift_construction.atlas_transition_etale T h.valid)
      (atlas_tower_lift_construction.atlas_transition_smooth T h.valid)
      (atlas_tower_lift_construction.atlas_transition_flat T h.valid)
      (atlas_tower_lift_construction.surjectivity_from_divisor_existence T h.valid (h_nonzero_points_sum.ih_for_resolution T h.valid h.invariant_preservation_second))
      T.stratum_inclusion rfl
      (atlas_tower_lift_construction.ideal_sup_weighted_product T h.valid) rfl
      T.boundary rfl
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)
      (by
        intro _inst
        exact stratification_ideal_multiplicity.regularity_from_valid_data h_nonzero_points_sum P T h)
      (stratification_ideal_multiplicity.membership_from_valid_data h_nonzero_points_sum P T h)
  have hcs : atlas_tower_lift_construction.pullback_state T h.valid hinv (blowup_boundary_convergence.constant_family_selector A T)
      = divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S' _ i => A i S')
          (atlas_tower_lift_construction.atlas_chart_object T h.valid)
          (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid) := by
    with_unfolding_all rfl
  refine ⟨d, ?_⟩
  rw [hcs, ← deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain]
  exact hd

end smooth_pullback_recursive_construction

end ideal_sheaf_smooth_resolution

end
