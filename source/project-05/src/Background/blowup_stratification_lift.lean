import Mathlib
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_localization_4
import Background.etale_presheaf_compat
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.koszul_transition_maps
import Background.pullback_flat_equivalence
import Background.ideal_sheaf_support_5
import Background.filtration_center_data
import Background.pullback_naturality
import Background.scheme_tower_limits
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_lcm_bound
import Background.ideal_sheaf_multiplicity
import Background.closed_immersion_pullback
import Background.ideal_sheaf_list_equiv
import Background.smooth_chain_reindex
import Background.etale_ideal_chain_extension
import Background.divisor_cover_construction
import Background.filtration_boundary_separation
import Background.ideal_sheaf_vanishing_transfer
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.ideal_sheaf_pullback_3
import Background.specialization_ideal_sheaf
import Background.scheme_cover_open_immersion
import Background.resolution_singularity_inductive
import Background.ideal_sheaf_pullback_4
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem stratification_lift_empty_length {X' X : Scheme.{u}} (φ : X' ⟶ X)
    (t : blowup_sequence X') (s : blowup_sequence X) (ht : t.length = 0) (hs : s.length = 0) :
    stratification_lift φ t s := by
  refine trivial_source_cover_lift φ t s ht ?_
  intro i hi _ _
  exact absurd hi (by omega)

namespace blowup_boundary_convergence

def filter_non_top_ideals_blowup_boundary_convergence {X : Scheme.{u}} (L : List X.IdealSheafData) : List X.IdealSheafData :=
  L.filter (fun D => @decide (D ≠ ⊤) (Classical.propDecidable _))

private theorem filter_non_top_cons_top {X : Scheme.{u}}
    (L : List X.IdealSheafData) :
    filter_non_top_ideals_blowup_boundary_convergence ((⊤ : X.IdealSheafData) :: L) = filter_non_top_ideals_blowup_boundary_convergence L := by
  simp [filter_non_top_ideals_blowup_boundary_convergence]

private theorem filter_non_top_cons_non_top {X : Scheme.{u}} {D : X.IdealSheafData}
    (hD : D ≠ ⊤) (L : List X.IdealSheafData) :
    filter_non_top_ideals_blowup_boundary_convergence (D :: L) = D :: filter_non_top_ideals_blowup_boundary_convergence L := by
  simp [filter_non_top_ideals_blowup_boundary_convergence, hD]

theorem filter_commutes_with_comap {X Y : Scheme.{u}} (f : Y ⟶ X) (L : List X.IdealSheafData) :
    filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap f) (filter_non_top_ideals_blowup_boundary_convergence L)) =
      filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap f) L) := by
  induction L with
  | nil => rfl
  | cons D L ih =>
    by_cases hD : D = ⊤
    · subst hD
      rw [filter_non_top_cons_top, ih]
      simp only [List.map_cons, Scheme.IdealSheafData.comap_top]
      rw [filter_non_top_cons_top]
    · rw [filter_non_top_cons_non_top hD]
      simp only [List.map_cons]
      by_cases hD' : D.comap f = ⊤
      · rw [hD', filter_non_top_cons_top, filter_non_top_cons_top, ih]
      · rw [filter_non_top_cons_non_top hD', filter_non_top_cons_non_top hD', ih]

noncomputable abbrev blowup_along_filtered_boundary (S : torsion_data.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    torsion_data.{u} :=
  (S.pullback_structure X' (q ≫ S.stratum_inclusion) q).set_boundary
    (filter_non_top_ideals_blowup_boundary_convergence (S.pullback_structure X' (q ≫ S.stratum_inclusion) q).boundary)

def stratification_lift_equality (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : Prop :=
  ∀ (h_resolution_hyp : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u}) (h_resolution_2 : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u})
    (prop_stmt : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_2.{u})
    (h_boundary_prop_4 : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_3.{u}),
    (∀ a b : ℕ, a ≤ b → P b → P a) →
    ∀ B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}, (∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B) →
      concatenation_compatibility P A →
      ∀ T T' : torsion_data.{u}, P T.dim → P T'.dim →
        ∀ S : torsion_data.{u}, S.good_hypotheses →
          (∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞)) →
          S.dim ≤ T.dim →
          ∀ H : S.scheme.IdealSheafData,
            (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion],
                ideal_sheaf_local_covering_condition S.base S.stratum_inclusion S.ideal S.mult H) →
            tale_covering_condition S.stratum_inclusion [H] →
            (∀ D ∈ S.boundary, D ≠ ⊤) →
            ∀ {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q],
              (blowup_along_filtered_boundary S q).good_hypotheses →
              (blowup_along_filtered_boundary S q).dim ≤ T'.dim →
              (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType (blowup_along_filtered_boundary S q).stratum_inclusion],
                  ideal_sheaf_local_covering_condition (blowup_along_filtered_boundary S q).base
                    (blowup_along_filtered_boundary S q).stratum_inclusion (blowup_along_filtered_boundary S q).ideal
                    (blowup_along_filtered_boundary S q).mult (H.comap q)) →
              tale_covering_condition (blowup_along_filtered_boundary S q).stratum_inclusion [H.comap q] →
              stratification_lift q
                (divisor_cover_construction.boundary_with_ideal_sheaf hinv T' (constant_family_selector A T') (blowup_along_filtered_boundary S q)
                  (H.comap q)).to_ideal_sheaf_data.toblowup_sequence
                (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (constant_family_selector A T) S H).to_ideal_sheaf_data.toblowup_sequence

def base_case_condition_blowup_boundary_convergence (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : Prop :=
  ∀ T : torsion_data.{u}, valid_induction_hypothesis P T →
    ∀ {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g] (t : blowup_sequence Y),
      t.length = 0 →
      ideal_sheaf_vanishing_set (T.ideal.comap g) T.mult = (∅ : Set ↥Y) →
      stratification_lift g t (apply_inverse_to_family hinv A T).toblowup_sequence

noncomputable abbrev blowup_with_extra_ideals (T : torsion_data.{u}) {Y : Scheme.{u}}
    (dehydrate_polynomial : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData) : torsion_data.{u} :=
  ((divisor_cover_construction.remove_top_boundary T).pullback_structure Y dehydrate_polynomial h).set_boundary (filter_non_top_ideals_blowup_boundary_convergence E')

theorem blowup_construction_well_defined
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (concat_compat : concatenation_compatibility P A)
    (h_inductive_hyp_2 : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u}) (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u})
    (h_one_le_mul : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_2.{u})
    (h_sieve_bound_2 : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_3.{u})
    (T : torsion_data.{u}) (hP : P T.dim)
    (S : torsion_data.{u}) (boolean_component_weight : S.good_hypotheses)
    (add_order_eq_n : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (hdim : S.dim ≤ T.dim)
    (H H' : S.scheme.IdealSheafData)
    (hH : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion],
      ideal_sheaf_local_covering_condition S.base S.stratum_inclusion S.ideal S.mult H)
    (tale_covering_cond_4 : tale_covering_condition S.stratum_inclusion [H])
    (h_apply_4 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion],
      ideal_sheaf_local_covering_condition S.base S.stratum_inclusion S.ideal S.mult H')
    (tale_covering_cond_5 : tale_covering_condition S.stratum_inclusion [H']) :
    (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (constant_family_selector A T) S H).to_ideal_sheaf_data.toblowup_sequence.filtration_isomorphic
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (constant_family_selector A T) S H').to_ideal_sheaf_data.toblowup_sequence := by
  have h_smooth_31 : AlgebraicGeometry.Smooth (𝟙 S.scheme) := inferInstance
  have h_flat_2 : AlgebraicGeometry.Flat (𝟙 S.scheme) := inferInstance
  have identity_surjective : AlgebraicGeometry.Surjective (𝟙 S.scheme) := inferInstance
  have h_lft : AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion := boolean_component_weight.locally_finite_type_13
  have hpb : stratification_lift_construction.reindex_morphism S (𝟙 S.scheme) = S := by
    simp [stratification_lift_construction.reindex_morphism, torsion_data.pullback_structure]
  have h_good_hypotheses_13 : (stratification_lift_construction.reindex_morphism S (𝟙 S.scheme)).good_hypotheses := by rw [hpb]; exact boolean_component_weight
  have reindex_dim_le : (stratification_lift_construction.reindex_morphism S (𝟙 S.scheme)).dim ≤ T.dim := by rw [hpb]; exact hdim
  have h_divisibility_transfer : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (stratification_lift_construction.reindex_morphism S (𝟙 S.scheme)).stratum_inclusion],
      ideal_sheaf_local_covering_condition (stratification_lift_construction.reindex_morphism S (𝟙 S.scheme)).base
        (stratification_lift_construction.reindex_morphism S (𝟙 S.scheme)).stratum_inclusion
        (stratification_lift_construction.reindex_morphism S (𝟙 S.scheme)).ideal
        (stratification_lift_construction.reindex_morphism S (𝟙 S.scheme)).mult H := by
    intro inst
    exact ideal_sheaf_data_transport_single hpb inst h_lft H H HEq.rfl (@hH h_lft)
  have covering_cond_2 : tale_covering_condition (stratification_lift_construction.reindex_morphism S (𝟙 S.scheme)).stratum_inclusion [H] :=
    ideal_sheaf_data_transport_list hpb [H] [H] HEq.rfl tale_covering_cond_4
  have hA := boundary_resolution_invariance.resolution_invariance_under_smooth_flat_pullback h_inductive_hyp_2 opaque_X_property_from_group_data h_one_le_mul h_sieve_bound_2 hinv P hmono A B hspec
    T hP S boolean_component_weight add_order_eq_n hdim H hH tale_covering_cond_4 (𝟙 S.scheme) h_good_hypotheses_13 reindex_dim_le H h_divisibility_transfer covering_cond_2
  have hB := boundary_resolution_invariance.resolution_invariance_under_smooth_flat_pullback h_inductive_hyp_2 opaque_X_property_from_group_data h_one_le_mul h_sieve_bound_2 hinv P hmono A B hspec
    T hP S boolean_component_weight add_order_eq_n hdim H' h_apply_4 tale_covering_cond_5 (𝟙 S.scheme) h_good_hypotheses_13 reindex_dim_le H h_divisibility_transfer covering_cond_2
  exact hA.pair_growth_function hB (blowup_sequence.filtration_isomorphic_to_self _)

private theorem comap_map_composition_blowup_boundary_convergence {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : List Z.IdealSheafData) :
    List.map (fun D => D.comap f) (List.map (fun D => D.comap g) L)
      = List.map (fun D => D.comap (f ≫ g)) L := by
  rw [List.map_map]
  exact List.map_congr_left (fun D _ => (Scheme.IdealSheafData.comap_comp D f g).symm)

private theorem boundary_of_boundary_eq (T : torsion_data.{u}) :
    (divisor_cover_construction.remove_top_boundary T).boundary = filter_non_top_ideals_blowup_boundary_convergence T.boundary := by
  rw [divisor_cover_construction.remove_top_boundary_boundary_eq]
  exact List.filter_congr (fun D _ => congrArg _ (Subsingleton.elim _ _))

private theorem boundary_respects_relation {X : Scheme.{u}} {L L' : List X.IdealSheafData}
    (hL : torsion_data.equivalent_non_top L L') : filter_non_top_ideals_blowup_boundary_convergence L = filter_non_top_ideals_blowup_boundary_convergence L' := by
  have hdn : ∀ D : X.IdealSheafData,
      (@decide (D ≠ ⊤) (Classical.propDecidable _))
        = !(@decide (D = ⊤) (Classical.propDecidable _)) :=
    fun D => @decide_not (D = ⊤) (Classical.propDecidable _) (Classical.propDecidable _)
  have hL' : List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L
      = List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L' := hL
  have h1 : filter_non_top_ideals_blowup_boundary_convergence L = List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L :=
    List.filter_congr (fun D _ => hdn D)
  have h2 : List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L' = filter_non_top_ideals_blowup_boundary_convergence L' :=
    List.filter_congr (fun D _ => (hdn D).symm)
  exact h1.trans (hL'.trans h2)

private theorem boundary_commutes_with_comap {X Y : Scheme.{u}} (g : X ⟶ Y)
    {L L' : List Y.IdealSheafData}
    (hL : filter_non_top_ideals_blowup_boundary_convergence L = filter_non_top_ideals_blowup_boundary_convergence L') :
    filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap g) L)
      = filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap g) L') := by
  rw [← filter_commutes_with_comap g L, ← filter_commutes_with_comap g L', hL]

private theorem state_congruence {k : Type u} [monotone_in_g_independence_valuation : Field k] {Z : Scheme.{u}}
    {p₁ p₂ : Z ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : Z.IdealSheafData} {m₁ m₂ : ℕ}
    {b₁ b₂ : List Z.IdealSheafData}
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hb : b₁ = b₂) :
    ({ base := k, instField := monotone_in_g_independence_valuation, scheme := Z, stratum_inclusion := p₁, ideal := I₁, mult := m₁,
        boundary := b₁ } : torsion_data.{u}) =
      { base := k, instField := monotone_in_g_independence_valuation, scheme := Z, stratum_inclusion := p₂, ideal := I₂, mult := m₂,
        boundary := b₂ } := by
  subst hp; subst hI; subst hm; subst hb; rfl

theorem pullback_projection_comm (T : torsion_data.{u}) {Y : Scheme.{u}}
    (dehydrate_polynomial : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.stratum_inclusion = dehydrate_polynomial)
    (E' : List Y.IdealSheafData)
    (hE : torsion_data.equivalent_non_top (T.pullback_structure Y dehydrate_polynomial h).boundary E')
    (good_hypotheses_12 : (divisor_cover_construction.remove_top_boundary T).good_hypotheses)
    (good_hypotheses_10 : (blowup_with_extra_ideals T dehydrate_polynomial h E').good_hypotheses)
    [AlgebraicGeometry.Surjective (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10)]
    [AlgebraicGeometry.Surjective
      (Limits.pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10 ≫ h)
        (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12))] :
    blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10)
        (Limits.pullback.fst
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10 ≫ h)
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)) =
      blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)
        (Limits.pullback.snd
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10 ≫ h)
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)) := by
  subst hq
  have h_nilpotent_3 :
      Limits.pullback.fst
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
        (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
      = Limits.pullback.snd
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
        atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12 := Limits.pullback.condition
  have h_forall_bound :
      (Limits.pullback.fst
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
        atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10) ≫ h
      = Limits.pullback.snd
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
        atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12 :=
    (Category.assoc _ _ _).trans h_nilpotent_3
  have hti : atlas_tower_lift_construction.ideal_sup_weighted_product (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10
      = (atlas_tower_lift_construction.ideal_sup_weighted_product (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12).comap h := by
    have : AlgebraicGeometry.Smooth T.stratum_inclusion := good_hypotheses_12.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion := good_hypotheses_12.locally_finite_type_13
    have : AlgebraicGeometry.LocallyOfFiniteType (h ≫ T.stratum_inclusion) := good_hypotheses_10.locally_finite_type_13
    exact multiplicity_comap_smooth_ideal_sheaf_smooth_resolution T.base T.stratum_inclusion h T.ideal T.mult
  have congr_stratum_incl := congrArg (fun φ => φ ≫ T.stratum_inclusion) h_forall_bound
  have aeval_homogeneous_scaling_span_integrality_transcendence :
      Limits.pullback.fst
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
        (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫
          (h ≫ T.stratum_inclusion))
      = Limits.pullback.snd
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
        (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12 ≫ T.stratum_inclusion) :=
    (Category.assoc _ _ _).symm.trans
      ((Category.assoc _ _ _).symm.trans (congr_stratum_incl.trans (Category.assoc _ _ _)))
  have choice_I2_lower_bound := congrArg (fun J => (J.comap
      (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10)).comap
      (Limits.pullback.fst
        (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
        (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12))) hti
  have choice_alpha_exponential_bound :
      (((atlas_tower_lift_construction.ideal_sup_weighted_product (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12).comap h).comap
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10)).comap
        (Limits.pullback.fst
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12))
      = (atlas_tower_lift_construction.ideal_sup_weighted_product (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12).comap
        (Limits.pullback.fst
            (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
            (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)) :=
    (congrArg (fun J => J.comap
        (Limits.pullback.fst
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)))
      (Scheme.IdealSheafData.comap_comp
        (atlas_tower_lift_construction.ideal_sup_weighted_product (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)
        (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10)
        h).symm).trans
      (Scheme.IdealSheafData.comap_comp
        (atlas_tower_lift_construction.ideal_sup_weighted_product (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) _ _).symm
  have choice_lower_bound := congrArg
      (fun φ => (atlas_tower_lift_construction.ideal_sup_weighted_product (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12).comap φ) h_nilpotent_3
  have choice_K_times_bound_choice_cardinality_bounds_2 :
      (atlas_tower_lift_construction.ideal_sup_weighted_product (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12).comap
          (Limits.pullback.snd
              (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
              (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
            atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)
      = ((atlas_tower_lift_construction.ideal_sup_weighted_product (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12).comap
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)).comap
        (Limits.pullback.snd
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)) :=
    Scheme.IdealSheafData.comap_comp
      (atlas_tower_lift_construction.ideal_sup_weighted_product (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) _ _
  have h_ideal_vanishes :
      ((atlas_tower_lift_construction.ideal_sup_weighted_product (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10).comap
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10)).comap
        (Limits.pullback.fst
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12))
      = ((atlas_tower_lift_construction.ideal_sup_weighted_product (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12).comap
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)).comap
        (Limits.pullback.snd
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)) :=
    choice_I2_lower_bound.trans (choice_alpha_exponential_bound.trans (choice_lower_bound.trans choice_K_times_bound_choice_cardinality_bounds_2))
  have h_inclusion_matrix : filter_non_top_ideals_blowup_boundary_convergence E' = filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap h) T.boundary) :=
    (boundary_respects_relation hE).symm
  have exponential_size_bound :
      List.map (fun D => D.comap
          (Limits.pullback.fst
            (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
            (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)))
        (List.map (fun D => D.comap
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10))
          (filter_non_top_ideals_blowup_boundary_convergence E'))
      = List.map (fun D => D.comap
          (Limits.pullback.fst
              (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
              (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
            atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10))
          (filter_non_top_ideals_blowup_boundary_convergence E') := comap_map_composition_blowup_boundary_convergence _ _ _
  have hb :
      filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap
          (Limits.pullback.fst
            (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
            (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)))
        (List.map (fun D => D.comap
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10))
          (filter_non_top_ideals_blowup_boundary_convergence E')))
      = filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap
          (Limits.pullback.snd
            (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
            (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)))
        (List.map (fun D => D.comap
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12))
          (divisor_cover_construction.remove_top_boundary T).boundary)) :=
    calc filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap
          (Limits.pullback.fst
            (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
            (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)))
        (List.map (fun D => D.comap
          (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10))
          (filter_non_top_ideals_blowup_boundary_convergence E')))
        = filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap
            (Limits.pullback.fst
                (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
                (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
              atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10))
            (filter_non_top_ideals_blowup_boundary_convergence E')) := congrArg filter_non_top_ideals_blowup_boundary_convergence exponential_size_bound
      _ = filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap
            (Limits.pullback.fst
                (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
                (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
              atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10))
            E') := filter_commutes_with_comap _ _
      _ = filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap
            (Limits.pullback.fst
                (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
                (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
              atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10))
            (List.map (fun D => D.comap h) T.boundary)) := boundary_commutes_with_comap _ h_inclusion_matrix
      _ = filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap
            ((Limits.pullback.fst
                (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
                (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
              atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10) ≫ h))
            T.boundary) := congrArg filter_non_top_ideals_blowup_boundary_convergence (comap_map_composition_blowup_boundary_convergence _ h _)
      _ = filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap
            (Limits.pullback.snd
                (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
                (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
              atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12))
            T.boundary) :=
          congrArg (fun φ => filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap φ) T.boundary)) h_forall_bound
      _ = filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap
            (Limits.pullback.snd
                (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
                (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
              atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12))
            (filter_non_top_ideals_blowup_boundary_convergence T.boundary)) := (filter_commutes_with_comap _ _).symm
      _ = filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap
            (Limits.pullback.snd
                (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
                (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
              atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12))
            (divisor_cover_construction.remove_top_boundary T).boundary) :=
          congrArg (fun L => filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap
            (Limits.pullback.snd
                (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
                (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
              atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)) L))
            (boundary_of_boundary_eq T).symm
      _ = filter_non_top_ideals_blowup_boundary_convergence (List.map (fun D => D.comap
            (Limits.pullback.snd
              (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T (h ≫ T.stratum_inclusion) h E') good_hypotheses_10 ≫ h)
              (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)))
          (List.map (fun D => D.comap
            (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12))
            (divisor_cover_construction.remove_top_boundary T).boundary)) :=
          congrArg filter_non_top_ideals_blowup_boundary_convergence (comap_map_composition_blowup_boundary_convergence _ _ _).symm
  exact state_congruence aeval_homogeneous_scaling_span_integrality_transcendence h_ideal_vanishes rfl hb

private theorem filter_non_top_eq_boundary {X : Scheme.{u}}
    (p : X.IdealSheafData → Bool) (hp : ∀ D : X.IdealSheafData, p D = true ↔ D ≠ ⊤)
    (L : List X.IdealSheafData) : L.filter p = filter_non_top_ideals_blowup_boundary_convergence L := by
  induction L with
  | nil => rfl
  | cons D L ih =>
    by_cases hD : D = ⊤
    · subst hD
      have hpf : p (⊤ : X.IdealSheafData) = false := by
        cases hb : p (⊤ : X.IdealSheafData) with
        | false => rfl
        | true => exact absurd ((hp ⊤).1 hb) (fun kernel_nonzero => kernel_nonzero rfl)
      rw [filter_non_top_cons_top]
      simp [hpf, ih]
    · have existence_special_eigenvector : p D = true := (hp D).2 hD
      rw [filter_non_top_cons_non_top hD]
      simp [existence_special_eigenvector, ih]

private theorem boundary_boundary_eq_self_boundary (S : torsion_data.{u}) :
    divisor_cover_construction.remove_top_boundary S = S.set_boundary (filter_non_top_ideals_blowup_boundary_convergence S.boundary) := by
  rw [divisor_cover_construction.remove_top_boundary_unfold]
  exact congrArg S.set_boundary
    (filter_non_top_eq_boundary _ (fun D => by simp) S.boundary)

private theorem boundary_elements_non_top {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ∀ D ∈ filter_non_top_ideals_blowup_boundary_convergence L, D ≠ ⊤ := by
  induction L with
  | nil =>
    intro D hD
    simp [filter_non_top_ideals_blowup_boundary_convergence] at hD
  | cons C L ih =>
    intro D hD
    by_cases hC : C = ⊤
    · subst hC
      rw [filter_non_top_cons_top] at hD
      exact ih D hD
    · rw [filter_non_top_cons_non_top hC] at hD
      rcases List.mem_cons.1 hD with h1 | h1
      · subst h1; exact hC
      · exact ih D h1

private theorem eq_transfer_across_triples (hinv : ideal_sheaf_data_compat_class.{u})
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) {S₁ S₂ : torsion_data.{u}} (hS : S₁ = S₂)
    (hv₁ : S₁.good_hypotheses) (hv₂ : S₂.good_hypotheses) (e₁ : scheme_tower S₁.scheme) (e₂ : scheme_tower S₂.scheme)
    (hee : HEq e₁ e₂)
    (hd : morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism S₁ hv₁)
        (atlas_tower_lift_construction.pullback_state S₁ hv₁ hinv (constant_family_selector A S₁)).to_sphereLike e₁.to_sphereLike) :
    morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism S₂ hv₂)
        (atlas_tower_lift_construction.pullback_state S₂ hv₂ hinv (constant_family_selector A S₂)).to_sphereLike e₂.to_sphereLike := by
  subst hS
  cases hee
  exact hd

private theorem predicate_transfer_across_eq {P : ℕ → Prop} {S₁ S₂ : torsion_data.{u}}
    (hS : S₁ = S₂) (hy : valid_induction_hypothesis P S₁) : valid_induction_hypothesis P S₂ := by
  subst hS
  exact hy

private theorem smooth_map_composition {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Flat h] {C₁ C₂ : Scheme.{u}} (c₁ : C₁ ⟶ X) (c₂ : C₂ ⟶ Y)
    (hf₁ : AlgebraicGeometry.Flat c₁) (hs₁ : AlgebraicGeometry.Surjective c₁)
    (hf₂ : AlgebraicGeometry.Flat c₂) (hs₂ : AlgebraicGeometry.Surjective c₂)
    (t₁ : blowup_sequence C₁) (t₂ : blowup_sequence C₂) (s₁ : blowup_sequence X) (s₂ : blowup_sequence Y)
    (hd₁ : morphism_respects_complexes c₁ t₁ s₁) (hd₂ : morphism_respects_complexes c₂ t₂ s₂)
    (right_ne_zero : ∀ i, i < t₂.length → t₂.center i ≠ ⊤)
    (hcomp : ∀ v v' : blowup_sequence (Limits.pullback (c₂ ≫ h) c₁),
      morphism_respects_complexes (Limits.pullback.fst (c₂ ≫ h) c₁) v t₂ →
      morphism_respects_complexes (Limits.pullback.snd (c₂ ≫ h) c₁) v' t₁ →
      v.cover_refinement.filtration_isomorphic v'.cover_refinement) :
    stratification_lift h s₂ s₁ := by
  have := hf₁
  have := hs₁
  have := hf₂
  have := hs₂
  have hfc : AlgebraicGeometry.Flat (c₂ ≫ h) :=
    CategoryTheory.MorphismProperty.comp_mem _ c₂ h inferInstance inferInstance
  have h_flat_15 : AlgebraicGeometry.Flat (Limits.pullback.fst (c₂ ≫ h) c₁) := inferInstance
  have pullback_fst_surj : AlgebraicGeometry.Surjective (Limits.pullback.fst (c₂ ≫ h) c₁) := inferInstance
  have hw : morphism_respects_complexes h (s₁.pullback_koszul_complex h) s₁ :=
    pullback_sequence_relation s₁ h
  refine (morphism_respects_complexes.weak_morphism_implies_morphism hw).lift_equiv_trans ?_
  have hu : morphism_respects_complexes (c₂ ≫ h) (s₁.pullback_koszul_complex (c₂ ≫ h)) s₁ :=
    pullback_sequence_relation s₁ (c₂ ≫ h)
  have hu' : morphism_respects_complexes c₂ (s₁.pullback_koszul_complex (c₂ ≫ h)) (s₁.pullback_koszul_complex h) :=
    hu.specialization_composition_flat
  have boolean_component_weight : morphism_respects_complexes (Limits.pullback.fst (c₂ ≫ h) c₁)
      ((s₁.pullback_koszul_complex (c₂ ≫ h)).pullback_koszul_complex (Limits.pullback.fst (c₂ ≫ h) c₁))
      (s₁.pullback_koszul_complex (c₂ ≫ h)) := pullback_sequence_relation _ _
  have global_presentation_existence_conjecture_trivial : morphism_respects_complexes (Limits.pullback.fst (c₂ ≫ h) c₁)
      (t₂.pullback_koszul_complex (Limits.pullback.fst (c₂ ≫ h) c₁)) t₂ :=
    pullback_sequence_relation _ _
  have hv1 : morphism_respects_complexes (Limits.pullback.snd (c₂ ≫ h) c₁)
      (t₁.pullback_koszul_complex (Limits.pullback.snd (c₂ ≫ h) c₁)) t₁ :=
    pullback_sequence_relation _ _
  have e1 : morphism_respects_complexes (Limits.pullback.snd (c₂ ≫ h) c₁ ≫ c₁)
      ((s₁.pullback_koszul_complex (c₂ ≫ h)).pullback_koszul_complex (Limits.pullback.fst (c₂ ≫ h) c₁)) s₁ :=
    (boolean_component_weight.comp hu).specialization_congr_morphism Limits.pullback.condition
  have e2 : morphism_respects_complexes (Limits.pullback.snd (c₂ ≫ h) c₁ ≫ c₁)
      (t₁.pullback_koszul_complex (Limits.pullback.snd (c₂ ≫ h) c₁)) s₁ := hv1.comp hd₁
  have eval_rename_sum_inr_eq_aeval_map : ((s₁.pullback_koszul_complex (c₂ ≫ h)).pullback_koszul_complex
      (Limits.pullback.fst (c₂ ≫ h) c₁)).filtration_isomorphic
      (t₁.pullback_koszul_complex (Limits.pullback.snd (c₂ ≫ h) c₁)) := e1.unique_2 e2
  have hmid : (s₁.pullback_koszul_complex (c₂ ≫ h)).cover_refinement.filtration_isomorphic t₂.cover_refinement :=
    morphism_respects_complexes.pair_growth_function boolean_component_weight.cover_refinement global_presentation_existence_conjecture_trivial.cover_refinement
      ((eval_rename_sum_inr_eq_aeval_map.cover_refinement).trans (hcomp _ _ global_presentation_existence_conjecture_trivial hv1).symm)
  have hfin : (s₁.pullback_koszul_complex h).cover_refinement.filtration_isomorphic s₂.cover_refinement :=
    morphism_respects_complexes.pair_growth_function hu'.cover_refinement hd₂.cover_refinement hmid
  exact hfin.trans (blowup_sequence.cover_refinement_exists s₂
    (fun i hi => hd₂.center_ne_top_preserved_under_map right_ne_zero i hi))

private theorem pullback_smooth_surjective {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Smooth h]
    {C₁ C₂ : Scheme.{u}} (c₁ : C₁ ⟶ X) (c₂ : C₂ ⟶ Y)
    [AlgebraicGeometry.Smooth c₁] [AlgebraicGeometry.Smooth c₂]
    [AlgebraicGeometry.Surjective c₁] :
    AlgebraicGeometry.Smooth (Limits.pullback.fst (c₂ ≫ h) c₁) ∧
      AlgebraicGeometry.Smooth (Limits.pullback.snd (c₂ ≫ h) c₁) ∧
        AlgebraicGeometry.Surjective (Limits.pullback.fst (c₂ ≫ h) c₁) := by
  have hcc : AlgebraicGeometry.Smooth (c₂ ≫ h) := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private theorem boundary_via_restriction (S : torsion_data.{u}) {X' : Scheme.{u}}
    (q : X' ⟶ S.scheme) :
    blowup_along_filtered_boundary S q = divisor_cover_construction.remove_top_boundary (S.pullback_structure X' (q ≫ S.stratum_inclusion) q) :=
  (boundary_boundary_eq_self_boundary (S.pullback_structure X' (q ≫ S.stratum_inclusion) q)).symm

private theorem non_top_boundary_transfer {S₁ S₂ : torsion_data.{u}} (hS : S₁ = S₂)
    (hb : ∀ D ∈ S₁.boundary, D ≠ ⊤) : ∀ D ∈ S₂.boundary, D ≠ ⊤ := by
  subst hS
  exact hb

private theorem boundary_non_top_preserved (S : torsion_data.{u}) (boolean_component_weight : S.good_hypotheses)
    [AlgebraicGeometry.Surjective (atlas_tower_lift_construction.atlas_transition_morphism S boolean_component_weight)]
    (hb : ∀ D ∈ S.boundary, D ≠ ⊤) :
    ∀ D ∈ (atlas_tower_lift_construction.atlas_chart_object S boolean_component_weight).boundary, D ≠ ⊤ := by
  refine non_top_boundary_transfer (open_cover_pullback.affine_cover_decomposition S boolean_component_weight).symm ?_
  intro D hD
  have local_cont_diff_congruence_2 : D ∈ List.map (fun D₀ : S.scheme.IdealSheafData =>
      D₀.comap (atlas_tower_lift_construction.atlas_transition_morphism S boolean_component_weight)) S.boundary := hD
  obtain ⟨D₀, h_eventually_2, rfl⟩ := List.mem_map.1 local_cont_diff_congruence_2
  exact (comap_ideal_sheaf_surjective_neq_top (atlas_tower_lift_construction.atlas_transition_morphism S boolean_component_weight) D₀).2 (hb D₀ h_eventually_2)

private theorem multiplicity_bound_preserved (h_inductive_hyp_2 : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u})
    (horder : invariant_preservation_property.{u}) (S : torsion_data.{u}) (boolean_component_weight : S.good_hypotheses)
    (add_order_eq_n : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (hmax : ideal_sheaf_bounded_and_nonvanishing S.ideal S.mult) :
    ∀ x : ↥(atlas_tower_lift_construction.atlas_chart_object S boolean_component_weight).scheme,
      ideal_sheaf_order (atlas_tower_lift_construction.atlas_chart_object S boolean_component_weight).ideal x
        ≤ ((atlas_tower_lift_construction.atlas_chart_object S boolean_component_weight).mult : ℕ∞) := by
  have cone_satisfaction := atlas_tower_lift_construction.constructed_derivative_bound_satisfies_property S boolean_component_weight (h_inductive_hyp_2.ih_for_resolution S boolean_component_weight add_order_eq_n)
  have h_s_c_ne_zero : (atlas_tower_lift_construction.atlas_chart_object S boolean_component_weight).good_hypotheses :=
    h_inductive_hyp_2.h_inductive_hypothesis S boolean_component_weight add_order_eq_n cone_satisfaction
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth S.stratum_inclusion := boolean_component_weight.smooth
  have hft : AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion := boolean_component_weight.locally_finite_type_13
  have hcz : CharZero S.base := boolean_component_weight.charZero
  have h_noetherian_adjoin : IsNoetherianRing S.base := inferInstance
  have h_smooth_atlas : AlgebraicGeometry.Smooth (atlas_tower_lift_construction.atlas_transition_morphism S boolean_component_weight) :=
    atlas_tower_lift_construction.atlas_transition_smooth S boolean_component_weight
  have hs : 1 ≤ atlas_tower_lift_construction.multiplicity_index S := h_s_c_ne_zero.one_le_mult
  have h_extension_5 : ideal_sheaf_bounded_by (atlas_tower_lift_construction.ideal_sup_weighted_product S boolean_component_weight) (atlas_tower_lift_construction.multiplicity_index S) :=
    horder.invariant_preservation_second S.base S.scheme S.stratum_inclusion S.ideal S.mult boolean_component_weight.one_le_mult hmax
      (atlas_tower_lift_construction.multiplicity_index S) hs
  have h_ideal_sheaf_order : ∀ y : ↥S.scheme, ideal_sheaf_order (atlas_tower_lift_construction.ideal_sup_weighted_product S boolean_component_weight) y
      ≤ ((atlas_tower_lift_construction.multiplicity_index S : ℕ) : ℕ∞) := h_extension_5
  intro x
  show ideal_sheaf_order ((atlas_tower_lift_construction.ideal_sup_weighted_product S boolean_component_weight).comap (atlas_tower_lift_construction.atlas_transition_morphism S boolean_component_weight)) x
      ≤ ((atlas_tower_lift_construction.multiplicity_index S : ℕ) : ℕ∞)
  rw [smooth_comap_ideal_sheaf_stalk_eq S.base S.stratum_inclusion (atlas_tower_lift_construction.atlas_transition_morphism S boolean_component_weight)
    (atlas_tower_lift_construction.ideal_sup_weighted_product S boolean_component_weight) x]
  exact h_ideal_sheaf_order _

private theorem smooth_map_preserves_relation
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (hshift : concatenation_compatibility P A)
    (h_inductive_hyp_2 : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u}) (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u})
    (h_one_le_mul : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_2.{u})
    (h_sieve_bound_2 : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_3.{u})
    (h_deriv_formula : stratification_lift_equality hinv P A) (htv : preserved_prop.{u})
    (S₁ S₂ : torsion_data.{u}) (hv₁ : S₁.good_hypotheses) (hv₂ : S₂.good_hypotheses)
    (hP₁ : P S₁.dim) (hP₂ : P S₂.dim)
    (h_ideal_sheaf_bound : ∀ x : ↥S₁.scheme, ideal_sheaf_order S₁.ideal x ≤ (S₁.mult : ℕ∞))
    (h_ideal_bound : ∀ x : ↥S₂.scheme, ideal_sheaf_order S₂.ideal x ≤ (S₂.mult : ℕ∞))
    (ideal_sheaf_nonempty : (ideal_sheaf_vanishing_set S₁.ideal S₁.mult).Nonempty)
    (vanishing_nonempty_2 : (ideal_sheaf_vanishing_set S₂.ideal S₂.mult).Nonempty)
    (h_boundary_ne_top_4 : ∀ D ∈ S₁.boundary, D ≠ ⊤) (h_boundary_ne_top : ∀ D ∈ S₂.boundary, D ≠ ⊤)
    (h_surjective_2 : AlgebraicGeometry.Surjective (atlas_tower_lift_construction.atlas_transition_morphism S₁ hv₁))
    (surjective_morphism : AlgebraicGeometry.Surjective (atlas_tower_lift_construction.atlas_transition_morphism S₂ hv₂))
    (h_chart_map : ∀ x : ↥(atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).scheme,
      ideal_sheaf_order (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).ideal x
        ≤ ((atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).mult : ℕ∞))
    (h_chart_prop : ∀ x : ↥(atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).scheme,
      ideal_sheaf_order (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).ideal x
        ≤ ((atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).mult : ℕ∞))
    {Q : Scheme.{u}}
    (π₁ : Q ⟶ (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).scheme)
    (π₂ : Q ⟶ (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).scheme)
    (h_smooth_pi1 : AlgebraicGeometry.Smooth π₁) (h_smooth_pi2 : AlgebraicGeometry.Smooth π₂)
    (h_blowup_2 : blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂) π₂
      = blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁)
    (hqc : AlgebraicGeometry.QuasiCompact
      (π₁ ≫ (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).stratum_inclusion))
    (hdim : (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).dim ≤ S₂.dim)
    (v v' : blowup_sequence Q)
    (h_mul_self_sqrt : morphism_respects_complexes π₂ v
      (atlas_tower_lift_construction.pullback_state S₂ hv₂ hinv (constant_family_selector A S₂)).to_sphereLike)
    (hvv' : morphism_respects_complexes π₁ v'
      (atlas_tower_lift_construction.pullback_state S₁ hv₁ hinv (constant_family_selector A S₁)).to_sphereLike) :
    v.cover_refinement.filtration_isomorphic v'.cover_refinement := by
  have := hqc
  have := h_surjective_2
  have := surjective_morphism
  have := h_smooth_pi1
  have := h_smooth_pi2
  have deriv_bound := atlas_tower_lift_construction.constructed_derivative_bound_satisfies_property S₁ hv₁ (h_inductive_hyp_2.ih_for_resolution S₁ hv₁ h_ideal_sheaf_bound)
  have derivative_bound_property := atlas_tower_lift_construction.constructed_derivative_bound_satisfies_property S₂ hv₂ (h_inductive_hyp_2.ih_for_resolution S₂ hv₂ h_ideal_bound)
  have chart_good_hyp : (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).good_hypotheses :=
    h_inductive_hyp_2.h_inductive_hypothesis S₁ hv₁ h_ideal_sheaf_bound deriv_bound
  have chart_good_hypotheses : (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).good_hypotheses :=
    h_inductive_hyp_2.h_inductive_hypothesis S₂ hv₂ h_ideal_bound derivative_bound_property
  have : AlgebraicGeometry.Smooth (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).stratum_inclusion := chart_good_hyp.smooth
  have : AlgebraicGeometry.Smooth (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).stratum_inclusion := chart_good_hypotheses.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType
      (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).stratum_inclusion := chart_good_hyp.locally_finite_type_13
  have : AlgebraicGeometry.LocallyOfFiniteType
      (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).stratum_inclusion := chart_good_hypotheses.locally_finite_type_13
  have : CharZero (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).base := chart_good_hyp.charZero
  have : CharZero (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).base := chart_good_hypotheses.charZero
  have hm₁ : 1 ≤ (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).mult := chart_good_hyp.one_le_mult
  have hm₂ : 1 ≤ (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).mult := chart_good_hypotheses.one_le_mult
  have h_dim_le_3 : (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).dim ≤ S₁.dim :=
    h_inductive_hyp_2.restricted_scheme_dim_le_total S₁ hv₁
  have h_chart_dim_le : (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).dim ≤ S₂.dim :=
    h_inductive_hyp_2.restricted_scheme_dim_le_total S₂ hv₂
  have h_finite_type_4 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).stratum_inclusion],
      ideal_sheaf_local_covering_condition (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).base
        (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).stratum_inclusion
        (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).ideal
        (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).mult
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data S₁ hv₁) := by
    intro _inst
    exact h_inductive_hyp_2.resolution_hypothesis_4 S₁ hv₁ deriv_bound
  have h_finite_type_5 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).stratum_inclusion],
      ideal_sheaf_local_covering_condition (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).base
        (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).stratum_inclusion
        (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).ideal
        (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).mult
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂) := by
    intro _inst
    exact h_inductive_hyp_2.resolution_hypothesis_4 S₂ hv₂ derivative_bound_property
  have tale_covering_holds : tale_covering_condition (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).stratum_inclusion
      [atlas_tower_lift_construction.atlas_ideal_sheaf_data S₁ hv₁] := h_inductive_hyp_2.resolution_hypothesis_6 S₁ hv₁ deriv_bound
  have h_covering_cond_3 : tale_covering_condition (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).stratum_inclusion
      [atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂] := h_inductive_hyp_2.resolution_hypothesis_6 S₂ hv₂ derivative_bound_property
  have boundary_ne_top : ∀ D ∈ (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).boundary, D ≠ ⊤ :=
    boundary_non_top_preserved S₁ hv₁ h_boundary_ne_top_4
  have h_boundary_ne : ∀ D ∈ (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).boundary, D ≠ ⊤ :=
    boundary_non_top_preserved S₂ hv₂ h_boundary_ne_top
  have h_pullback_structure : ((atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).pullback_structure Q
      (π₁ ≫ (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).stratum_inclusion) π₁).good_hypotheses :=
    opaque_X_property_from_group_data.ih_2 (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) chart_good_hyp Q
      (π₁ ≫ (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).stratum_inclusion) π₁ rfl
  have h_good_hypotheses_11 : (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).good_hypotheses := by
    rw [boundary_via_restriction]
    exact htv _ h_pullback_structure
  have h_good_hypotheses_8 : (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂) π₂).good_hypotheses := by
    rw [h_blowup_2]
    exact h_good_hypotheses_11
  have boundary_dim_le_n_2 : (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂) π₂).dim ≤ S₂.dim := by
    rw [h_blowup_2]
    exact hdim
  have h_blowup_prop : ∀ x : ↥(blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).scheme,
      ideal_sheaf_order (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).ideal x
        ≤ ((blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).mult : ℕ∞) :=
    fun x => boundary_resolution_invariance.ideal_multiplicity_preserved_under_smooth_pullback (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁ chart_good_hyp h_chart_map x
  have locally_finite_type_4 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).stratum_inclusion],
      ideal_sheaf_local_covering_condition (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).base
        (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).stratum_inclusion
        (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).ideal
        (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).mult
        ((atlas_tower_lift_construction.atlas_ideal_sheaf_data S₁ hv₁).comap π₁) := by
    intro inst
    have : AlgebraicGeometry.LocallyOfFiniteType
        (π₁ ≫ (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).stratum_inclusion) := inst
    exact h_sieve_bound_2 (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).base
      (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).scheme (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).stratum_inclusion
      Q π₁ (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).ideal (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).mult
      hm₁ (atlas_tower_lift_construction.atlas_ideal_sheaf_data S₁ hv₁) h_finite_type_4
  have h_locally_finite_type_20 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂) π₂).stratum_inclusion],
      ideal_sheaf_local_covering_condition (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂) π₂).base
        (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂) π₂).stratum_inclusion
        (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂) π₂).ideal
        (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂) π₂).mult
        ((atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂).comap π₂) := by
    intro inst
    have : AlgebraicGeometry.LocallyOfFiniteType
        (π₂ ≫ (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).stratum_inclusion) := inst
    exact h_sieve_bound_2 (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).base
      (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).scheme (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).stratum_inclusion
      Q π₂ (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).ideal (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).mult
      hm₂ (atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂) h_finite_type_5
  have tale_covering_2 : tale_covering_condition (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).stratum_inclusion
      [(atlas_tower_lift_construction.atlas_ideal_sheaf_data S₁ hv₁).comap π₁] :=
    smooth_pullback_singleton_ideal_sheaf (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁).stratum_inclusion π₁
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data S₁ hv₁) tale_covering_holds
  have h_tale_covering : tale_covering_condition (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂) π₂).stratum_inclusion
      [(atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂).comap π₂] :=
    smooth_pullback_singleton_ideal_sheaf (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂).stratum_inclusion π₂
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂) h_covering_cond_3
  have hA : stratification_lift π₁
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv S₂ (constant_family_selector A S₂)
        (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁)
        ((atlas_tower_lift_construction.atlas_ideal_sheaf_data S₁ hv₁).comap π₁)).to_ideal_sheaf_data.toblowup_sequence
      (atlas_tower_lift_construction.pullback_state S₁ hv₁ hinv (constant_family_selector A S₁)).to_sphereLike :=
    h_deriv_formula h_inductive_hyp_2 opaque_X_property_from_group_data h_one_le_mul h_sieve_bound_2 hmono B hspec hshift S₁ S₂ hP₁ hP₂
      (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) chart_good_hyp h_chart_map h_dim_le_3
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data S₁ hv₁) h_finite_type_4 tale_covering_holds boundary_ne_top π₁ h_good_hypotheses_11 hdim locally_finite_type_4 tale_covering_2
  have hB : stratification_lift π₂
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv S₂ (constant_family_selector A S₂)
        (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂) π₂)
        ((atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂).comap π₂)).to_ideal_sheaf_data.toblowup_sequence
      (atlas_tower_lift_construction.pullback_state S₂ hv₂ hinv (constant_family_selector A S₂)).to_sphereLike :=
    h_deriv_formula h_inductive_hyp_2 opaque_X_property_from_group_data h_one_le_mul h_sieve_bound_2 hmono B hspec hshift S₂ S₂ hP₂ hP₂
      (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂) chart_good_hypotheses h_chart_prop h_chart_dim_le
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂) h_finite_type_5 h_covering_cond_3 h_boundary_ne π₂ h_good_hypotheses_8 boundary_dim_le_n_2 h_locally_finite_type_20 h_tale_covering
  have hu : (divisor_cover_construction.boundary_with_ideal_sheaf hinv S₂ (constant_family_selector A S₂)
        (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂) π₂)
        ((atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂).comap π₂)).to_ideal_sheaf_data.toblowup_sequence
      = (divisor_cover_construction.boundary_with_ideal_sheaf hinv S₂ (constant_family_selector A S₂)
        (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁)
        ((atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂).comap π₂)).to_ideal_sheaf_data.toblowup_sequence :=
    eq_of_heq (heq_under_scheme_eq hinv S₂ (constant_family_selector A S₂) h_blowup_2
      ((atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂).comap π₂)
      ((atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂).comap π₂) HEq.rfl)
  have h_tale_covering_3 : tale_covering_condition (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).stratum_inclusion
      [(atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂).comap π₂] :=
    ideal_sheaf_data_transport_list h_blowup_2.symm
      [(atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂).comap π₂]
      [(atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂).comap π₂] HEq.rfl h_tale_covering
  have loc_finite_type_2 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).stratum_inclusion],
      ideal_sheaf_local_covering_condition (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).base
        (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).stratum_inclusion
        (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).ideal
        (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁).mult
        ((atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂).comap π₂) := by
    intro inst
    have h_lft : AlgebraicGeometry.LocallyOfFiniteType
        (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₂ hv₂) π₂).stratum_inclusion := by
      rw [h_blowup_2]
      exact inst
    exact ideal_sheaf_data_transport_single h_blowup_2.symm inst h_lft
      ((atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂).comap π₂)
      ((atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂).comap π₂) HEq.rfl (@h_locally_finite_type_20 h_lft)
  have hmid : (divisor_cover_construction.boundary_with_ideal_sheaf hinv S₂ (constant_family_selector A S₂)
        (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁)
        ((atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂).comap π₂)).to_ideal_sheaf_data.toblowup_sequence.filtration_isomorphic
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv S₂ (constant_family_selector A S₂)
        (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁)
        ((atlas_tower_lift_construction.atlas_ideal_sheaf_data S₁ hv₁).comap π₁)).to_ideal_sheaf_data.toblowup_sequence :=
    blowup_construction_well_defined hinv P hmono A B hspec hshift h_inductive_hyp_2
      opaque_X_property_from_group_data h_one_le_mul h_sieve_bound_2
      S₂ hP₂ (blowup_along_filtered_boundary (atlas_tower_lift_construction.atlas_chart_object S₁ hv₁) π₁) h_good_hypotheses_11 h_blowup_prop hdim
      ((atlas_tower_lift_construction.atlas_ideal_sheaf_data S₂ hv₂).comap π₂)
      ((atlas_tower_lift_construction.atlas_ideal_sheaf_data S₁ hv₁).comap π₁)
      loc_finite_type_2 h_tale_covering_3 locally_finite_type_4 tale_covering_2
  have e₂ := stratification_lift.lift_equiv_unique h_mul_self_sqrt.weak_morphism_implies_morphism hB
  have e₁ := stratification_lift.lift_equiv_unique hvv'.weak_morphism_implies_morphism hA
  rw [hu] at e₂
  exact e₂.trans (hmid.trans e₁.symm)

theorem smooth_flat_pullback_relation
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (hshift : concatenation_compatibility P A)
    (h_inductive_hyp_2 : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u}) (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u})
    (h_one_le_mul : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_2.{u})
    (h_sieve_bound_2 : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_3.{u})
    (h_deriv_formula : stratification_lift_equality hinv P A) (h_homogeneous_in_set : base_case_condition_blowup_boundary_convergence hinv P A)
    (approximation_bound_transfer : inductive_hypothesis_for_resolution hinv P A) (h_half_dim : boundary_condition_prop hinv P A)
    (hff : surjective_flat_prop.{u} P) (htv : preserved_prop.{u}) (htm : boundary_transfer_prop_blowup_boundary_convergence.{u})
    (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses) (hP : P T.dim)
    (add_order_eq_n : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    {Y : Scheme.{u}} (dehydrate_polynomial : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Flat h]
    (hq : h ≫ T.stratum_inclusion = dehydrate_polynomial)
    (E' : List Y.IdealSheafData)
    (hE : torsion_data.equivalent_non_top (T.pullback_structure Y dehydrate_polynomial h).boundary E')
    (hv' : ((T.pullback_structure Y dehydrate_polynomial h).set_boundary E').good_hypotheses)
    (hP' : P ((T.pullback_structure Y dehydrate_polynomial h).set_boundary E').dim)
    (good_hypotheses_12 : (divisor_cover_construction.remove_top_boundary T).good_hypotheses)
    (good_hypotheses_10 : (blowup_with_extra_ideals T dehydrate_polynomial h E').good_hypotheses)
    (hqc : AlgebraicGeometry.QuasiCompact
      (Limits.pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10 ≫ h)
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) ≫
        (atlas_tower_lift_construction.atlas_chart_object (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12).stratum_inclusion))
    (h_dim_2 : scheme_dim
        (Limits.pullback (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10 ≫ h)
          (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)) ≤
      (T.pullback_structure Y dehydrate_polynomial h).dim) :
    stratification_lift h
      (apply_inverse_to_family hinv A ((T.pullback_structure Y dehydrate_polynomial h).set_boundary E')).toblowup_sequence
      (apply_inverse_to_family hinv A T).toblowup_sequence := by
  have horder : invariant_preservation_property.{u} :=
    h_inductive_hyp_2.resolution_hypothesis_7.invariant_preservation_property_proof
  have h_ideal_bound : ∀ x : ↥((T.pullback_structure Y dehydrate_polynomial h).set_boundary E').scheme,
      ideal_sheaf_order ((T.pullback_structure Y dehydrate_polynomial h).set_boundary E').ideal x
        ≤ ((((T.pullback_structure Y dehydrate_polynomial h).set_boundary E').mult : ℕ) : ℕ∞) :=
    fun x => boundary_resolution_invariance.ideal_multiplicity_preserved_under_smooth_pullback T h boolean_component_weight add_order_eq_n x
  by_cases h_vanishing_cases : ideal_sheaf_vanishing_set (T.ideal.comap h) T.mult = (∅ : Set ↥Y)
  · have erase_idx_len :
        (apply_inverse_to_family hinv A ((T.pullback_structure Y dehydrate_polynomial h).set_boundary E')).toblowup_sequence.length = 0 :=
      empty_vanishing_implies_zero_length hinv P A _ hv' hP' h_ideal_bound h_vanishing_cases
    by_cases sheaf_vanishes : ideal_sheaf_vanishing_set T.ideal T.mult = (∅ : Set ↥T.scheme)
    · exact stratification_lift_empty_length h _ _ erase_idx_len
        (empty_vanishing_implies_zero_length hinv P A T boolean_component_weight hP add_order_eq_n sheaf_vanishes)
    · exact h_homogeneous_in_set T ⟨hP, add_order_eq_n, Set.nonempty_iff_ne_empty.mpr sheaf_vanishes, boolean_component_weight⟩ h _ erase_idx_len h_vanishing_cases
  · have h_nonempty_4 : (ideal_sheaf_vanishing_set (T.ideal.comap h) T.mult).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr h_vanishing_cases
    have h_vanishing_nonempty_3 : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro house_zero_eq_zero_house_function_and_theta_polynomials
      exact h_vanishing_cases (smooth_comap_ideal_empty T boolean_component_weight h house_zero_eq_zero_house_function_and_theta_polynomials)
    have h_valuation_bounds_5 : valid_induction_hypothesis P T := ⟨hP, add_order_eq_n, h_vanishing_nonempty_3, boolean_component_weight⟩
    have valuation_bounds_3 : valid_induction_hypothesis P ((T.pullback_structure Y dehydrate_polynomial h).set_boundary E') := ⟨hP', h_ideal_bound, h_nonempty_4, hv'⟩
    obtain ⟨d₁, hd₁, he₁⟩ := existence_of_compatible_divisor approximation_bound_transfer h_half_dim htv htm T h_valuation_bounds_5
    obtain ⟨d₂, hd₂, he₂⟩ := existence_of_compatible_divisor approximation_bound_transfer h_half_dim htv htm
      ((T.pullback_structure Y dehydrate_polynomial h).set_boundary E') valuation_bounds_3
    have remove_top_boundary_2 : divisor_cover_construction.remove_top_boundary ((T.pullback_structure Y dehydrate_polynomial h).set_boundary E')
        = blowup_with_extra_ideals T dehydrate_polynomial h E' :=
      (boundary_boundary_eq_self_boundary ((T.pullback_structure Y dehydrate_polynomial h).set_boundary E')).trans rfl
    have h_quadratic_bounds : valid_induction_hypothesis P (divisor_cover_construction.remove_top_boundary T) := h_valuation_bounds_5.ideal_sheaf_data_top_eq_top htv
    have h_valuation_bounds_2 : valid_induction_hypothesis P (blowup_with_extra_ideals T dehydrate_polynomial h E') :=
      predicate_transfer_across_eq remove_top_boundary_2 (valuation_bounds_3.ideal_sheaf_data_top_eq_top htv)
    have h_respects_complexes_2 : morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)
        (atlas_tower_lift_construction.pullback_state (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12 hinv
          (constant_family_selector A (divisor_cover_construction.remove_top_boundary T))).to_sphereLike d₁.to_sphereLike := hd₁
    have h_morphism_respects_4 : morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10)
        (atlas_tower_lift_construction.pullback_state (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10 hinv
          (constant_family_selector A (blowup_with_extra_ideals T dehydrate_polynomial h E'))).to_sphereLike d₂.to_sphereLike :=
      eq_transfer_across_triples hinv A remove_top_boundary_2 ((valuation_bounds_3.ideal_sheaf_data_top_eq_top htv).valid) good_hypotheses_10 d₂ d₂
        HEq.rfl hd₂
    have h_flat_3 : AlgebraicGeometry.Flat
        (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) :=
      (hff (divisor_cover_construction.remove_top_boundary T) h_quadratic_bounds).2
    have h_surjective_8 : AlgebraicGeometry.Surjective
        (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) :=
      (hff (divisor_cover_construction.remove_top_boundary T) h_quadratic_bounds).1
    have h_flat : AlgebraicGeometry.Flat
        (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10) :=
      (hff (blowup_with_extra_ideals T dehydrate_polynomial h E') h_valuation_bounds_2).2
    have alg_geom_surjective : AlgebraicGeometry.Surjective
        (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10) :=
      (hff (blowup_with_extra_ideals T dehydrate_polynomial h E') h_valuation_bounds_2).1
    have right_ne_zero : ∀ i, i < (atlas_tower_lift_construction.pullback_state (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10 hinv
          (constant_family_selector A (blowup_with_extra_ideals T dehydrate_polynomial h E'))).to_sphereLike.length →
        (atlas_tower_lift_construction.pullback_state (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10 hinv
          (constant_family_selector A (blowup_with_extra_ideals T dehydrate_polynomial h E'))).to_sphereLike.center i ≠ ⊤ :=
      fun i hi => approximation_bound_transfer.boundary_centers_not_top (blowup_with_extra_ideals T dehydrate_polynomial h E') h_valuation_bounds_2 i hi
    have h_smooth_21 : AlgebraicGeometry.Smooth
        (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12) :=
      atlas_tower_lift_construction.atlas_transition_smooth _ good_hypotheses_12
    have h_smooth_19 : AlgebraicGeometry.Smooth
        (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10) :=
      atlas_tower_lift_construction.atlas_transition_smooth _ good_hypotheses_10
    have h_smooth_surjective := @pullback_smooth_surjective T.scheme Y h ‹AlgebraicGeometry.Smooth h› _ _
      (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)
      (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10)
      h_smooth_21 h_smooth_19 h_surjective_8
    have h_boundary_ne_top_3 : ∀ D ∈ (divisor_cover_construction.remove_top_boundary T).boundary, D ≠ ⊤ :=
      non_top_boundary_transfer (boundary_boundary_eq_self_boundary T).symm
        (fun D hD => boundary_elements_non_top T.boundary D hD)
    have boundary_ne_top_3 : ∀ D ∈ (blowup_with_extra_ideals T dehydrate_polynomial h E').boundary, D ≠ ⊤ :=
      fun D hD => boundary_elements_non_top E' D hD
    have h_is_local_max : ideal_sheaf_bounded_and_nonvanishing (divisor_cover_construction.remove_top_boundary T).ideal (divisor_cover_construction.remove_top_boundary T).mult :=
      ⟨h_quadratic_bounds.invariant_preservation_second, h_quadratic_bounds.vanishing_set_nonempty⟩
    have h_symplectic_group : ideal_sheaf_bounded_and_nonvanishing (blowup_with_extra_ideals T dehydrate_polynomial h E').ideal
        (blowup_with_extra_ideals T dehydrate_polynomial h E').mult :=
      ⟨h_valuation_bounds_2.invariant_preservation_second, h_valuation_bounds_2.vanishing_set_nonempty⟩
    have h_chart_map := multiplicity_bound_preserved h_inductive_hyp_2 horder (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12 add_order_eq_n h_is_local_max
    have h_chart_prop := multiplicity_bound_preserved h_inductive_hyp_2 horder (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10
      h_ideal_bound h_symplectic_group
    have h_blowup_2 := @pullback_projection_comm T Y dehydrate_polynomial h ‹AlgebraicGeometry.Smooth h› hq E' hE
      good_hypotheses_12 good_hypotheses_10 alg_geom_surjective h_smooth_surjective.2.2
    rw [he₁, he₂]
    refine smooth_map_composition h
      (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12)
      (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10)
      h_flat_3 h_surjective_8 h_flat alg_geom_surjective
      (atlas_tower_lift_construction.pullback_state (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12 hinv
        (constant_family_selector A (divisor_cover_construction.remove_top_boundary T))).to_sphereLike
      (atlas_tower_lift_construction.pullback_state (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10 hinv
        (constant_family_selector A (blowup_with_extra_ideals T dehydrate_polynomial h E'))).to_sphereLike
      d₁.to_sphereLike d₂.to_sphereLike h_respects_complexes_2 h_morphism_respects_4 right_ne_zero ?_
    intro v v' h_mul_self_sqrt hvv'
    exact smooth_map_preserves_relation hinv P hmono A B hspec hshift h_inductive_hyp_2 opaque_X_property_from_group_data h_one_le_mul h_sieve_bound_2 h_deriv_formula htv
      (divisor_cover_construction.remove_top_boundary T) (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_12 good_hypotheses_10 hP hP'
      add_order_eq_n h_ideal_bound h_quadratic_bounds.vanishing_set_nonempty h_valuation_bounds_2.vanishing_set_nonempty h_boundary_ne_top_3 boundary_ne_top_3
      h_surjective_8 alg_geom_surjective h_chart_map h_chart_prop
      (Limits.pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10 ≫ h)
        (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12))
      (Limits.pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (blowup_with_extra_ideals T dehydrate_polynomial h E') good_hypotheses_10 ≫ h)
        (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) good_hypotheses_12))
      h_smooth_surjective.2.1 h_smooth_surjective.1 h_blowup_2 hqc h_dim_2 v v' h_mul_self_sqrt hvv'

end blowup_boundary_convergence

end ideal_sheaf_smooth_resolution

end
