import Mathlib
import Background.blowup_factorization
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_7
import Background.ideal_order_pullback_bound
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.pullback_naturality
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.resolution_sheaf_data
import Background.ideal_sheaf_resolution
import Background.scheme_cech_nerve_base
import Background.diagram_morphism_tower
import Background.tow_structure_preserved
import Background.monomial_ideal_ordering
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.iso_comap_blowup
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace chain_ideal_membership

private theorem chain_ideal_membership_preserved {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : tower_with_ideal_data p I m E) (hm : 1 ≤ m)
    (eval_homogeneous_scaling_integral_nullstellensatz : ∀ i, i ≤ s.length → AlgebraicGeometry.Smooth (tower_with_ideal_data.composed_projection s i))
    (hno : ∀ i, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.blowup_sequence_term i))
    (i : ℕ) (hi : i < s.length) (z : s.blowup_sequence_term (i + 1))
    (hz : z ∈ ideal_sheaf_vanishing_set (s.ideal (i + 1)) m) :
    (s.blowup_sequence_step i) z ∈ ideal_sheaf_vanishing_set (s.ideal i) m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm).symm⟩
  have := eval_homogeneous_scaling_integral_nullstellensatz i hi.le
  have := hno (i + 1) hi
  have h_regular_embedding_2 : locally_generated_by_chart (tower_with_ideal_data.composed_projection s i) (s.center i) (s.boundary i) := by
    rw [tower_with_ideal_data.composed_projection_unfold]
    exact s.boundary_chart_satisfies_condition i hi
  have add_order_eq_n_2 : (↑(s.center i).support : Set (s.blowup_sequence_term i)) ⊆ ideal_sheaf_vanishing_set (s.ideal i) n :=
    (s.h_tower_cond i hi).trans
      (ideal_sheaf_vanishing_antitone (s.ideal i) (Nat.le_succ n))
  have hI : s.ideal i ≤ s.center i ^ n :=
    smooth_ideal_power_from_list (tower_with_ideal_data.composed_projection s i) (s.center i) (s.ideal i)
      (s.boundary i) h_regular_embedding_2 n add_order_eq_n_2
  have hpb : normalized_blowup (s.blowup_sequence_step i) (s.center i) := s.cosimplicial_object_succ_center_commutative i hi
  have key := pullback_nonvanishing_locus_subset k
      (tower_with_ideal_data.composed_projection s i) (s.blowup_sequence_step i) (s.center i) (s.boundary i) h_regular_embedding_2 hpb
      (s.ideal i) n hI
  have hmul : ideal_sheaf_data_comap (s.blowup_sequence_step i) (s.center i) ^ n *
      (ideal_sheaf_data_comap (s.blowup_sequence_step i) (s.center i) * s.ideal (i + 1))
      = (s.ideal i).comap (s.blowup_sequence_step i) := by
    rw [← mul_assoc, ← pow_succ]
    exact s.tower_index_bound i hi
  have heq := integral_closure_unique (s.blowup_sequence_step i) (s.center i) (s.ideal i) n hpb hI
      (ideal_sheaf_data_comap (s.blowup_sequence_step i) (s.center i) * s.ideal (i + 1)) hmul
  have hz' : z ∈ ideal_sheaf_vanishing_set
      (ideal_sheaf_data_comap (s.blowup_sequence_step i) (s.center i) * s.ideal (i + 1)) (n + 1) := by
    rw [ideal_sheaf_vanishing_set_mem] at hz ⊢
    exact hz.trans ((self_le_add_left _ _).trans
      (ideal_sheaf_order_mul_le_add (ideal_sheaf_data_comap (s.blowup_sequence_step i) (s.center i))
        (s.ideal (i + 1)) z))
  rw [heq] at hz'
  exact key hz'

private theorem chain_map_preserves_ideal_power {T : torsion_data.{u}} (hV : T.good_hypotheses) (s : T.ultrafilter_limit_homomorphism) :
    ∀ i, i ≤ s.length → ∀ z : s.blowup_sequence_term i,
      z ∈ ideal_sheaf_vanishing_set (s.ideal i) T.mult → (s.stratum_inclusion i) z ∈ ideal_sheaf_vanishing_set T.ideal T.mult := by
  have := hV.charZero
  intro i
  induction i with
  | zero =>
      intro _ z hz
      rw [ideal_zero_comap s, tower_with_ideal_data.tower_iso_zero_at_zero s, nth_level_comap_preimage] at hz
      rw [tower_with_ideal_data.tower_iso_zero_at_zero s]
      exact hz
  | succ i ih =>
      intro hi z hz
      rw [tower_with_ideal_data.tower_succ_base_compatibility]
      refine ih (Nat.le_of_succ_le hi) _ ?_
      exact chain_ideal_membership_preserved s hV.one_le_mult
        (fun j hj => tower_with_ideal_data.strat_morphisms_are_smooth generic_freeness_condition_holds hV s j hj)
        (fun j hj => tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hV s j hj)
        i (Nat.lt_of_succ_le hi) z hz

theorem chain_avoids_empty_preimage
    {T : torsion_data.{u}} (hV : T.good_hypotheses) {Y : Scheme.{u}} (h : Y ⟶ T.scheme)
    (hempty : (⇑h ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult) = ∅) (s : T.ultrafilter_limit_homomorphism) :
    ∀ i < s.length, ∀ z : s.blowup_sequence_term i, z ∈ (s.center i).support →
      ∀ y : Y, h y ≠ (s.stratum_inclusion i) z := by
  intro i hi z hz y hy
  have hz' : z ∈ (↑((s.center i).support) : Set (s.blowup_sequence_term i)) := hz
  have coeff_complex_height_bound : z ∈ ideal_sheaf_vanishing_set (s.ideal i) T.mult := s.h_tower_cond i hi hz'
  have h_zero_locus_prop := chain_map_preserves_ideal_power hV s i hi.le z coeff_complex_height_bound
  rw [← hy] at h_zero_locus_prop
  have hmem : y ∈ (⇑h ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult) := h_zero_locus_prop
  rw [hempty] at hmem
  simp at hmem

theorem flat_empty_preimage_trivial
    {T : torsion_data.{u}} (hV : T.good_hypotheses) {Y : Scheme.{u}} (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Flat h]
    (hempty : (⇑h ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult) = ∅) (s : T.ultrafilter_limit_homomorphism)
    (B' : blowup_sequence Y) (hB' : B'.length = 0) :
    stratification_lift h B' s.toblowup_sequence := by
  have h_forall_lt_length := chain_avoids_empty_preimage hV h hempty s
  refine (covering_data_ideal_sheaf_smooth_resolution.mk_covering_map
      (covering_data_ideal_sheaf_smooth_resolution.flat_lift_chain_map_construction h (scheme_tower.to_diagram s.toblowup_sequence) ?_
        (scheme_tower.to_diagram B') ?_)).covering_data_implies_relation
  · intro i hi z hz y
    rw [scheme_tower.shift_proj_eq_original_proj]
    exact h_forall_lt_length i hi z hz y
  · exact hB'

theorem smooth_inductive_step_empty_ideal
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) (T : torsion_data.{u})
    (hV : T.good_hypotheses) (_hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (_hq : h ≫ T.stratum_inclusion = q) (E' : List Y.IdealSheafData)
    (h_good_hypotheses : ((T.pullback_structure Y q h).set_boundary E').good_hypotheses)
    (_hne : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty)
    (hempty : ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal T.mult = ∅)
    (B' : blowup_sequence Y) (hB' : B'.length = 0) :
    stratification_lift h B' ((build_resolution_data hres).borel_apply_strict L j T).toblowup_sequence := by
  have := hV.charZero
  have := hV.smooth
  have hsub : (⇑h ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult) ⊆ ∅ := by
    intro y hy
    have hy' : y ∈ ideal_sheaf_vanishing_set (T.ideal.comap h) T.mult := by
      rw [smooth_comap_ideal_sheaf_sing_locus_pullback T.base T.stratum_inclusion h T.ideal T.mult]
      exact hy
    have hy2 : y ∈ ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal T.mult := hy'
    rw [hempty] at hy2
    exact hy2
  exact flat_empty_preimage_trivial hV h (Set.subset_empty_iff.mp hsub)
    ((build_resolution_data hres).borel_apply_strict L j T) B' hB'

end chain_ideal_membership

end ideal_sheaf_smooth_resolution

end
