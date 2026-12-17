import Mathlib
import Background.smooth_subscheme_covering
import Background.ideal_sheaf_localization_4
import Background.det_ideal_kahler
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.ideal_sheaf_covering
import Background.ideal_sheaf_lcm_bound
import Background.ideal_sheaf_multiplicity
import Background.closed_immersion_pullback
import Background.ideal_sheaf_pullback_tower
import Background.ideal_sheaf_stalk_iso
import Background.etale_ideal_chain_extension
import Background.ideal_sheaf_immersion
import Background.divisor_cover_construction
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.multiplicity_bound_tower
import Background.scheme_cover_open_immersion
import Background.resolution_singularity_inductive
import Background.generic_freeness_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace inductive_hypothesis_resolution

def smooth_target_property : Prop :=
  ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.stratum_inclusion = q → (T.pullback_structure Y q h).good_hypotheses

theorem smooth_base_change_preserves_property :
    smooth_target_property.{u} ↔
      ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ (Y : Scheme.{u})
        (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
        h ≫ T.stratum_inclusion = q → (T.pullback_structure Y q h).good_hypotheses :=
  Iff.rfl

theorem inductive_hypothesis_bundle_inductive_hypothesis_resolution.ci_implies (ci : inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u}) :
    smooth_target_property.{u} :=
  ci.ih_2

end inductive_hypothesis_resolution

namespace atlas_tower_lift_construction

private theorem power_ideal_support_subset {X : Scheme.{u}} (I : X.IdealSheafData) (s : ℕ) :
    ((I ^ s).support : Set ↥X) ⊆ (I.support : Set ↥X) := by
  intro x hx
  simp only [SetLike.mem_coe] at hx ⊢
  rw [mem_support_iff_stalk_ne_top] at hx ⊢
  intro hI
  refine hx ?_
  rw [stalk_map_pow, hI, Ideal.top_pow]

private theorem list_prod_ideal_power {X : Scheme.{u}} (A : ℕ → X.IdealSheafData) (n s : ℕ) :
    (List.map (fun j => A j ^ (if j = n then s else 0)) (List.range (n + 1))).prod = A n ^ s := by
  have h1 : (List.map (fun j => A j ^ (if j = n then s else 0)) (List.range n)).prod = 1 := by
    refine List.prod_eq_one ?_
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [if_neg (Nat.ne_of_lt hj), pow_zero]
  rw [List.range_succ, List.map_append, List.prod_append, h1, one_mul]
  simp

private theorem exists_larger_ideal_with_power_bound (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (I : X.IdealSheafData) (m s : ℕ) (hm : 1 ≤ m) :
    ∃ J : X.IdealSheafData, I ≤ J ∧ J ^ s ≤ ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨iterated_integral_closure k p n I, le_iterated_integral_closure k p n I, ?_⟩
  have h0 : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0))
      = (n + 1 - n) * (if n = n then s else 0) := by
    refine Finset.sum_eq_single n (fun b _ hb => by simp [hb]) (fun h => ?_)
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h
  have hsum : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0)) = s := by
    rw [h0, if_pos rfl, Nat.add_sub_cancel_left, one_mul]
  have hc : s ≤ ∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0) := hsum.ge
  have h := prod_pow_le_multiplicity_bound k p I (n + 1) s
    (fun j => if j = n then s else 0) hc
  rw [list_prod_ideal_power] at h
  exact h

theorem equals_construction (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses)
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] :
    ideal_sup_weighted_product T boolean_component_weight = ideal_sheaf_smooth_resolution.optimal_ideal_sheaf T.base T.stratum_inclusion T.ideal T.mult :=
  rfl

theorem satisfies_atlas_tower_lift_construction (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses) :
    gen_generic_preservation (ideal_sup_weighted_product T boolean_component_weight) := by
  have := boolean_component_weight.locally_finite_type_13
  obtain ⟨J, hIJ, left_kernel_of_one_minus_eps⟩ :=
    exists_larger_ideal_with_power_bound T.base T.stratum_inclusion T.ideal T.mult (factorial_times_lcm T.mult) boolean_component_weight.one_le_mult
  have hle : J ^ factorial_times_lcm T.mult ≤ ideal_sup_weighted_product T boolean_component_weight := by
    rw [equals_construction T boolean_component_weight, optimal_ideal_sheaf_unfold]
    exact left_kernel_of_one_minus_eps
  have hnz := boolean_component_weight.generic_preservation_2
  rw [ideal_sheaf_avoids_irreducible_components_iff] at hnz ⊢
  intro C hC hsub
  refine hnz C hC ?_
  intro x hx
  have h1 := hsub hx
  have h2 := SetLike.coe_subset_coe.2 (Scheme.IdealSheafData.support_antitone hle) h1
  have h3 := power_ideal_support_subset J (factorial_times_lcm T.mult) h2
  exact SetLike.coe_subset_coe.2 (Scheme.IdealSheafData.support_antitone hIJ) h3

theorem multiplicity_bound_atlas_tower_lift_construction (htf : all_hypotheses_bundle_ideal_sheaf_smooth_resolution.{u}) (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses)
    (add_order_eq_n : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) (x : ↥T.scheme) :
    ideal_sheaf_order (ideal_sup_weighted_product T boolean_component_weight) x ≤ ((multiplicity_index T : ℕ) : ℕ∞) := by
  have := boolean_component_weight.locally_finite_type_13
  have := boolean_component_weight.charZero
  have := boolean_component_weight.smooth
  by_cases hemp : ideal_sheaf_vanishing_set T.ideal T.mult = ∅
  · have htop : ideal_sup_weighted_product T boolean_component_weight = ⊤ := by
      rw [equals_construction T boolean_component_weight]
      exact multiplicity_top_when_empty T.base T.stratum_inclusion T.ideal boolean_component_weight.one_le_mult hemp
    rw [htop, ideal_sheaf_order_top_zero]
    simp
  · have hmax : ideal_sheaf_bounded_and_nonvanishing T.ideal T.mult :=
      ⟨(ideal_sheaf_bounded_by_iff T.ideal T.mult).2 add_order_eq_n, Set.nonempty_iff_ne_empty.2 hemp⟩
    have hLE := htf.invariant_preservation_property_proof.invariant_preservation_second T.base T.scheme T.stratum_inclusion
      T.ideal T.mult boolean_component_weight.one_le_mult hmax (factorial_times_lcm T.mult) (mult_positive T.mult)
    rw [ideal_sheaf_bounded_by_iff] at hLE
    have h2 : ideal_sup_weighted_product T boolean_component_weight = ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 T.base T.stratum_inclusion T.ideal T.mult (factorial_times_lcm T.mult) := by
      rw [equals_construction T boolean_component_weight, optimal_ideal_sheaf_unfold]
    rw [h2]
    exact hLE x

theorem has_property_atlas_tower_lift_construction (hpb : inductive_hypothesis_resolution.smooth_target_property.{u})
    (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses)
    (cone_satisfaction : divisor_cover_construction.valid_dichotomy_cover T (construct_derivative_bound T boolean_component_weight) boolean_component_weight.locally_finite_type_13
      (ideal_sup_weighted_product T boolean_component_weight) (multiplicity_index T)) :
    (atlas_chart_object T boolean_component_weight).good_hypotheses := by
  have hvt := open_cover_pullback.stratum_nonempty_of_nonzero T boolean_component_weight (satisfies_atlas_tower_lift_construction T boolean_component_weight)
  have hqc := open_cover_pullback.restricted_morphism_quasi_compact T boolean_component_weight cone_satisfaction
  rw [open_cover_pullback.affine_cover_decomposition T boolean_component_weight]
  exact @hpb (open_cover_pullback.thickening_subdatum T boolean_component_weight) hvt (construct_derivative_bound T boolean_component_weight).divisor_total_space
    (atlas_transition_morphism T boolean_component_weight ≫ T.stratum_inclusion) (atlas_transition_morphism T boolean_component_weight) (atlas_tower_lift_construction.atlas_transition_smooth_instance T boolean_component_weight) hqc rfl

theorem scheme_has (h_smooth_target : inductive_hypothesis_resolution.smooth_target_property.{u})
    (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses)
    (cone_satisfaction : divisor_cover_construction.valid_dichotomy_cover T (construct_derivative_bound T boolean_component_weight) boolean_component_weight.locally_finite_type_13
      (ideal_sup_weighted_product T boolean_component_weight) (multiplicity_index T)) :
    ideal_sheaf_smooth_over_field (atlas_chart_object T boolean_component_weight).stratum_inclusion (atlas_ideal_sheaf_data T boolean_component_weight) := by
  refine ideal_sheaf_smooth_resolution.ideal_sheaf_data_property_from_local_condition (atlas_ideal_sheaf_data T boolean_component_weight) ?_
  intro x
  obtain ⟨U, hxU, m, c, a, witness_exists, hnone, hsome⟩ :=
    (ideal_sheaf_cover_components.smooth_base_change_smoothness_pointwise T boolean_component_weight cone_satisfaction x).elim_2
  refine ⟨U, hxU, m, c, ?_⟩
  rcases ha : a 0 with _ | t
  · exact Or.inl (hnone 0 (by simp) ha)
  · exact Or.inr ⟨t, hsome 0 (by simp) t ha⟩

end atlas_tower_lift_construction

namespace inductive_hypothesis_resolution

theorem main_theorem_from_hpb (htf : all_hypotheses_bundle_ideal_sheaf_smooth_resolution.{u}) (hdim : dimension_bound_property_ideal_sheaf_smooth_resolution.{u})
    (hpb : smooth_target_property.{u}) : inductive_hypothesis_for_resolution.{u} := by
  refine
    { resolution_hypothesis_3 := ?_
      resolution_hypothesis := ?_
      resolution_hypothesis_5 := ?_
      ih_for_resolution := ?_
      ih_resolution := ?_
      resolution_hypothesis_2 := ?_
      multiplicity_bound_chain := ?_
      restricted_scheme_dim_le_total := ?_
      h_inductive_hypothesis := ?_
      resolution_hypothesis_4 := ?_
      resolution_hypothesis_6 := ?_
      resolution_hypothesis_7 := htf }
  · intro k _ _ P P₁ p _ _ _ π _ Z E morphism_evaluation_at_points hπ A A₁ μ hμ h_support_valuation hsupp pred_trace H hH
    exact ideal_sheaf_smooth_resolution.pullback_smooth_global_finite_order k p π Z E morphism_evaluation_at_points hπ A A₁ μ hμ h_support_valuation
      hsupp pred_trace H hH
  · intro X X₁ π Z hπ A A₁ μ pred_trace hsupp
    exact ideal_sheaf_smooth_resolution.nonvanishing_locus_pullback.nonvanishing_locus_pullback_subset π Z hπ A A₁ μ pred_trace hsupp
  · intro T hT s i hi
    exact hdim T hT s i hi
  · intro T boolean_component_weight add_order_eq_n
    exact open_cover_pullback.exists_divisor_for_bounded_ideal T boolean_component_weight (atlas_tower_lift_construction.multiplicity_bound_atlas_tower_lift_construction htf T boolean_component_weight add_order_eq_n)
  · intro k _ P p _ Z H N h_hypothesis_6 h_regular_embedding_2 threshold_bound_2 h_intro_var_28
    exact ideal_sheaf_smooth_resolution.ideal_sheaf_data_cons_preserves_property p Z H N h_regular_embedding_2 threshold_bound_2 h_intro_var_28
  · intro T hT s i hi
    exact torsion_data.good_hypotheses.step_three generic_freeness_condition_holds hT s i hi
  · intro T hT add_order_eq_n s i hi x
    exact ideal_sheaf_smooth_resolution.multiplicity_bound_chain T hT add_order_eq_n s i hi x
  · intro T boolean_component_weight
    exact open_cover_pullback.restricted_scheme_dim_le_total T boolean_component_weight
  · intro T boolean_component_weight ideal_sheaf_bounded cone_satisfaction
    exact atlas_tower_lift_construction.has_property_atlas_tower_lift_construction hpb T boolean_component_weight cone_satisfaction
  · intro T boolean_component_weight cone_satisfaction _
    exact ideal_sheaf_cover_components.locally_of_finite_type_ideal_sheaf_property T boolean_component_weight cone_satisfaction
  · intro T boolean_component_weight cone_satisfaction
    exact ideal_sheaf_cover_components.smooth_base_change_smoothness_global T boolean_component_weight cone_satisfaction
      (atlas_tower_lift_construction.scheme_has hpb T boolean_component_weight cone_satisfaction)

theorem main_theorem_from_ci (htf : all_hypotheses_bundle_ideal_sheaf_smooth_resolution.{u}) (hdim : dimension_bound_property_ideal_sheaf_smooth_resolution.{u})
    (ci : inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u}) : inductive_hypothesis_for_resolution.{u} :=
  main_theorem_from_hpb htf hdim (inductive_hypothesis_bundle_inductive_hypothesis_resolution.ci_implies ci)

end inductive_hypothesis_resolution

end ideal_sheaf_smooth_resolution

end
