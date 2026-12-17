import Mathlib
import Background.blowup_factorization
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.list_take_sheaf_equiv
import Background.base_change_boundary
import Background.inductive_tower_preservation
import Background.stratification_truncation
import Background.boundary_resolution_tower
import Background.closed_immersion_descent
import Background.boundary_step_multiplicity
import Background.ideal_sheaf_resolution_2
import Background.ideal_sheaf_comap_id
import Background.resolution_tower_morphism
import Background.resolution_divisor_condition
import Background.krull_dim_subscheme
import Background.boundary_subscheme_construction
import Background.resolution_sheaf_data
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

structure resolution_inductive_hypothesis_ideal_sheaf_boundary_tower (hres : existence_of_factorization_through_closed_immersion.{u}) : Prop where
  h_valid_tower :
    ∀ (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) (T : torsion_data.{u}), T.good_hypotheses →
      j < T.boundary.length →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h],
        h ≫ T.stratum_inclusion = q →
        ∀ (E' : List Y.IdealSheafData),
          ((T.pullback_structure Y q h).set_boundary E').good_hypotheses →
          (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty →
          ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal T.mult = ∅ →
          ∀ (B' : blowup_sequence Y), B'.length = 0 →
            stratification_lift h B' (((build_resolution_data hres).borel_apply_strict L j T).toblowup_sequence)
  baseChange : resolution_inductive_hypotheses.{u}
  smooth_implies_flat_2 : smooth_implies_flat_class.{u}
  comap_pres : boundary_comap_preservation.{u}
  number_field_height_lemmas_conjunction : base_change_compatibility_ideal_sheaf_smooth_resolution.{u}
  inductive_hypothesis_bundle_is_theorem : inductive_hypothesis_bundle_ideal_sheaf_boundary_tower.{u}
  inductive_axioms : structural_axioms_for_inductive_step.{u}
  core : resolution_inductive_hypothesis_ideal_sheaf_smooth_resolution hres noetherian_preservation_instance_exists
  boundary_construction_prop : boundary_construction_properties_ideal_sheaf_smooth_resolution_3 hres noetherian_preservation_instance_exists

theorem resolution_inductive_hypothesis_ideal_sheaf_boundary_tower.tocorrelation_vanishing_condition {hres : existence_of_factorization_through_closed_immersion.{u}}
    (opaque_X_property_from_group_data : resolution_inductive_hypothesis_ideal_sheaf_boundary_tower hres) :
    resolution_inductive_conditions hres noetherian_preservation_instance_exists :=
  opaque_X_property_from_group_data.core.tocorrelation_vanishing_condition

theorem resolution_inductive_hypothesis_ideal_sheaf_boundary_tower.resolution_hypothesis_implies_step {hres : existence_of_factorization_through_closed_immersion.{u}}
    (opaque_X_property_from_group_data : resolution_inductive_hypothesis_ideal_sheaf_boundary_tower hres) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) :
    base_case_resolution_data hres L j :=
  smooth_base_change_boundary_property hres L j
    (fun T hV hj Y q h _ hq E' hV' hcs hcs' B' hB' =>
      opaque_X_property_from_group_data.h_valid_tower L j T hV hj Y q h hq E' hV' hcs hcs' B' hB')

theorem resolution_inductive_hypothesis_ideal_sheaf_boundary_tower.resolution_hypothesis_bounded_dimension {hres : existence_of_factorization_through_closed_immersion.{u}}
    (opaque_X_property_from_group_data : resolution_inductive_hypothesis_ideal_sheaf_boundary_tower hres) (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (_hL : tower_induction_hypothesis (fun d => d < n) L O) :
    ∀ (j : ℕ) (T : torsion_data.{u}) (hV : T.good_hypotheses) (hj : j < T.boundary.length),
      T.dim ≤ n → T.multiplicity_bound_torsion_data_pullback_tower → T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
      (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty → resolution_step_definition hres L j T hV hj := by
  intro j T hV hj h_dim_bound_3 hO hD hcs
  have : AlgebraicGeometry.IsNoetherian T.scheme := scheme_is_noetherian_ideal_sheaf_boundary_tower T hV
  have h := boundary_step_decomposition hres opaque_X_property_from_group_data.tocorrelation_vanishing_condition L j T hV hj hO hD hcs.ne_empty
  rcases h with ⟨morphism_evaluation_at_points, hpr, main_conjunction_third_group_holds, reduce_polynomial_identity_to_S⟩ | ⟨morphism_evaluation_at_points, hb, hpr, main_conjunction_third_group_holds, reduce_polynomial_identity_to_S⟩
  · exact Or.inl ⟨morphism_evaluation_at_points, hpr, main_conjunction_third_group_holds, reduce_polynomial_identity_to_S main_conjunction_third_group_holds⟩
  · exact Or.inr ⟨morphism_evaluation_at_points, hb, hpr, main_conjunction_third_group_holds, reduce_polynomial_identity_to_S main_conjunction_third_group_holds⟩

end ideal_sheaf_boundary_tower

private theorem base_change_implies_step
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound_2 : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (hbc : ideal_sheaf_boundary_tower.resolution_inductive_hypotheses.{u}) (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hL : tower_induction_hypothesis (fun d => d < n) L O) (j : ℕ) :
    ideal_sheaf_boundary_tower.inductive_tower_divisor_condition n L j := by
  constructor
  · intro T hV hdim hO h_intro_var2 hj hcs Y q h _ _ hq E' h_sup_le_sup h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e hcs' morphism_evaluation_at_points hZ'
    exact ideal_sheaf_boundary_tower.top_case hres second_deriv_bound_2 n L O hL j hbc T hV hdim hO h_intro_var2
      hj hcs Y q h hq E' h_sup_le_sup h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e hcs' morphism_evaluation_at_points hZ'
  · intro T hV hdim hO h_intro_var2 hj hcs Y q h _ _ hq E' h_sup_le_sup h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e hcs' morphism_evaluation_at_points hZ'
    exact ideal_sheaf_boundary_tower.nontrivial_case hres second_deriv_bound_2 n L O hL j hbc T hV hdim hO h_intro_var2
      hj hcs Y q h hq E' h_sup_le_sup h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e hcs' morphism_evaluation_at_points hZ'

theorem resolution_hypothesis_filtration_bound
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (opaque_X_property_from_group_data : ideal_sheaf_boundary_tower.resolution_inductive_hypothesis_ideal_sheaf_boundary_tower hres) :
    ∀ (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u}),
      tower_induction_hypothesis (fun d => d < n) L O →
      ∀ (j : ℕ),
        boundary_step_inductive_hypothesis (fun d => d ≤ n) j ((build_resolution_data hres).borel_apply_strict L j) L := by
  intro n L O hL j
  have h_torsion_boundary : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses) (hj : j < T.boundary.length),
      T.dim ≤ n → T.multiplicity_bound_torsion_data_pullback_tower → T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
      (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty → ideal_sheaf_boundary_tower.resolution_step_definition hres L j T hV hj :=
    fun T hV hj hdim hO h_intro_var2 hcs => opaque_X_property_from_group_data.resolution_hypothesis_bounded_dimension n L O hL j T hV hj hdim hO h_intro_var2 hcs
  have h_torsion_boundary_2 : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses) (hj : j < T.boundary.length),
      T.dim ≤ n → T.multiplicity_bound_torsion_data_pullback_tower → T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
      ideal_sheaf_vanishing_set T.ideal T.mult ≠ ∅ → ideal_sheaf_boundary_tower.resolution_step_definition hres L j T hV hj :=
    fun T hV hj hdim hO h_intro_var2 hcs =>
      h_torsion_boundary T hV hj hdim hO h_intro_var2 (Set.nonempty_iff_ne_empty.mpr hcs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hV hdim hO h_intro_var2 hj K _ _ f E' h_sup_le_sup h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e
    have h_j_lt_len : j < E'.length := h_j_le_e
    exact ideal_sheaf_boundary_tower.preservation_under_fiber_map hres opaque_X_property_from_group_data.tocorrelation_vanishing_condition opaque_X_property_from_group_data.baseChange
      opaque_X_property_from_group_data.number_field_height_lemmas_conjunction opaque_X_property_from_group_data.inductive_axioms n L O hL j h_torsion_boundary_2 T hV hdim hO h_intro_var2 hj K f E' h_sup_le_sup h_intro_134
      hV' dim_formula h_comap_bound h_remainder_19 h_j_lt_len
  · intro T hV hdim hO h_intro_var2 hj K _ _ f E' h_sup_le_sup h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e
    have h_j_lt_len : j < E'.length := h_j_le_e
    exact ideal_sheaf_boundary_tower.to_preservation_under_fiber_map hres opaque_X_property_from_group_data.tocorrelation_vanishing_condition
      opaque_X_property_from_group_data.baseChange opaque_X_property_from_group_data.number_field_height_lemmas_conjunction opaque_X_property_from_group_data.inductive_axioms n L O hL j h_torsion_boundary_2 T hV hdim hO h_intro_var2 hj K f E'
      h_sup_le_sup h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_lt_len
  · intro T hV hdim hO h_intro_var2 hj i hi x
    exact alt_boundary_step_ideal_multiplicity_bound hres opaque_X_property_from_group_data.tocorrelation_vanishing_condition n L j T hV hdim hO h_intro_var2 hj i hi x
  · intro T hV hdim hO h_intro_var2 hj i hi
    exact alt_boundary_step_support_nonempty hres opaque_X_property_from_group_data.tocorrelation_vanishing_condition n L O hL j T hV hdim hO h_intro_var2
      hj i hi
  · intro T hV hdim hO h_intro_var2 hj hm J h_mul_le_mul_5 h_subst_boundary hasFDeriv_im_of_hasDerivAt
    exact relation_holds_for_substituted_boundary_data hres opaque_X_property_from_group_data.tocorrelation_vanishing_condition n L O hL j T hV hdim hO
      (fun _ => h_intro_var2) hj hm J h_mul_le_mul_5 h_subst_boundary hasFDeriv_im_of_hasDerivAt
  · intro T hV hdim hO h_intro_var2 hj
    obtain ⟨D, b, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ :=
      boundary_chain_existence_by_dimension hres opaque_X_property_from_group_data.tocorrelation_vanishing_condition opaque_X_property_from_group_data.boundary_construction_prop n L O hL j T hV hdim hO
        h_intro_var2 hj
    refine ⟨D, b, h1, h2, h3, h4, ?_, reduction_coordinate_height_dichotomy, ?_⟩
    · intro t ht hb
      exact h5 t ht (fun hbt h0 => hb ⟨hbt, h0⟩)
    · intro t ht hb
      exact h7 t ht (fun hbt h0 => hb ⟨hbt, h0⟩)
  · intro T hV hdim hO h_intro_var2 hj Y q h _ hq E' h_sup_le_sup h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e
    have h_j_lt_len : j < E'.length := h_j_le_e
    exact ideal_sheaf_boundary_tower.main_resolution_theorem_ideal_sheaf_boundary_tower hres opaque_X_property_from_group_data.tocorrelation_vanishing_condition opaque_X_property_from_group_data.baseChange
      opaque_X_property_from_group_data.smooth_implies_flat_2 n L j (opaque_X_property_from_group_data.resolution_hypothesis_implies_step L j)
      (boundary_property_via_ordering hres opaque_X_property_from_group_data.tocorrelation_vanishing_condition opaque_X_property_from_group_data.baseChange
        opaque_X_property_from_group_data.comap_pres n L O hL j)
      h_torsion_boundary T hV hdim hO h_intro_var2 hj Y q h hq E' h_sup_le_sup h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_lt_len
  · intro T hV hdim hO h_intro_var2 hj Y q h _ _ hq E' h_sup_le_sup h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e
    have h_j_lt_len : j < E'.length := h_j_le_e
    exact ideal_sheaf_boundary_tower.resolution_preserves_divisor_condition hres opaque_X_property_from_group_data.tocorrelation_vanishing_condition opaque_X_property_from_group_data.baseChange
      opaque_X_property_from_group_data.smooth_implies_flat_2 n L j
      (base_change_implies_step hres opaque_X_property_from_group_data.tocorrelation_vanishing_condition opaque_X_property_from_group_data.baseChange n L O hL j)
      h_torsion_boundary T hV hdim hO h_intro_var2 hj Y q h hq E' h_sup_le_sup h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_lt_len
  · intro T hV hdim hO h_intro_var2 hj hcs
    exact empty_ideal_set_gives_zero_length hres n L j T hV hdim hO h_intro_var2 hj hcs

theorem resolution_hypothesis_filtration_convergence
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (opaque_X_property_from_group_data : ideal_sheaf_boundary_tower.resolution_inductive_hypothesis_ideal_sheaf_boundary_tower hres) :
    ∀ (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u}),
      tower_induction_hypothesis (fun d => d < n) L O →
      concatenation_compatibility (fun d => d ≤ n) fun j => (build_resolution_data hres).borel_apply_strict L j :=
  fun n L O hL =>
    resolution_functorial_morphism hres opaque_X_property_from_group_data.tocorrelation_vanishing_condition opaque_X_property_from_group_data.baseChange opaque_X_property_from_group_data.inductive_hypothesis_bundle_is_theorem
      n L O hL (opaque_X_property_from_group_data.resolution_hypothesis_bounded_dimension n L O hL)

end ideal_sheaf_smooth_resolution

end
