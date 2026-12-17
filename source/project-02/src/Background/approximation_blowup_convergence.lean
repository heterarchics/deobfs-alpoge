import Mathlib
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.boundary_ideal_sheaf_pullback
import Background.ideal_sheaf_vanishing_transfer
import Background.ideal_sheaf_blowup
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_construction
import Background.concat_diagram_scheme
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace blowup_boundary_convergence

theorem convergence_from_approximation_blowup_boundary_convergence
    (hinv : ideal_sheaf_data_compat_class.{u}) (P Q : ℕ → Prop) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (L L' : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (h_induction_hypothesis : ∀ a b : ℕ, a < b → P b → Q a)
    (ideal_restriction_norm_bound : tower_induction_hypothesis Q L L')
    (gauss_valuation_on_polynomials : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) L)
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution hinv P A)
    (inductive_hyp : resolution_inductive_statement hinv P A L) :
    full_inductive_property P (apply_inverse_to_family hinv A) L := by
  refine
    { cert := ?_, base_change := ?_, inductive_step_4 := ?_, pushforward := ?_,
      order_le := ?_, center_nonempty := ?_, ideal_sheaf_construction_has_property := ?_, inductive_step_bound := ?_,
      h_inductive_step_5 := ?_, h_valid_tower := ?_ }
  · intro T frame_derivative_formula hdim hO i hi
    exact holds_for_general_multiplicity hinv P A L h_nonzero_points_sum inductive_hyp T frame_derivative_formula hdim
      ((torsion_data.multiplicity_bound_iff T).mp hO) i hi
  · intro T frame_derivative_formula hdim hO K _ _ f E' h_sup_le_sup hV' hP' h_comap_bound
    have h_base_change_4 : ∀ x : ↥((T.base_change_along_field_ext K f).set_boundary E').scheme,
        ideal_sheaf_order ((T.base_change_along_field_ext K f).set_boundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (torsion_data.multiplicity_bound_iff ((T.base_change_along_field_ext K f).set_boundary E')).mp h_comap_bound x
      rwa [torsion_data.extend_mult_eq, torsion_data.base_change_mult_eq] at h
    exact inductive_hyp.base_change T frame_derivative_formula hdim ((torsion_data.multiplicity_bound_iff T).mp hO) K f E' h_sup_le_sup hV'
      hP' h_base_change_4
  · intro T frame_derivative_formula hdim hO K _ _ f E' h_sup_le_sup hV' hP' h_comap_bound
    have h_base_change_4 : ∀ x : ↥((T.base_change_along_field_ext K f).set_boundary E').scheme,
        ideal_sheaf_order ((T.base_change_along_field_ext K f).set_boundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (torsion_data.multiplicity_bound_iff ((T.base_change_along_field_ext K f).set_boundary E')).mp h_comap_bound x
      rwa [torsion_data.extend_mult_eq, torsion_data.base_change_mult_eq] at h
    exact inductive_hyp.inductive_step_4 T frame_derivative_formula hdim ((torsion_data.multiplicity_bound_iff T).mp hO) K f E' h_sup_le_sup
      hV' hP' h_base_change_4
  · intro T frame_derivative_formula hdim hO imag_part_bound h_nonzero_conductor Y q e _ hq aeval_homogeneous_scaling_span_integrality_transcendence J h_index_set_def matrix_j_def hJi
    exact main_inductive_step_blowup_boundary_convergence hinv P Q A L L' h_nonzero_points_sum inductive_hyp gauss_valuation_on_polynomials ideal_restriction_norm_bound h_induction_hypothesis T frame_derivative_formula hdim hO
      imag_part_bound h_nonzero_conductor Y q e hq aeval_homogeneous_scaling_span_integrality_transcendence J h_index_set_def matrix_j_def hJi
  · intro T frame_derivative_formula hdim hO i hi x
    exact ideal_multiplicity_bound_at_diagram_points hinv P A L inductive_hyp T frame_derivative_formula hdim ((torsion_data.multiplicity_bound_iff T).mp hO) i hi x
  · intro T frame_derivative_formula hdim hO i hi
    exact diagram_center_support_nonempty hinv P A L h_nonzero_points_sum inductive_hyp T frame_derivative_formula hdim
      ((torsion_data.multiplicity_bound_iff T).mp hO) i hi
  · intro T frame_derivative_formula hdim hO
    exact diagram_construction_property hinv P A L h_nonzero_points_sum inductive_hyp T frame_derivative_formula hdim
      ((torsion_data.multiplicity_bound_iff T).mp hO)
  · intro T frame_derivative_formula hdim hO Y q g _ hq E' h_sup_le_sup hV' hP' h_comap_bound
    have h_nonzero_conductor : ((T.pullback_structure Y q g).set_boundary E').mult = T.mult :=
      (torsion_data.extend_mult_eq (T.pullback_structure Y q g) E').trans
        (T.pullback_multiplicity Y q g)
    have h_base_change_4 : ∀ x : ↥((T.pullback_structure Y q g).set_boundary E').scheme,
        ideal_sheaf_order ((T.pullback_structure Y q g).set_boundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (torsion_data.multiplicity_bound_iff ((T.pullback_structure Y q g).set_boundary E')).mp h_comap_bound x
      rwa [h_nonzero_conductor] at h
    exact inductive_hyp.inductive_step_bound T frame_derivative_formula hdim ((torsion_data.multiplicity_bound_iff T).mp hO) Y q g hq E' h_sup_le_sup
      hV' hP' h_base_change_4
  · intro T frame_derivative_formula hdim hO Y q g _ _ hq E' h_sup_le_sup hV' hP' h_comap_bound
    have h_nonzero_conductor : ((T.pullback_structure Y q g).set_boundary E').mult = T.mult :=
      (torsion_data.extend_mult_eq (T.pullback_structure Y q g) E').trans
        (T.pullback_multiplicity Y q g)
    have h_base_change_4 : ∀ x : ↥((T.pullback_structure Y q g).set_boundary E').scheme,
        ideal_sheaf_order ((T.pullback_structure Y q g).set_boundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (torsion_data.multiplicity_bound_iff ((T.pullback_structure Y q g).set_boundary E')).mp h_comap_bound x
      rwa [h_nonzero_conductor] at h
    exact inductive_hyp.h_inductive_step_5 T frame_derivative_formula hdim ((torsion_data.multiplicity_bound_iff T).mp hO) Y q g hq
      E' h_sup_le_sup hV' hP' h_base_change_4
  · intro T frame_derivative_formula hdim hO hemp
    exact empty_vanishing_implies_zero_length hinv P A T frame_derivative_formula hdim
      ((torsion_data.multiplicity_bound_iff T).mp hO) hemp

theorem approx_sequence_limit_unique
    (hinv : ideal_sheaf_data_compat_class.{u}) (n : ℕ) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (L L' : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (ideal_restriction_norm_bound : tower_induction_hypothesis (fun d => d < n) L L')
    (gauss_valuation_on_polynomials : ∀ j : ℕ, boundary_step_inductive_hypothesis (fun d => d ≤ n) j (A j) L)
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution hinv (fun d => d ≤ n) A)
    (inductive_hyp : resolution_inductive_statement hinv (fun d => d ≤ n) A L) :
    full_inductive_property (fun d => d ≤ n) (apply_inverse_to_family hinv A) L :=
  convergence_from_approximation_blowup_boundary_convergence hinv (fun d => d ≤ n) (fun d => d < n) A L L'
    (fun _ _ hab hb => lt_of_lt_of_le hab hb) ideal_restriction_norm_bound gauss_valuation_on_polynomials h_nonzero_points_sum inductive_hyp

end blowup_boundary_convergence

end ideal_sheaf_smooth_resolution
