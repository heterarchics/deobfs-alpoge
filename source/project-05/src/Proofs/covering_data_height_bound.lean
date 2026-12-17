import Proofs.computable_height_bounds_8
import Proofs.uniform_height_bound_3

namespace bounded_height_framework.V.extended_scheme_height_properties
open V_structure

theorem existence_of_covering_data_instance : existence_of_covering_data_kahler_differential_scheme_theory :=
  main_result_covering_from_hypotheses (primitive_element_chain_implies_main_hypothesis primitive_element_exists_kahler_differential_scheme_theory_3 primitive_element_generates_module_result
    kaehler_dim_equals_module_dim_kahler_differential_scheme_theory_3 main_V_theorem main_theorem_instance polynomial_clearing_denominators_result finite_generation_theta_polynomials_statement)
    kaehler_dim_equals_module_dim_kahler_differential_scheme_theory_3 local_ring_membership_via_predicate main_result_110 closed_point_kahler_spanning_main

theorem number_field_height_bound_kahler_differential_scheme_theory : is_regular_embedding vanishing_ideal_sheaf_data ∧
    (∀ i, instance_kahler_differential_scheme_theory_2.ideal_sheaf_vanishing_condition vanishing_ideal_sheaf_data 0 (kaehler_differential_section i)) ∧
    (∃ (g : ℕ) (d : instance_kahler_differential_scheme_theory_2.IdealSheafDataStructure vanishing_ideal_sheaf_data)
      (T : Fin instance_kahler_differential_scheme_theory_2.dim → Fin (instance_kahler_differential_scheme_theory_2.M + 1)), differential_form_condition_kahler_differential_scheme_theory_2 g d T kaehler_differential_section) ∧
    ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
      ∃ (P : instance_kahler_differential_scheme_theory_2.pointed_stalk_hom (IntermediateField.adjoin ℚ {x})) (ξ : IntermediateField.adjoin ℚ {x}),
        (ξ : F) = x ∧ P.pt ∉ vanishing_ideal_sheaf_data.support ∧ projective_coordinate_condition P instance_kahler_differential_scheme_theory_2.coord ![1, ξ] ∧
          projective_coordinate_condition P kaehler_differential_section ![1, ξ] := by
  have base_change_index := local_ring_iso_to_rat_poly_kahler_differential_scheme_theory_3
  have parameterized_polynomial_construction := implies_principal_ideal_from_prime_generation (implies_principal_ideal_on_two_opens_holds base_change_index)
  have tale_covering_3 : is_regular_embedding vanishing_ideal_sheaf_data := fun y =>
    ⟨iso_implies_regular_stalks base_change_index y, stalk_finite_generation_implication base_change_index parameterized_polynomial_construction y⟩
  obtain ⟨g, d, T, h⟩ := existence_of_covering_data_instance ℚ instance_kahler_differential_scheme_theory_2 vanishing_ideal_sheaf_data tale_covering_3 _ kaehler_differential_section
  refine ⟨tale_covering_3, principal_ideal_implies_vanishing_kahler_differential_scheme_theory_3 parameterized_polynomial_construction, ⟨g, d, T, h.1, h.2.1, h.2.2.2⟩, fun F _ _ x h₀ h₁ => ?_⟩
  obtain ⟨P, s, hs, hP⟩ := existence_of_residue_points_result base_change_index F x
  exact ⟨P, _, rfl, principal_ideal_implies_point_outside_support_kahler_differential_scheme_theory_2 parameterized_polynomial_construction _ P s _ hs hP (fun h => h₀ (congrArg Subtype.val h))
    (fun h => h₁ (congrArg Subtype.val h)), coordinate_membership_from_residue_kahler_differential_scheme_theory_3 _ P s _ hs hP⟩

theorem growth_condition_implies_uniform_height_bound (G : ℕ → ℕ) (h : height_inequality_variant_1 G) : diophantine_approximation_height_bounds.uniform_height_bound_exists_diophantine_approximation_height_bounds :=
  height_bound_conjecture_implies_uniform_height_bound (height_bound_implies_rothschild_kahler_differential_scheme_theory_3 existence_of_covering_data_instance G h)

end bounded_height_framework.V.extended_scheme_height_properties
