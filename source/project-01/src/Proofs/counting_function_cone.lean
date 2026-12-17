module

public import Proofs.iterated_exp_growth
public import Proofs.iterated_computability
public import Proofs.simultaneous_vanishing_lift_4
public import Proofs.cone_property_extension
public import Proofs.dimension_cone_lift
public import Proofs.degree_bound_monotonicity_2
public import Proofs.subfield_det_cyclotomic
public import Proofs.approximation_lift_bounds
public import Proofs.poly_divisibility_padding
public import Proofs.rational_map_degree_bound
public import Proofs.vanishing_lift
public import Proofs.growing_func_iteration
public import Proofs.cone_lift_preservation
public import Proofs.level_slope_divisibility
public import Proofs.primitive_recursive_bounds_2
public import Proofs.vanishing_growth_bound
public import Proofs.primitive_recursive_bounds_3
public import Proofs.gaussian_theta_modulus

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift

open bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation

theorem four_times_dual_property_satisfies_explicit_height_constant : additive_pair_structure.slope_condition_holds (fun g => 4 * dual_property_6 g) explicit_height_constant_gaussian_theta_transformations := by
  intro g
  have hpos : 0 < dual_property_6 g := by unfold dual_property_6 discriminant_bound_gaussian_theta_transformations_3; positivity
  refine ⟨by positivity, dvd_mul_right 4 _, fun M hM hdvd d F hF h => ?_⟩
  have h4 : 4 ∣ M := (dvd_mul_right 4 _).trans hdvd
  have hle : dual_property_6 g ≤ M := (Nat.le_mul_of_pos_left _ (by norm_num)).trans (Nat.le_of_dvd hM hdvd)
  exact vanishing_with_specific_constant (good_pair_condition_from_dual_bound hM h4 hle) d F hF h

def counting_function_def (g : ℕ) : ℕ := modulus_formula g * (4 * dual_property_6 g * (4 * dual_property_6 (g + 1)))

def shifted_count_evaluation (g M : ℕ) : ℕ := iterated_function_with_sum (additive_pair_structure.double_sum_bound_frame_existence_vanishing_bounds explicit_height_constant_gaussian_theta_transformations) (g + M)

theorem counting_framework_conditions (size : ∀ G G', level_relation 3 G G' → size_bound_class.entropy_admissibility G') (hn : size_bound_class.lift_preserves_prop_o) :
    cone_existence_property_gaussian_theta_transformations_3 counting_function_def shifted_count_evaluation shifted_count_evaluation (fun g M _ => 2 * shifted_count_evaluation g M) ∧
      Computable (iterated_function_with_sum (additive_pair_structure.double_sum_bound_frame_existence_vanishing_bounds explicit_height_constant_gaussian_theta_transformations)) :=
  (cone_representation_computability_result (iterated_exp_properties_hold size hn bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.computability_preservation_under_iteration_ring_localization_derivation) bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.computability_preservation_under_iteration_ring_localization_derivation subfield_membership_holds lift_implies_sizedness_holds main_result_instance_simultaneous_vanishing_lift main_theorem_19
    main_result_conditional_approximation_cone_lift is_simultaneous_vanishing_lift lift_preserves_frame_existence lift_preserves_cone_existence_simultaneous_vanishing_lift_3 scaled_projection opaque_main_result_simultaneous_vanishing_lift modulus_formula _ _ g_2
    (additive_pair_structure.level_slope_monotonicity four_times_dual_property_satisfies_explicit_height_constant)).imp_right
      fun h => h additive_pair_structure.computable_of_frame_existence_vanishing_bounds

theorem counting_function_computable : Computable counting_function_def :=
  Primrec.nat_mul.to_comp.comp modulus_formula_computability (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 4) computability_of_dual_property_bound)
    (Primrec.nat_mul.to_comp.comp (Computable.const 4) (computability_of_dual_property_bound.comp Computable.succ)))

theorem computable_cone_existence_under_size_and_nonemptiness (size : ∀ G G', level_relation 3 G G' → size_bound_class.entropy_admissibility G') (hn : size_bound_class.lift_preserves_prop_o) :
    computable_cone_existence := by
  obtain ⟨h, hc⟩ := counting_framework_conditions size hn
  have hb : Computable₂ shifted_count_evaluation := hc.comp Primrec.nat_add.to_comp
  exact ⟨counting_function_def, shifted_count_evaluation, shifted_count_evaluation, fun g M _ => 2 * shifted_count_evaluation g M, counting_function_computable,
    hb, hb, Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (hb.comp Computable.fst (Computable.fst.comp Computable.snd)), h⟩

theorem constant_four_computable : simplified_cone_property modulus_formula := fun g hg =>
  ⟨by unfold modulus_formula; omega, fun M hM hdvd =>
    (main_existence_of_four_properties g hg M hM
      ((by unfold modulus_formula; omega : dual_property_6 g ≤ modulus_formula g).trans (Nat.le_of_dvd hM hdvd))
      ((Dvd.intro _ rfl).trans hdvd)).2.2.1⟩

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
