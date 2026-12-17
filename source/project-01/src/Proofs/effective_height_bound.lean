import Proofs.growth_bound_transfer
import Proofs.effective_height_growth_bound
import Proofs.counting_function_cone

namespace bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results

open bounded_height_framework_2.gaussian_theta_transformations bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift bounded_height_framework_2.gaussian_theta_transformations.additive_pair_structure bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation

def bound_function_definition (t : ℕ) : ℕ := 2 * iterated_function_with_sum (double_sum_bound_frame_existence_vanishing_bounds explicit_height_constant_gaussian_theta_transformations) t

theorem bound_function_cone_existence_property : cone_existence_property_gaussian_theta_transformations_2 bound_function_definition counting_function_def := by
  intro g hg
  obtain ⟨h₀, h⟩ := (counting_framework_conditions growth_bound_transfer.growth_implies_bound size_bound_class.main_result_instance_algebraic_independence_bounding).1 g hg
  refine ⟨h₀, fun M hM hd => ?_⟩
  obtain ⟨𝒞, hθ, hs, hS⟩ := h M hM hd
  have le : shifted_count_evaluation g M ≤ bound_function_definition (g + M) := Nat.le_mul_of_pos_left _ two_pos
  exact ⟨𝒞, _, le, hθ, bounded_by_monotone le hs, hS⟩

def pair_function_degree_bound_effective_height_bound_results : ℕ → ℕ → ℕ := to_fin_n counting_function_def

def four_arg_composite_growth_bound : ℕ → ℕ → ℕ → ℕ → ℕ := composite_growth_bound_effective_height_bound_results bound_function_definition iterated_exp_growth (iterated_99_composition (iterated_99_composition iterated_exp_growth))

theorem height_bound_with_constants_property : height_bound_with_constants pair_function_degree_bound_effective_height_bound_results four_arg_composite_growth_bound :=
  have l := (growth_bound_transfer.iterated_exp_properties_hold.2.2.2.2 _ fun _ => le_rfl).2.1
  main_result_assembly_gaussian_theta_transformations l.2.2.2.2.1 l.2.2.1 (growth_bound_transfer.dual_prop_1 growth_bound_transfer.iterated_exp_properties_hold.2.1 _ fun _ => le_rfl) bound_function_cone_existence_property

theorem main_result_effective_height_bound : effective_height_bound_exists_gaussian_theta_transformations :=
  main_result_from_hypothesis_effective_height_bound_results (computable_cone_existence_under_size_and_nonemptiness growth_bound_transfer.growth_implies_bound size_bound_class.main_result_instance_algebraic_independence_bounding)

end bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results
