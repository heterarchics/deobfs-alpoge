import Proofs.shifted_growth_pairwise
import Proofs.opaque_function_property
import Proofs.integral_growth_transfer
import Proofs.bounded_elliptic_curve_points
import Proofs.discriminant_log_height
import Proofs.integral_over_adjoin_inverse
import Proofs.transcendental_adjoin_integrality
import Proofs.kaehler_differential_trace
import Proofs.dual_basis_integrality
import Proofs.adjoin_transcendental

namespace bounded_height_framework.ackermann_growth_computability
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 valuation_height_bounds_4 valuation_height_bounds_4.heights_valuations_kahler valuation_height_bounds_4.matrix_filtration_data

def ackermann_based_growth (g : ℕ) : ℕ := ack 14 (g + 5)

def composed_iterate_bound : ℕ → ℕ := iterated_99_composition^[11] fun b => ack (4 * b + 21) (b + 5)

theorem computable_ack_shifted {B : ℕ → ℕ} {m : ℕ} (hB : B = fun g => ack m (g + 5)) : Computable B := by
  subst hB
  exact computable₂_ack.comp (Computable.const m) (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

theorem iterate_decomposition_ackermann_growth_computability {α : Type} (f : α → α) {x y z : α} (hz : z = f^[11] x) (hy : y = f^[9] x) : z = f (f y) := by
  subst hz hy
  rfl

theorem double_composition_preserves_computability {G B : ℕ → ℕ} (hB : B = iterated_99_composition (iterated_99_composition G)) (h : Computable G) : Computable B := by
  subst hB
  exact computability_preservation_result _ (computability_preservation_result _ h)

theorem main_bound_from_iterated_ack {G V V' F B : ℕ → ℕ} {k m : ℕ} (small : ∀ b, G b ≤ (ack 4)^[5] b) (hF : F = iterated_99_composition V) (hV : V = V')
    (hV' : V' = iterated_99_composition^[7] G) (good : good_function_structure_probabilistic_independence_bounds V) (hB : B = fun g => ack m (g + 5)) (hm : m = 4 + (k + 8) + 1) :
    level_relation k F B := by
  subst hF hV hV' hm hB
  refine ⟨good.iterated_99_composition, fun b => ?_⟩
  rw [← Function.iterate_succ_apply' iterated_99_composition 7, ← Function.iterate_add_apply]
  exact ((iterate_iterate_ack_bound small (k + 8) b).trans (iterate_ack_bound_algebraic_independence_bounding _ 5 b)).trans_eq (congrArg (ack _) (Nat.add_comm 5 b))

theorem eq_of_ackermann_growth_computability : defined_natural_function_via_opaque_constructor = iterated_99_composition sharp_mordell_instances.defined_nat_function_instance := Eq.refl defined_natural_function_via_opaque_constructor

theorem eq_applied : sharp_mordell_instances.defined_nat_function_instance = iterated_tower_bound_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework := Eq.refl sharp_mordell_instances.defined_nat_function_instance

theorem eq_iterate : iterated_tower_bound_algebraic_independence_bounding = fun B s => iterated_99_composition^[7] (tower_bound_function_algebraic_independence_bounding B s) := Eq.refl iterated_tower_bound_algebraic_independence_bounding

theorem eq_iterate9_ack : degree_n_shifted_growth = iterated_99_composition^[9] fun b => ack (4 * b + 21) (b + 5) := Eq.refl degree_n_shifted_growth

theorem x_1_ack_bound {B : ℕ → ℕ} {k m : ℕ} (hB : B = fun g => ack m (g + 5)) (hm : m = 4 + (k + 8) + 1) :
    level_relation k defined_natural_function_via_opaque_constructor B :=
  main_bound_from_iterated_ack tower_bound_bounded_by_iterated_ack4 eq_of_ackermann_growth_computability eq_applied (congrFun (congrFun eq_iterate _) _) poly_house_condition_for_nat_function hB hm

theorem good_preserved_under_iterate9_ack {V V' B : ℕ → ℕ} (hB : B = iterated_99_composition^[9] fun b => ack (4 * b + 21) (b + 5)) (good : good_function_structure_probabilistic_independence_bounds V)
    (hV : V = V') (le : ∀ g, V' g ≤ ack 12 (g + 5)) : good_function_structure_probabilistic_independence_bounds B := by
  subst hV
  have h : good_function_structure_probabilistic_independence_bounds fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((good.2 b).trans (le b)).trans (ack_le_ack (by omega) le_rfl)⟩
  generalize (fun b => ack (4 * b + 21) (b + 5)) = D at hB h
  subst hB
  exact h.iterate_f_omega_is_fast_growing 9

theorem x_1_from_good_G {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) : level_relation 1 G (iterated_99_composition G) := ⟨h, fun _ => by rw [Function.iterate_one]⟩

theorem eq_ack14 : ackermann_based_growth = fun g => ack 14 (g + 5) := Eq.refl ackermann_based_growth

theorem eq_iterate11_ack : composed_iterate_bound = iterated_99_composition^[11] fun b => ack (4 * b + 21) (b + 5) := Eq.refl composed_iterate_bound

theorem ackermann_14_5_growth_is_computable : Computable ackermann_based_growth := computable_ack_shifted eq_ack14

theorem eq_iterate2 : composed_iterate_bound = iterated_99_composition (iterated_99_composition degree_n_shifted_growth) := iterate_decomposition_ackermann_growth_computability iterated_99_composition eq_iterate11_ack eq_iterate9_ack

theorem iterated_ackermann_growth_is_computable : Computable composed_iterate_bound :=
  double_composition_preserves_computability eq_iterate2 (computability_of_iterated_ack computability_preservation_result)

theorem x_1 : level_relation 1 defined_natural_function_via_opaque_constructor ackermann_based_growth := x_1_ack_bound eq_ack14 (by norm_num)

theorem degree_n_shifted_growth_satisfies_poly_house_condition : good_function_structure_probabilistic_independence_bounds degree_n_shifted_growth :=
  good_preserved_under_iterate9_ack eq_iterate9_ack poly_house_condition_for_nat_function eq_applied iterated_tower_bound_by_ack12

theorem from_good_and_all {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (all : pairwise_property G) : degree_constrained_height_bound (iterated_99_composition G) :=
  (growth_function_transfer (x_1_from_good_G h)).2 all.1

theorem degree_constrained_height_bound_for_iterated_growth : degree_constrained_height_bound (iterated_99_composition degree_n_shifted_growth) := from_good_and_all degree_n_shifted_growth_satisfies_poly_house_condition pairwise_degree_shift_growth.pairwise_property_degree_n_shifted_growth

theorem main_theorem_22 : Integral.lift_implies_all_bounds :=
  Integral.integral_main_existence lift_implies_discriminant_height_bound_heights_valuations_kahler_2 (integral_basis_to_valuation_existence integral_basis_existence_holds_heights_valuations_kahler kaehler_trace_equivalence_holds) (main_result_heights_valuations_kahler_3 kaehler_trace_equivalence_holds)
    kaehler_trace_equivalence_holds

structure integral_sequence_structure (B : ℕ → ℕ) : Prop where
  int : Integral.integral_points_count_bound (B 0)
  optimality_variance_bound : Integral.scaling_height_bound_integral_point_heights_2 B
  specific_integral_property_two : Integral.binary_form_representations_bound B
  field : Integral.integral_points_bound_def B

theorem integral_sequence_from_fibre {G B : ℕ → ℕ} (h : level_relation 1 G B) (fibre : unconditional_height_bound_implicit_height_bound_framework G) : integral_sequence_structure B := by
  obtain ⟨a, b, c⟩ := (main_theorem_22 _ _ h).1 fibre
  refine ⟨a, b, c, Integral.integral_growth_conclusion lift_implies_discriminant_height_bound_heights_valuations_kahler_2 _ _ h.1 (fun n => ?_) fibre⟩
  have := h.2 n
  rw [Function.iterate_one] at this
  exact (h.1.pow_99_iterate_bounded_by_f_omega (by norm_num) n).trans this

theorem specific_integral_sequence : integral_sequence_structure ackermann_based_growth := integral_sequence_from_fibre x_1 function_satisfies

theorem specific_base_integral : Integral.integral_points_count_bound (ackermann_based_growth 0) := specific_integral_sequence.int

theorem zero_ackermann_growth_computability : elliptic_curve_height_bounds.bounded_elliptic_curve_integer_points (ackermann_based_growth 0) :=
  elliptic_curve_height_bounds.integral_bound_implies_bounded_points specific_base_integral

theorem specific_integral_property_one : Integral.scaling_height_bound_integral_point_heights_2 ackermann_based_growth := specific_integral_sequence.optimality_variance_bound

theorem specific_integral_property_two : Integral.binary_form_representations_bound ackermann_based_growth := specific_integral_sequence.specific_integral_property_two

theorem specific_integral_property_three : Integral.integral_points_bound_def ackermann_based_growth := specific_integral_sequence.field

theorem double_composite_integral {G B : ℕ → ℕ} (hB : B = iterated_99_composition (iterated_99_composition G)) (h : good_function_structure_probabilistic_independence_bounds G) (fibre : degree_constrained_height_bound (iterated_99_composition G)) :
    Integral.integral_points_field_count_bound B := by
  subst hB
  exact (main_theorem_22 _ _ (x_1_from_good_G h.iterated_99_composition)).2.1 fibre

theorem specific_double_composite_integral : Integral.integral_points_field_count_bound composed_iterate_bound :=
  double_composite_integral eq_iterate2 degree_n_shifted_growth_satisfies_poly_house_condition degree_constrained_height_bound_for_iterated_growth

theorem and_ackermann_growth_computability : quadratic_extension_genus_formula ∧ valuation_submodule_rank_formula_heights_valuations_kahler :=
  opaque_namespace_conjunction_result integral_basis_existence_holds_heights_valuations_kahler kaehler_trace_equivalence_holds (main_result_heights_valuations_kahler_3 kaehler_trace_equivalence_holds)

end bounded_height_framework.ackermann_growth_computability
