import Proofs.iterated_ackermann_growth_2
import Proofs.heights_valuations_kahler_3
import Proofs.ramsey_growth_lift_properties

namespace bounded_height_framework.iterated_ackermann_composite_2
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 valuation_height_bounds_4 valuation_height_bounds_4.heights_valuations_kahler valuation_height_bounds_4.matrix_filtration_data Polynomial

def ackermann_18_shifted (g : ℕ) : ℕ := ack 18 (g + 5)

def iterated_ackermann_composite_iterated_ackermann_composite_3 : ℕ → ℕ := iterated_99_composition^[16] fun b => ack (4 * b + 21) (b + 5)

theorem ackermann_18_shifted_unfold : ackermann_18_shifted = fun g => ack 18 (g + 5) := Eq.refl ackermann_18_shifted

theorem iterated_ackermann_composite_equals_iter16_ack_formula : iterated_ackermann_composite_iterated_ackermann_composite_3 = iterated_99_composition^[16] fun b => ack (4 * b + 21) (b + 5) := Eq.refl iterated_ackermann_composite_iterated_ackermann_composite_3

theorem ackermann_18_shifted_is_computable : Computable ackermann_18_shifted := ackermann_growth_computability.computable_ack_shifted ackermann_18_shifted_unfold

theorem iterate_composition_16_9_7 {α : Type} (f : α → α) {x y z : α} (hz : z = f^[16] x) (hy : y = f^[9] x) : z = f^[7] y := by
  subst hz hy
  rfl

theorem computable_iter7_preserves_computability {G B : ℕ → ℕ} (hB : B = iterated_99_composition^[7] G) (h : Computable G) : Computable B := by
  subst hB
  generalize 7 = i
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact computability_preservation_result _ ih

theorem iterated_ackermann_composite_equals_iter7_degree_shifted : iterated_ackermann_composite_iterated_ackermann_composite_3 = iterated_99_composition^[7] degree_n_shifted_growth :=
  iterate_composition_16_9_7 iterated_99_composition iterated_ackermann_composite_equals_iter16_ack_formula ackermann_growth_computability.eq_iterate9_ack

theorem iterated_ackermann_composite_is_computable_iterated_ackermann_composite_3 : Computable iterated_ackermann_composite_iterated_ackermann_composite_3 :=
  computable_iter7_preserves_computability iterated_ackermann_composite_equals_iter7_degree_shifted (computability_of_iterated_ack computability_preservation_result)

theorem x_5 : level_relation 5 defined_natural_function_via_opaque_constructor ackermann_18_shifted :=
  ackermann_growth_computability.x_1_ack_bound ackermann_18_shifted_unfold (by norm_num)

theorem x_5_implies {G B : ℕ → ℕ} (h : level_relation 5 G B) (fibre : unconditional_height_bound_implicit_height_bound_framework G) : polynomial_factorization_bound_heights_valuations_kahler B :=
  (heights_valuations_kahler.main_theorem_22 _ _ h).1 fibre

theorem ackermann_18_shifted_satisfies_polynomial_factorization_bound : polynomial_factorization_bound_heights_valuations_kahler ackermann_18_shifted := x_5_implies x_5 function_satisfies

structure good_sequence_structure (B : ℕ → ℕ) : Prop where
  degree : fiber_count_bound_heights_valuations_kahler B
  half_module : zero_set_cardinality_bound_heights_valuations_kahler B
  specific_integral_property_two : Integral.form_solutions_number_field_bound B
  line : collinear_cospherical_decomposition.euclidean_plane_large_set_collinear_or_cospherical (B 0)
  holds : collinear_cospherical_decomposition.bounded_points_no_3collinear_no_4cospherical (B 0)
  decomposition_2 : quadratic_field_height_bounds.collinear_or_cospherical_decomposition (B 0)

theorem iter7_preserves_good_sequence {G B : ℕ → ℕ} (hB : B = iterated_99_composition^[7] G) (h : good_function_structure_probabilistic_independence_bounds G) (all : pairwise_property G) : good_sequence_structure B := by
  subst hB
  have frames := all.1
  have up : ∀ i k n, k + i ≤ n → level_relation k (iterated_99_composition^[i] G) (iterated_99_composition^[n] G) := fun i k n hn => ⟨h.iterate_f_omega_is_fast_growing i, fun b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← Function.iterate_add_apply]
    exact h.iterate_f_omega_monotone (k + i) j b⟩
  have first : ∀ n, 1 ≤ n → degree_constrained_height_bound (iterated_99_composition^[n] G) := fun n hn =>
    (growth_function_transfer (by simpa only [Function.iterate_zero_apply] using up 0 1 n hn)).2 frames
  have c₆ := (heights_valuations_kahler.main_theorem_22 _ _ (up 1 5 6 le_rfl)).2 (first 1 le_rfl)
  have c7_nonneg := (heights_valuations_kahler.main_theorem_22 _ _ (up 1 5 7 (by norm_num))).2 (first 1 le_rfl)
  have f₆ := first 6 (by norm_num)
  have h_triple_2 := quadratic_field_height_bounds.ramsey_graham_conjecture_statement_holds _ _ (up 6 1 7 le_rfl) f₆ c₆.1 c₆.2
  exact ⟨c7_nonneg.1, c7_nonneg.2, (ackermann_growth_computability.main_theorem_22 _ _ (up 6 1 7 le_rfl)).2.2 c₆.2, h_triple_2.1, h_triple_2.2,
    quadratic_field_height_bounds.opaque_sum_property (up 6 (0 + 1) 7 le_rfl).lift f₆ c₆.1 c₆.2⟩

theorem invariant_2 : good_sequence_structure iterated_ackermann_composite_iterated_ackermann_composite_3 :=
  iter7_preserves_good_sequence iterated_ackermann_composite_equals_iter7_degree_shifted ackermann_growth_computability.degree_n_shifted_growth_satisfies_poly_house_condition pairwise_degree_shift_growth.pairwise_property_degree_n_shifted_growth

theorem iterated_ackermann_composite_satisfies_fiber_count_bound : fiber_count_bound_heights_valuations_kahler iterated_ackermann_composite_iterated_ackermann_composite_3 := invariant_2.degree

theorem iterated_ackermann_composite_satisfies_zero_set_cardinality_bound : zero_set_cardinality_bound_heights_valuations_kahler iterated_ackermann_composite_iterated_ackermann_composite_3 := invariant_2.half_module

theorem iterated_ackermann_composite_is_integral : Integral.form_solutions_number_field_bound iterated_ackermann_composite_iterated_ackermann_composite_3 := invariant_2.specific_integral_property_two

theorem zero_has : collinear_cospherical_decomposition.euclidean_plane_large_set_collinear_or_cospherical (iterated_ackermann_composite_iterated_ackermann_composite_3 0) := invariant_2.line

theorem iterated_ackermann_composite_at_zero_satisfies_opaque_predicate_a : collinear_cospherical_decomposition.bounded_points_no_3collinear_no_4cospherical (iterated_ackermann_composite_iterated_ackermann_composite_3 0) := invariant_2.holds

theorem iterated_ackermann_composite_at_zero_satisfies_opaque_predicate_b : quadratic_field_height_bounds.collinear_or_cospherical_decomposition (iterated_ackermann_composite_iterated_ackermann_composite_3 0) := invariant_2.decomposition_2

theorem opaque_claim : quadratic_extension_genus_formula := ackermann_growth_computability.and_ackermann_growth_computability.1

theorem opaque_claim_2 : valuation_submodule_rank_formula_heights_valuations_kahler := ackermann_growth_computability.and_ackermann_growth_computability.2

theorem existence_of_field_extension_with_opaque_properties (F : Type) [Field F] [CharZero F] {c : F} (hc : c ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (t y : K), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K ∧ 2 ≤ complexity_degree F K ∧
      entropy_axioms_full (C (C 1) * X ^ 4 - C (X ^ 4 - C c)) t y := by
  have h : Integral.squarefree_degree_n_or_n_minus_one 4 (X ^ 4 - C c : F[X]) :=
    ⟨(separable_X_pow_sub_C c (by norm_num) hc).squarefree, Or.inl natDegree_X_pow_sub_C⟩
  obtain ⟨K, _, _, t, y, -, hK, hm, -⟩ := Integral.existence_of_derivation_extension_main F 4 (X ^ 4 - C c) 1 (by norm_num) one_ne_zero h.1
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  exact ⟨K, _, _, t, y, hK, Integral.main_implication_chain_1_integral_point_heights_2 (integral_basis_to_valuation_existence integral_basis_existence_holds_heights_valuations_kahler kaehler_trace_equivalence_holds) (main_result_heights_valuations_kahler_3 kaehler_trace_equivalence_holds)
    kaehler_trace_equivalence_holds F K 4 _ 1 t y le_rfl one_ne_zero h hK hm, hm⟩

end bounded_height_framework.iterated_ackermann_composite_2
