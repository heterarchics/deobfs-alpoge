import Proofs.valuation_height_structure
import Proofs.coprime_tuple_component_bound
import Proofs.valuation_height_finiteness
import Proofs.triple_lift_properties
import Proofs.bounded_height_growth
import Proofs.iterated_ackermann_bound
import Proofs.computable_height_bounds
import Proofs.poly_degree_coeff_bounds
import Proofs.polynomial_height_bounds
import Proofs.discriminant_log_height
import Proofs.field_height_bounds
import Proofs.field_height_bound
import Proofs.diophantine_infinite_solutions
import Proofs.field_parametrization
import Proofs.coprime_square_lemmas
import Proofs.valuation_ratio_bounds
import Proofs.homogeneous_poly_decomposition
import Proofs.resultant_coefficient_heights
import Proofs.bivariate_poly_substitution
import Proofs.valuation_classification_dedekind
import Proofs.integral_poly_construction
import Proofs.hilbert_irreducibility
import Proofs.multivariate_system_construction
import Proofs.ring_hom_map_preserve
import Proofs.height_one_spectrum
import Proofs.valuation_coefficient_bounds
import Proofs.nonarchimedean_height_estimates
import Proofs.conditional_field_height_bound

namespace bounded_height_framework.four_distinct_indices
open bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4 bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field sharp_mordell_instances.ring_like_structure_on_relation NumberField IsDedekindDomain Height Module

theorem field_sum_zero_from_condition {R : Type} [Field R] {u : Fin 4 → R} (h : valuation_derivation_core.eighth_power_decomposition u) : ∑ i, u i = 0 := by
  obtain ⟨σ, α, A, B, C, E, a, h0, h1, h2, h3, e, e'⟩ := h
  have p : ∀ x y : R, x ^ 8 + y ^ 8 =
      (x ^ 2 + y ^ 2) ^ 4 - 4 * (x * y) ^ 2 * (x ^ 2 + y ^ 2) ^ 2 + 2 * (x * y) ^ 4 := fun x y => by ring
  have p1 := p A B
  have p2 := p C E
  rw [e] at p1
  rw [e'] at p2
  rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
  linear_combination p1 - p2 - h0 - h1 + h2 + h3 + ((C * E) ^ 4 - (A * B) ^ 4) * a

def iterated_double_exp_bound : ℕ → ℕ := iterated_99_composition^[2] fun b => (b + 2) ^ (b + 2)

theorem iterated_double_exp_le_ackermann12 (b : ℕ) : iterated_double_exp_bound b ≤ ack 12 b :=
  (iterate_iterate_ack_bound equal_sums_powers_main.power_dominated_by_ack4_iterate 2 b).trans ((equal_sums_powers_main.ack_iterate_bound_diophantine_approximation_framework_3 6 5 b).trans (equal_sums_powers_main.ack_monotone_right_shift 7 b 5))

theorem iterated_composition_growth_properties {G : ℕ → ℕ} (h : valuation_structure_valuation_core_properties G) :
    equal_sums_powers_main.height_aeval_bounds (iterated_99_composition^[2] G) ∧ compositum_existence_property fun m => iterated_99_composition^[2] G m * (2 * m + 3) :=
  have ring_int_embedding : level_relation 1 G (iterated_99_composition^[1] G) := ⟨h, fun _ => le_rfl⟩
  have aeval_ring_hom_transcendence_composite_result : level_relation 1 (iterated_99_composition^[1] G) (iterated_99_composition^[2] G) := ⟨h.iterate_f_omega_is_fast_growing 1, fun _ => le_rfl⟩
  ⟨diophantine_counting_height_bounds.main_theorem_diophantine_counting_height_bounds_3 _ _ aeval_ring_hom_transcendence_composite_result (heights_valuations_kahler.lift_implies_discriminant_height_bound_heights_valuations_kahler_2 _ _ ring_int_embedding.lift) (diophantine_counting_height_bounds.lift_implies_growth_bound _ _ ring_int_embedding.lift),
    monotone_growth_compositum_bound (h.iterate_f_omega_is_fast_growing 2).1 (heights_valuations_kahler.lift_implies_discriminant_height_bound_heights_valuations_kahler_2 _ _ aeval_ring_hom_transcendence_composite_result.lift)⟩

theorem growth_hierarchy_instance : bounded_model_framework ackermann_shifted (shifted_bound_function_algebraic_independence_bounding ackermann_shifted) iterated_double_exp_bound (fun m => iterated_double_exp_bound m * (2 * m + 3))
    (compose_DCA_with_A_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound E.e_two_arg_function) :=
  have j := iterated_composition_growth_properties (G := fun b => (b + 2) ^ (b + 2)) ⟨fun a b h =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)), fun _ => le_rfl⟩
  main_theorem_conditional_field_height_bounds _ _ _ _ _ (field_property_transfer_field_height_bounds ackermann_shifted_has_good_function_conjunction.2.2.1) (field_property_transfer_A (computable_bound_from_rate placeholder_bounded_height_framework_2)) j.1 j.2 height_invariant_under_embedding_field_height_bounds_3
    height_one_log_sup_ratios shifted_polynomial_homogenization resultant_height_bounds_2 matrix_split_main_theorem (valuation_classification_dedekind negative_inner_sum bounded_valuations_implies_structure_result transcendental_ratio_implies_algebraic_independence_valuation_height_main_results) frame_rational_bounded_height_unconditional
    irreducible_divisibility_extension recursive_step_monotonicity main_field_result field_main_result main_theorem_frame_coprime_factorization main_theorem_6

theorem at_three_eq_ack12_eight : ackermann_shifted 3 = ack 12 8 := congrArg (ack 12) (rfl : 3 + 5 = 8)

theorem field_height_bound_claim : field_height_bound_conjecture :=
  ackermann_implies_height_bound iterated_double_exp_le_ackermann12 (fun d n => (E.le_approximation_framework_2 d n).trans (helper_function_bounded_by_ack4 9 _)) at_three_eq_ack12_eight
    (fun d => congrArg (ack 12) (by omega : 3 + d + 5 = d + 8)) growth_hierarchy_instance

theorem valuation_condition_finiteness_claim : valuation_condition_finiteness := field_lemma_trivial _ (field_property_transfer_A (computable_bound_from_rate placeholder_bounded_height_framework_2))

theorem log_height_bound_or_root_of_unity (F : Type) [Field F] [NumberField F] (s : Fin 4 → F) (h : good_four_tuple s) :
    (valuation_derivation_core.eighth_power_decomposition fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
      logHeight s ≤ ack 13 28 * four_point_valuation_sum s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) :=
  field_height_bound_claim F s h

theorem finite_solution_set_conjecture_instance : Field.finite_solution_set_conjecture := valuation_power_bounds _ _ _ _ _ growth_hierarchy_instance valuation_condition_finiteness_claim

theorem height_bound_with_powers (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : 7 ≤ N) (c x : Fin 4 → F)
    (h : good_four_tuple fun i => c i * x i ^ N) :
    (valuation_derivation_core.eighth_power_decomposition fun i => algebraMap F (AlgebraicClosure F) (c i * x i ^ N)) ∨ logHeight (fun i => c i * x i ^ N) ≤
      ack 13 28 * (fiber_card fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1) +
        ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) :=
  (log_height_bound_or_root_of_unity F _ h).imp_right fun a => a.trans (add_le_add (mul_le_mul_of_nonneg_left (by
    simpa only [div_one] using height_bound_by_nonunit_valuation (t := 1) hN fun i => (div_one _).trans_ne (h.2.1 i))
      (Nat.cast_nonneg _)) le_rfl)

theorem finiteness_of_solutions_valuation_height_main_results (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : 7 ≤ N) (z_sub_x_ne_zero : N ≠ 8) (c : Fin 4 → F) :
    {x : Fin 4 → F | x 0 = 1 ∧ good_four_tuple fun i => c i * x i ^ N}.Finite :=
  finiteness_under_height_log_bound (Nat.cast_nonneg _) valuation_condition_finiteness_claim hN z_sub_x_ne_zero (log_height_bound_or_root_of_unity F)

theorem rational_height_simplification {A : ℕ} {B : ℕ → ℕ} {s : Fin 4 → ℚ} (p : good_four_tuple s)
    (h : (valuation_derivation_core.eighth_power_decomposition fun i => algebraMap ℚ (AlgebraicClosure ℚ) (s i)) ∨
      logHeight s ≤ A * four_point_valuation_sum s + B (finrank ℚ ℚ + 28) * (1 + Real.log |(discr ℚ : ℝ)|)) :
    logHeight s ≤ A * four_point_valuation_sum s + B 29 := by
  simpa [discr_rat] using h.resolve_left (by simpa only [eq_ratCast] using equal_sums_powers_main.conic_square_diophantine_lemmas _ s p)

theorem exponential_inequality_valuation_height_main_results {A B R n : ℕ} (hA : A ≤ B) (hR : R ≠ 0) (h : n ≤ 3 ^ B * R ^ A) : n ≤ (3 * R) ^ B :=
  h.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hR) hA)).trans_eq (mul_pow 3 R B).symm)

theorem integer_component_bound (s : Fin 4 → ℤ) (h : good_four_tuple s) (hg : Finset.univ.gcd s = 1) (i : Fin 4) :
    (s i).natAbs ≤ (3 * equal_sums_powers_main.radical_of_product s) ^ ack 13 29 :=
  exponential_inequality_valuation_height_main_results (ack_mono_right 13 (Nat.le_succ 28)) (Finset.prod_ne_zero_iff.2 fun l hl =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter l hl)).ne_zero)
    (component_bound_for_special_tuple (fun s p => rational_height_simplification (B := ack 13) p (log_height_bound_or_root_of_unity ℚ s p)) s h hg i)

theorem integer_power_product_bound (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ) (hk : ∀ i, 7 ≤ k i) (h : good_four_tuple fun i => c i * x i ^ k i)
    (hg : Finset.univ.gcd x = 1) (i : Fin 4) : (c i * x i ^ k i).natAbs ≤ (3 * (∏ j, c j).natAbs) ^ ack 13 29 :=
  exponential_inequality_valuation_height_main_results (Nat.succ_le_of_lt (ack_strictMono_right 13 (Nat.lt_succ_self 28)))
    (Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => left_ne_zero_of_mul (h.2.1 j)))
    (component_bound_with_coefficients (fun s p => rational_height_simplification (B := ack 13) p (log_height_bound_or_root_of_unity ℚ s p)) c x k hk h hg i)

end bounded_height_framework.four_distinct_indices
