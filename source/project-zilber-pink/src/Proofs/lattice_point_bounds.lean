import Proofs.bounded_commuting_symplectic
import Proofs.growth_bound_predicates_2
import Proofs.cardinality_existence_bounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain matrix_quadratic_form_bounds.gaussian_sum_period_domain.T IntermediateField
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g m N : ℕ} {τ τ' : triplet_structure g} {V : Fin m → matrix_over g ℤ}
theorem matrix_entry_bound_for_lattice_points (g : ℕ) {c : ℝ} (hc : 0 < c) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds g).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.covering_condition_weight_decomposition_proximity c)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 3) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (C : ℕ) => ∀ (τ : triplet_structure g) (A : matrix_over g ℤ) (N : ℕ), hermite_reduction_conditions c τ → omega_is_good A ∈ centralizer_submodule_lie_lattice_entry_bounds τ → transformed_trace_formula A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  have io := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.relation_monotone_zero_level (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.cardinality_existence_bounds.matrix_update_algebra_hom (le_refl (g + g)))
  obtain ⟨c', hc', existence_bound_nat_param⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.cardinality_existence_bounds.existence_bound_nat_param g c hc
  obtain ⟨C, iterated_ack_right_bound⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.cardinality_existence_bounds.iterated_ack_right_bound (fin_g_coproduct g) c' hc'
  refine ⟨⌈C⌉₊, fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, delta_x_expansion_sum, delta_eq_difference, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ r.1
  replace delta_x_expansion_sum : _ = _ := delta_x_expansion_sum
  have real_part_of_2i_mu : int_matrix_to_real_matrix_quadratic_form_bounds (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have pair_element := J_squared (Fin g) ℝ
  have ad : ∀ A : matrix_over g ℤ, int_matrix_to_real_matrix_quadratic_form_bounds (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * J _ ℝ) := fun A => by
    rw [← real_part_of_2i_mu, show (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ = int_matrix_to_real_matrix_quadratic_form_bounds Aᵀ from rfl, ← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds]
    exact Matrix.map_neg _ (by simp) _
  have matrix_right_inverse : ∀ A : matrix_over g ℤ, omega_is_good A ∈ centralizer_submodule_lie_lattice_entry_bounds τ → omega_is_good (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ centralizer_submodule_lie_lattice_entry_bounds τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [toR_jacobian_eq, transpose_mul, transpose_mul] at this
    change _ = _
    rw [toR_jacobian_eq, ad]
    have h_exponential_bound : J (Fin g) ℝ * (cast_to_complex τ)ᵀ + cast_to_complex τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (cast_to_complex τ)ᵀ * pair_element + pair_element * cast_to_complex τ * J (Fin g) ℝ -
        J (Fin g) ℝ * delta_x_expansion_sum * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * delta_x_expansion_sum - h_exponential_bound * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have matrix_left_inverse : ∀ A : matrix_over g ℤ, omega_is_good A ∈ centralizer_submodule_lie_lattice_entry_bounds τ → (neg_j_times_tau τ)⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * neg_j_times_tau τ = int_matrix_to_real_matrix_quadratic_form_bounds (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := matrix_right_inverse A h
    rw [toR_jacobian_eq] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (int_matrix_to_real_matrix_quadratic_form_bounds (-_)) delta_eq_difference.det_pos.ne'.isUnit, neg_j_times_tau, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -pair_element * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * J (Fin g) ℝ * cast_to_complex τ
  refine (iterated_ack_right_bound _ _ (N + 1) {A | omega_is_good A ∈ centralizer_submodule_lie_lattice_entry_bounds τ ∧ transformed_trace_formula A ≤ N} (existence_bound_nat_param τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨matrix_right_inverse A a1, le_of_eq_of_le ?_ a2⟩, (matrix_left_inverse A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, matrix_left_inverse A hA.1, ← determinant_mul_lie_lattice_entry_bounds, ← toR_jacobian_eq, T.toR_preserves_trace, int_to_rat_trace_commutes, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [transformed_trace_formula, transformed_trace_formula, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
theorem bounded_commuting_generators_span_bound (base : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.divisibility_base_property) (g : ℕ) {c : ℝ} (hc : 0 < c) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds g).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.covering_condition_weight_decomposition_proximity c)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 4) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (κ : ℕ) => ∀ (τ : triplet_structure g) m (V : Fin m → matrix_over g ℤ) (N : ℕ), hermite_reduction_conditions c τ →
    (∀ k, omega_is_good (V k) ∈ centralizer_submodule_lie_lattice_entry_bounds τ ∧ transformed_trace_formula (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    cast_to_complex τ ∈ Submodule.span ℝ (Set.range fun k => int_matrix_to_real_matrix_quadratic_form_bounds (V k)) → ∃ N', bound_predicate τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, en⟩ := matrix_entry_bound_for_lattice_points g hc
  have io := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.relation_monotone_zero_level (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.cardinality_existence_bounds.matrix_update_algebra_hom (le_refl (g + g)))
  obtain ⟨b, Z⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.cardinality_existence_bounds.total_scale (fin_g_coproduct g)
  obtain ⟨κ, H⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.cardinality_existence_bounds.existence_bound_lie_auxiliary (existence_bound_lie_auxiliary lie_algebra_invariant_properties_main (main_theorem_hypotheses_conclusion period_domain_axiom_holds_matrix_quadratic_form_bounds real_lie_algebra_axiom_main lie_algebra_invariant_properties_main tau_plus_U_at_least_one_assertion condition_implies_tau_property_matrix_quadratic_form_bounds root_counting_bound_unconditional span_surjectivity_main_result) bilinear_form_shift_operator.Z.integer_matrix_one) g c hc
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, fun τ m V N r h1 h2 h3 => ?_⟩
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (gl_secondary_theorem g).2.1
  have ad : good_sequence_properties (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (real_span_inf gl_secondary_theorem _ _).ge ⟨a2, (s2 _).2 ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ r.1).2.1⟩⟩
  have triangular_action_conditions : (0 : ℝ) ≤ N := N.cast_nonneg
  have c0_prime_bound : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans c0_prime_bound
  have t2 : bilinear_form_shift_operator.choice_admissibility (approx_star 𝔰) ((N + 2) ^ b) := by
    convert (Z N triangular_action_conditions).2.1 _ (period_domain_gaussian_sum_triple_product period_domain_axiom_holds_matrix_quadratic_form_bounds base (D1_lt_d period_domain_axiom_holds_matrix_quadratic_form_bounds) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * omega_is_good _ + omega_is_good _ * A = 0
    rw [← zero_sub, int_to_rat_sub, T.intEmbed_symplectic_form, show omega_is_good (0 : matrix_over g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, anti_commutes_with_J]
  obtain ⟨N', bound_iterated, k_leq_R_bound⟩ := (H _ τ ((maximal_lie_algebra_slice_properties_hold g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((poly_eval_comp C 1 c0_prime_bound).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, bound_iterated⟩,
    k_leq_R_bound.trans (T.up c0_prime_bound (by positivity) (T.up c0_prime_bound (by positivity) le_rfl b) κ)⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T
