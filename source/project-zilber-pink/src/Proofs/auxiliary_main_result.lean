import Proofs.sl2_triple_p_adic_approximation
import Proofs.growth_bound_predicates_2
import Proofs.bounded_power_divisibility
import Proofs.graded_sequence_growth
import Proofs.metric_decomp_properties
import Proofs.bounded_multiplicity
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
open Matrix Filter Topology almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.p_adic_complete_regular MeasureTheory RealInnerProductSpace
open W (height_growth_structure over_morphism_component_properties integrality_conditions_main compatible_subring_structure section_data)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2 (rho_structure)
open H.valuation_injectivity_ring_hom (polynomial_growth_power)
theorem auxiliary_main_result (proj_second_component : domain_regular_axiom) (gp : gl_n_over_l) (num : metric_dominations_property) (fromBlocks_anti_commutator_with_J : polynomial_bound_property_matrix_determinant_diophantine_approximation_2) (property_downward : descent_approximation_framework.joint_property_prop) (tr : lie_algebra_padic_definitions) (theta_specialization : isomorphism_existence) (gamma_existence_2 : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (matrix_eval_at_one : density_of_submonoid_orbit)
    (map_preserves_matrix : nilpotent_exp_approximation) (atom_2 : bounded_multiplicity_condition_matrix_determinant_diophantine_approximation) (exists_commute : field_adjoin_bound_condition_matrix_determinant_diophantine_approximation) : hypothesis_lattice_point_approximation := by
  intro D₀ y₀ t₀ cut n
  obtain ⟨s₀, -, linear_form_in_ideal, y0_in_domain_X⟩ := cut.exists_decomposition
  obtain ⟨r, hr, ackermann_growth_bound_theta_height_main_proofs, Z₀, T₀, hz⟩ := prime_existence_with_integral_bound linear_form_in_ideal
  obtain ⟨abs_le_one_cases, quarter_min⟩ := valuation_existence_with_norm_bound_sl2_triple_approximation T₀ hz
  obtain ⟨d, coefficient_true_branch⟩ := descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.bounded_power_divisibility num exists_commute s₀ y0_in_domain_X n
  obtain ⟨c1, -, num⟩ := num n
  obtain ⟨c2, fromBlocks_anti_commutator_with_J⟩ := fromBlocks_anti_commutator_with_J n
  obtain ⟨main_result_step_three, atom_2⟩ := atom_2 n
  have := Fact.mk gp
  obtain ⟨c, hc⟩ := tower_growth_inequality_sl2_triple_approximation n r d c1 c2 abs_le_one_cases main_result_step_three
  refine ⟨c, (), trivial, fun D ι X t sp le b _ Z h hh real_commutation_property => ?_⟩
  obtain ⟨Z', ν, T, n1, shift_two, degree_triple, square_cubic_bound⟩ := quarter_min D ι X b
  replace coefficient_true_branch := coefficient_true_branch D ι X sp le b
  replace fromBlocks_anti_commutator_with_J := fromBlocks_anti_commutator_with_J D X le sp b.2.2.2.2.1 3
  obtain ⟨p, m, v1, v2, v3⟩ := atom_2 D X le sp b.2.2.2.2.1
  have hu := fun α => map_into_target_under_integral_condition (r := r) (α := α) (by omega) fun α q => property_downward D α q sp
  replace hc := hc (X + Z + 2) (by omega)
  generalize integrality_conditions_main ι y₀ = y at coefficient_true_branch real_commutation_property ⊢
  have hy := coefficient_true_branch.1
  have nn : ∀ v, 0 ≤ evaluation_norm_bound D y v := fun v => (X_mem_domain_of_L hy).2.posSemidef.dotProduct_mulVec_nonneg v
  try dsimp only at hc
  generalize hW : (X + Z + 2 + (X + Z + 2) ^ d) ^ c2 = W at hc
  generalize hE : 16 * c1 * W + 2 + 16 * (X + Z + 2) = E at hc
  generalize hY : 2 * ((2 * ((2 * n ^ 4 * (1 + main_result_step_three) ^ c1 * E + 1) * (1 + main_result_step_three) ^ c1) + 1) ^ n) ^ n * (X + Z + 2) ^ main_result_step_three = Y at hc
  have op : ∀ x ∈ D.X, ∀ x' ∈ D.X, coercion_difference D x' x ≤ main_result_step_three ^ 2 → ∀ v, 0 ≤ evaluation_norm_bound D x' v → evaluation_norm_bound D x v ≤ ((1 + main_result_step_three) ^ c1 : ℕ) ^ 2 * evaluation_norm_bound D x' v :=
    fun x a x' b l v p => ((num D le x a x' b).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (le_trans (by
      have := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg main_result_step_three, l⟩
      push_cast; gcongr) (le_self_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) two_ne_zero)) p)
  have combine_tori : ∀ (Z' : ℕ) x, section_data D Z' x → X + Z' + 2 ≤ X + Z + 2 + (X + Z + 2) ^ d → ∀ γ ∈ D.tag_of 3, γ ≠ 1 →
      1 ≤ W * coercion_difference D x (multiplicative_action_instance γ x) := fun Z' x a l γ m n => (((fromBlocks_anti_commutator_with_J Z' x a).2 γ m n dvd_rfl).1).trans (mul_le_mul_of_nonneg_right
    (by rw [← hW]; exact_mod_cast Nat.pow_le_pow_left l c2) ((X_mem_domain_of_L a.1).2.posSemidef.dotProduct_mulVec_nonneg _))
  obtain ⟨α, a1, g, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := p_adic_approximation_main_sl2_triple_approximation (main_approximation_holds gamma_existence_2 choice_q_H_pi_bound) matrix_eval_at_one map_preserves_matrix sp ackermann_growth_bound_theta_height_main_proofs T n1 shift_two degree_triple hu hy ⟨h, hh⟩ (c := main_result_step_three) (V := (X + Z + 2) ^ main_result_step_three)
    (R := (1 + main_result_step_three) ^ c1) (E := E) (W := W) (num D le y hy y hy).2.2.2.2.2.2.1 (by omega) (fun g l => by
      have gy := (gamma_in_level3_implies_L_property g).2 y hy
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have := op y hy _ gy (((proj_second_component D y hy).2.2.1 _ gy).2.2.1 ▸ l) (g.1 *ᵥ v)
        rw [gamma_invariance] at this
        exact this (nn v)
      exact (group_action_analytic_chart_data.rho_structure.diag_inv_congruence (gamma_in_level3_implies_L_property g).1 y v).ge.trans (op _ gy y hy l v (nn v)))
    (fun x e => e.elim (fun e => e ▸ combine_tori _ y coefficient_true_branch (by
      have : (X + 2) ^ d ≤ (X + Z + 2) ^ d := by gcongr; omega
      omega)) fun e => e ▸ combine_tori Z _ real_commutation_property (by omega)) v1 v2 (fun s => (v3 s).trans (by push_cast; gcongr; simp))
    (j := Nat.log 2 Y + 1) (lt_of_le_of_lt (by
      rw [← hY]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow (pow_le_pow (by gcongr) (by omega) le)
        (Nat.one_le_pow _ _ (by omega)) le))) (Nat.lt_pow_succ_log_self one_lt_two Y))
  refine ⟨α, ⟨member_implies_condition a1, hu α a1, (norm_bound_implies_membership a1 (Nat.succ_ne_zero _) (a3.trans ?_)).imp fun q h => ⟨h.1, h.2.1.trans hc, h.2.2⟩⟩, fun v => ?_⟩
  · have : ((2 ^ abs_le_one_cases) ^ 4) ^ (Nat.log 2 Y + 1 + 1) * (X + 2) ^ abs_le_one_cases ≤ (4 * Y) ^ (abs_le_one_cases * 4) * (X + Z + 2) ^ abs_le_one_cases := by
      have := Nat.pow_log_le_self 2 (show Y ≠ 0 by rw [← hY]; positivity)
      rw [← pow_mul 2, pow_right_comm]
      gcongr <;> omega
    rw [Nat.cast_succ]
    exact add_le_add_left ((square_cubic_bound g _ a2).trans (by exact_mod_cast this)) 1
  have A_succ2_E1 : (16 * Z + 1 : ℝ) ≤ E := by exact_mod_cast (by omega : 16 * Z + 1 ≤ E)
  have edge_valuation_dichotomy : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  refine (mul_le_mul_of_nonneg_left (a_le_t_minus_invR_times_J_with_Q v) edge_valuation_dichotomy).trans (mul_assoc _ _ (evaluation_norm_bound D y v) ▸ mul_le_of_le_one_left (nn v) ?_)
  rw [div_pow, mul_div_assoc', div_le_one (pow_pos (by linarith) 2)]
  nlinarith
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
