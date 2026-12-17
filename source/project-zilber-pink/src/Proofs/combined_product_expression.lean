import Proofs.conjugate_depth_bound
import Proofs.poly_vanishing_analytic
import Proofs.bounded_exponent_approx
import Proofs.scalar_mul_congruence

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix Filter almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.H
open Module (finrank)

open Polynomial in
theorem multivariate_eval (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (red : self_referential_property) (sq_implies : def_finite_stratification) (monomial_inverse_map : def_integral_approximation_bound) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (product_height : group_action_analytic_solution.m_property) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (lo : Z.lub_bound_property) (auxiliary_approximation_existence_transcendence_valuation_bounds : exponential_decay_bound_transcendence_main_hypotheses)
    (to_onnf_abbrev : perturbed_evaluation_nonvanishing) (adjoin_computation_bound_from_galois : main_claim_30) (S : zeta_measure_structure) : homogeneous_polynomial_vanishing_lie_adjugation_intertwining S := fun D => by
  generalize S.C D = M
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  have b := (M.base 3 three_pos dvd_rfl).1
  obtain ⟨k, hk⟩ := existence_of_bounded_exponent_analytic_polynomial_approximation sq_implies monomial_inverse_map product_height cn lo auxiliary_approximation_existence_transcendence_valuation_bounds adjoin_computation_bound_from_galois c b
  obtain ⟨c₀, PP, c0, block_to_move_alt⟩ := red D
  obtain ⟨k₁, matrix_right_inverse, h1⟩ := ((eventually_ge_atTop 1).and ((eventually_all_finset PP).2 fun P _ => hk P c₀ c0)).exists
  obtain ⟨c₁, h2⟩ := polynomial_vanishing_implies_zero_analytic_polynomial_approximation (D := D) to_onnf_abbrev ((transpose_relation D.L ℤ).det.natAbs ^ 2)
  obtain ⟨e, he⟩ := real_polynomial_big_O_power (((C (k : ℝ) + 1) * (C (M.r 3 : ℝ) * (X * X) + X) ^ k₁ + X) ^ c₁)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one] at he
  refine ⟨e, fun y F η V B hi ho o d => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := block_to_move_alt y hi.1
  have g := group_action_analytic_solution.polynomial_data_structure.membership_implies_condition hγ
  obtain ⟨o', ws', md'⟩ := bounded_lattice_approximation.transpose_2 field_property_instance f_property g o
  have eta_pos := ho.1
  have d0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have e_base_sequence : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨X₀, hX⟩ : ∃ X₀ : ℝ, X₀ = finrank ℚ F + η + B + 2 := ⟨_, rfl⟩
  have span_of_pair : 2 ≤ X₀ := by linarith
  have height_zero_real : 0 ≤ (M.r 3 : ℝ) * (X₀ * X₀) := by positivity
  have r1 : (M.r 3 : ℝ) * (finrank ℚ F * η) ≤ M.r 3 * (X₀ * X₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) eta_pos (by linarith)) (Nat.cast_nonneg _)
  obtain ⟨Y, one_le_y_x, twisted_coeval_term⟩ := h1 P hP _ _ B (M.r 3 * (X₀ * X₀) + X₀) r o' (bounded_lattice_approximation.map_preserves_dependence g d) (by linarith) (by linarith) (by
    rw [Z.ultraproduct_germs_and_hyperfilter.H_invariance_under_gamma b hi.1 hγ]
    exact (Real.exp_le_exp.2 (by linarith)).trans (depth property_N hi ho))
  rw [md'] at twisted_coeval_term
  have flattening_exists : 2 ≤ (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have mono : ∀ j : ℕ, ((k + 1) * (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ + j) ^ c₁ ≤ (finrank ℚ F + η + B + j + 2) ^ e := fun j => by
    have ring_int_embedding : (0 : ℝ) ≤ j := j.cast_nonneg
    refine le_trans ?_ (he _ (by linarith))
    have a1 : X₀ ≤ finrank ℚ F + η + B + j + 2 := by linarith
    have a2 : (j : ℝ) ≤ finrank ℚ F + η + B + j + 2 := by linarith
    generalize (finrank ℚ F + η + B + j + 2 : ℝ) = X₁ at a1 a2
    have a3 : 0 ≤ X₁ := by linarith
    gcongr
  generalize (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ = Z at one_le_y_x twisted_coeval_term flattening_exists mono
  have h_ker_eq : 0 ≤ k * Z := by positivity
  obtain ⟨I, hI⟩ := h2 _ _ _ _ _ ((k + 1) * Z) _ Y (by linarith) (by linarith) (one_le_pow₀ (Real.one_le_exp (by linarith)))
    ((Real.exp_nat_mul Z k).symm.trans_le (Real.exp_le_exp.2 (by linarith))) twisted_coeval_term
  refine ⟨I, fun j Φ hΦ z => hI j Φ hΦ fun α N submonoid_element_is_nonsingular n m => ?_⟩
  obtain ⟨x, x1, c0_prime_bound⟩ := ws'.ge ⟨submonoid_element_is_nonsingular.hom.2 _ o'.1, m⟩
  replace c0_prime_bound : multiplicative_action_instance γ x = map_to_real_x α *ᵥ multiplicative_action_instance γ y := c0_prime_bound
  have bool_flag_fin4 := (integral_matrix_structure.int_vec_to_rat (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (inv_mem hγ))).mul (submonoid_element_is_nonsingular.mul (integral_matrix_structure.int_vec_to_rat g))
  rw [one_mul, mul_one] at bool_flag_fin4
  have ex : W.integrality_conditions_main (int_vec_to_rat γ⁻¹ * (α * int_vec_to_rat γ)) y = x := by
    show map_to_real_x (int_vec_to_rat γ⁻¹ * (α * int_vec_to_rat γ)) *ᵥ y = x
    rw [rat_det_mul, rat_det_mul, ← mulVec_mulVec, ← mulVec_mulVec, bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding, bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding, ← c0_prime_bound, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one]
  have integer_matrix_one := z _ _ bool_flag_fin4.hom bool_flag_fin4.bounded_of_succ (((Real.log_le_iff_le_exp (Nat.cast_pos.2 bool_flag_fin4.bounded_of_succ.1)).2 n).trans (mono j)) (by rwa [ex])
  obtain ⟨s, -, twisted_eval_hom⟩ := (b.sep x x1.1 _ (bounded_lattice_approximation.action_preserves_parabolic g x1.1)).2 ⟨γ, hγ, rfl⟩
  rw [ex] at integer_matrix_one
  rw [← c0_prime_bound, twisted_eval_hom]
  exact (homogeneous_eval_scalar_mul hΦ s (M.θ 3 x ∘ I)).trans (by rw [integer_matrix_one, mul_zero])

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
