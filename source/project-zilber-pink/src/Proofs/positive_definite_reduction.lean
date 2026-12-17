import Proofs.posdef_matrix_diagonalization
import Proofs.growth_bound_predicates_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.R
open Matrix matrix_quadratic_form_bounds
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
theorem positive_definite_reduction_existence (red : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.self_referential_property) (choice_q_H_pi_bound : symplectic_action_axiom) (n : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 3) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.covering_condition_weight_decomposition_proximity fun (c : ℝ) => 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
    ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), p_adic_condition c ((int_matrix_to_real_matrix_quadratic_form_bounds P.1)ᵀ * Q * int_matrix_to_real_matrix_quadratic_form_bounds P.1) χ := by
  refine (red n).compose_bounded_search_witness fun c ⟨hc, H⟩ => ⟨hc, fun Q hQ => ?_⟩
  obtain ⟨l, hl, L⟩ := torus_fourier_theta_series.posdef_matrix_lower_bound_torus_fourier_theta_series hQ
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (t * l) = 2 := ⟨2 / (c ^ 2 * l), by positivity, by field_simp⟩
  have prime_ideal := hQ.smul ht
  have im : (Complex.I • (t • Q).map Complex.ofReal).map Complex.im = t • Q := by ext; simp
  have re : (Complex.I • (t • Q).map Complex.ofReal).map Complex.re = 0 := by ext; simp
  have hτ : Complex.I • (t • Q).map Complex.ofReal ∈ symm_implies n :=
    ⟨((show (t • Q).IsSymm from prime_ideal.1).map _).smul _, im.symm ▸ prime_ideal⟩
  obtain ⟨γ, ⟨witt_trunc_lift, indexed_family_pullback_along_sigma⟩, r1, r2, minimum_exponential_sum_implies_zero_derivative, -⟩ := H _ hτ
  have x := (torus_fourier_theta_series.integral_conj_preserves_set_and_commutation choice_q_H_pi_bound γ hτ).2
  have sp := SymplecticGroup.mem_iff.1 γ.2
  have sY : ((matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 (Complex.I • (t • Q).map Complex.ofReal)).map Complex.im).IsSymm := indexed_family_pullback_along_sigma.1
  generalize matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 _ = τ at *
  rw [← fromBlocks_toBlocks γ.1] at x sp
  generalize γ.1.toBlocks₁₁ = A, γ.1.toBlocks₁₂ = B, γ.1.toBlocks₂₁ = C, γ.1.toBlocks₂₂ = D at x sp
  rw [show torus_fourier_theta_series.over_morphism_component_properties (fromBlocks A B C D) = fromBlocks (int_matrix_to_real_matrix_quadratic_form_bounds A) (int_matrix_to_real_matrix_quadratic_form_bounds B) (int_matrix_to_real_matrix_quadratic_form_bounds C) (int_matrix_to_real_matrix_quadratic_form_bounds D) from fromBlocks_map _ _ _ _ _,
    cast_to_complex, cast_to_complex, im, re] at x
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero] at x sp
  change ∀ i, c ≤ (τ.map Complex.im) i i at r1
  change ∀ i j, c * |(τ.map Complex.im) i j| ≤ (τ.map Complex.im) i i at r2
  change ∀ m : Fin n → ℝ, c * ∑ i, (τ.map Complex.im) i i * m i ^ 2 ≤ _ at minimum_exponential_sum_implies_zero_derivative
  generalize τ.map Complex.im = Y, τ.map Complex.re = X at *
  have h_indep_8 := indexed_family_pullback_along_sigma.det_pos.ne'.isUnit
  have s1 : int_matrix_to_real_matrix_quadratic_form_bounds B * (int_matrix_to_real_matrix_quadratic_form_bounds C)ᵀ + -(int_matrix_to_real_matrix_quadratic_form_bounds A * (int_matrix_to_real_matrix_quadratic_form_bounds D)ᵀ) = -1 := by
    have := congrArg torus_fourier_theta_series.over_morphism_component_properties sp.2.1
    simp only [map_add, map_neg, map_mul, map_one] at this; exact this
  have s2 : int_matrix_to_real_matrix_quadratic_form_bounds D * (int_matrix_to_real_matrix_quadratic_form_bounds C)ᵀ + -(int_matrix_to_real_matrix_quadratic_form_bounds C * (int_matrix_to_real_matrix_quadratic_form_bounds D)ᵀ) = 0 := by
    have := congrArg torus_fourier_theta_series.over_morphism_component_properties sp.2.2.2
    simp only [map_add, map_neg, map_mul, map_zero] at this; exact this
  have S : int_matrix_to_real_matrix_quadratic_form_bounds D * (t • Q)⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds D)ᵀ + int_matrix_to_real_matrix_quadratic_form_bounds C * (t • Q) * (int_matrix_to_real_matrix_quadratic_form_bounds C)ᵀ = Y⁻¹ := by
    linear_combination (norm := noncomm_ring) x.2.2.1 * (int_matrix_to_real_matrix_quadratic_form_bounds D)ᵀ - x.2.2.2 * (int_matrix_to_real_matrix_quadratic_form_bounds C)ᵀ - Y⁻¹ * s1 + Y⁻¹ * X * s2
  obtain rfl : C = 0 := by
    ext i j
    by_contra h0
    have a1 : (1 : ℝ) ≤ int_matrix_to_real_matrix_quadratic_form_bounds C i j ^ 2 := by
      simpa [int_matrix_to_real_matrix_quadratic_form_bounds] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    have a2 := (mul_le_mul_of_nonneg_left (a1.trans (Finset.single_le_sum (f := fun j => int_matrix_to_real_matrix_quadratic_form_bounds C i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) hl.le).trans (L (int_matrix_to_real_matrix_quadratic_form_bounds C i))
    have a3 : 0 ≤ (int_matrix_to_real_matrix_quadratic_form_bounds D * (t • Q)⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds D)ᵀ) i i := (prime_ideal.inv.posSemidef.mul_mul_conjTranspose_same _).diag_nonneg
    have a_le_t_minus_invR_times_J_with_Q : (int_matrix_to_real_matrix_quadratic_form_bounds C * (t • Q) * (int_matrix_to_real_matrix_quadratic_form_bounds C)ᵀ) i i = t * (int_matrix_to_real_matrix_quadratic_form_bounds C i ⬝ᵥ Q *ᵥ int_matrix_to_real_matrix_quadratic_form_bounds C i) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; rfl
    have ackermann_bound_by_A := congrFun (congrFun S i) i
    have iterate_ack_four_le_ack_six := minimum_exponential_sum_implies_zero_derivative (Y⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ h_indep_8, one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at iterate_ack_four_le_ack_six
    have a7 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => Y k k * Y⁻¹.col i k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (r1 k)) (sq_nonneg _)) (Finset.mem_univ i)) hc.le).trans iterate_ack_four_le_ack_six
    rw [Matrix.add_apply, a_le_t_minus_invR_times_J_with_Q] at ackermann_bound_by_A
    have iterated_ackermann_bound_galois_descent_iterated_bounds : t * l ≤ Y⁻¹ i i := by nlinarith
    have a_9_le_g_r := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (r1 i) (sq_nonneg (Y⁻¹ i i))) hc.le
    change c * (Y i i * Y⁻¹ i i ^ 2) ≤ Y⁻¹ i i at a7
    have := mul_pos ht hl
    nlinarith [mul_le_mul_of_nonneg_left iterated_ackermann_bound_galois_descent_iterated_bounds (mul_nonneg (sq_nonneg c) (this.le.trans iterated_ackermann_bound_galois_descent_iterated_bounds))]
  have z : int_matrix_to_real_matrix_quadratic_form_bounds (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have i_two_ge_one : D * Aᵀ = 1 := by simpa using sp.2.2.1
  have inv_gamma_mul_eq_one : int_matrix_to_real_matrix_quadratic_form_bounds D * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ = 1 := (map_preserves_matrix_multiplication D Aᵀ).symm.trans (i_two_ge_one ▸ map_one torus_fourier_theta_series.over_morphism_component_properties)
  have y : int_matrix_to_real_matrix_quadratic_form_bounds A * Q * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ = t⁻¹ • Y := by
    have := x.2.2.1
    rw [z, Matrix.mul_zero, neg_zero, add_zero] at this
    rw [eq_inv_smul_iff₀ ht.ne', ← Matrix.smul_mul, ← Matrix.mul_smul]
    nth_rewrite 1 [← mul_nonsing_inv_cancel_left _ (int_matrix_to_real_matrix_quadratic_form_bounds A) h_indep_8]
    rw [← this, mul_assoc Y, nonsing_inv_mul_cancel_right _ _ prime_ideal.det_pos.ne'.isUnit, mul_assoc, inv_gamma_mul_eq_one, mul_one]
  have sc_inv_lam_pow_c := inv_pos.2 ht
  refine ⟨⟨Aᵀ, D, mul_eq_one_comm.1 i_two_ge_one, i_two_ge_one⟩, fun i => t⁻¹ * Y i i, (show _ = _ from y).symm ▸
    ⟨sY.smul _, fun i => mul_pos sc_inv_lam_pow_c (hc.trans_le (r1 i)), fun i j => ?_, fun m => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos sc_inv_lam_pow_c, mul_left_comm]; exact mul_le_mul_of_nonneg_left (r2 i j) sc_inv_lam_pow_c.le
  · simp only [mul_assoc, ← Finset.mul_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (minimum_exponential_sum_implies_zero_derivative m) sc_inv_lam_pow_c.le
end almost_complex_lattice_automorphic.R
