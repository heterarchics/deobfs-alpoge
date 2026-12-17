import Proofs.posdef_matrix_diagonalization
import Proofs.bounded_lattice_approximation_2
set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.R
open Matrix almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds p_adic_condition)
open scoped Kronecker
variable {n : ℕ} {L : structure_alt_jac n} {y z : vec_2 n ℝ}

theorem lie_algebra_property_transfer (iterated_ack_right_bound : matrix_quadratic_form_bounds.ring_hom_row_transfer) : def_integral_approximation_bound := fun D P c hc => by
  obtain ⟨C, H⟩ := property_B_monotone_in_R iterated_ack_right_bound (Fin D.n) hc
  refine ⟨∑ i, ∑ j, ∑ l, ∑ k, |(P.1 i k : ℝ)| * (|C| * (D.n + 1)) * |(P⁻¹.1 l j : ℝ)|, fun U y N ⟨hy, χ, w⟩ o d => ?_⟩
  choose b bound_iterated k_leq_R_bound using fun i => d.2 (Pi.single i 1)
  let v : sq_matrix D.n ℤ := (of b)ᵀ
  have e1 : ∀ a, cast_vec_int_to_rat (v *ᵥ a) = ∑ i, (a i : ℚ) • cast_vec_int_to_rat (b i) := fun a => by ext; simp [v, cast_vec_int_to_rat, mulVec, dotProduct, mul_comm]
  have e2 : ∀ a : vec_2 D.n ℤ, cast_vec_int_to_rat a = ∑ i, (a i : ℚ) • cast_vec_int_to_rat (Pi.single i 1) := fun a => by ext; simp [cast_vec_int_to_rat, Pi.single_apply]
  have r1 : ∀ x, int_matrix_to_real_matrix_quadratic_form_bounds v *ᵥ x ∈ real_span_lie U := fun x => by
    rw [show int_matrix_to_real_matrix_quadratic_form_bounds v *ᵥ x = ∑ i, x i • int_to_rat_coe (cast_vec_int_to_rat (b i)) by ext; simp [v, int_to_rat_coe, cast_vec_int_to_rat, int_matrix_to_real_matrix_quadratic_form_bounds, mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bounded_lattice_approximation.toR_mem_span_toR (bound_iterated i))
  have r2 : ∀ x ∈ real_span_lie U, (((N : ℝ) • 1 - int_matrix_to_real_matrix_quadratic_form_bounds v)ᵀ * transpose_relation D.L ℝ) *ᵥ x = 0 := fun x hx =>
    bounded_lattice_approximation.span_map_eq_map_span (mulVecLin _) ⊥ (fun a ha => funext fun i => by
      have := bounded_lattice_approximation.dot_prod_coe_commute ((N : ℚ) • cast_vec_int_to_rat (Pi.single i 1) - cast_vec_int_to_rat (b i)) a
      rw [k_leq_R_bound i a ha, Rat.cast_zero] at this
      rw [mulVecLin_apply, ← mulVec_mulVec]
      refine Eq.trans (congrArg (· ⬝ᵥ _) (funext fun k => ?_)) this
      by_cases h : k = i <;> simp [v, int_to_rat_coe, cast_vec_int_to_rat, int_matrix_to_real_matrix_quadratic_form_bounds, h]) hx
  have minimum_exponential_sum_implies_zero_derivative : ((N : ℝ) • 1 - int_matrix_to_real_matrix_quadratic_form_bounds v)ᵀ * D.real_quadratic_operator y * int_matrix_to_real_matrix_quadratic_form_bounds v = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have := r2 _ (bounded_lattice_approximation.mulVec_mem_extension o (r1 (Pi.single i 1)))
    rw [mulVec_mulVec, mulVec_mulVec, mul_assoc _ (transpose_relation D.L ℝ)] at this
    rw [zero_mulVec, show D.real_quadratic_operator y = -(transpose_relation D.L ℝ * left_mult_conjugation D.L y) from rfl, mul_neg, neg_mul, neg_mulVec, this, neg_zero]
  have triangular_action_conditions : (0 : ℝ) < N := Nat.cast_pos.2 d.1
  have witt_trunc_lift : (D.real_quadratic_operator y)ᵀ = D.real_quadratic_operator y := (bounded_lattice_approximation.posDef_bounded_lattice_approximation hy).1
  have u := (bounded_lattice_approximation.posDef_bounded_lattice_approximation hy).det_pos.ne'
  rw [transpose_sub, transpose_smul, transpose_one, sub_mul, sub_mul, sub_eq_zero, smul_mul_assoc, one_mul,
    smul_mul_assoc] at minimum_exponential_sum_implies_zero_derivative
  have s : (int_matrix_to_real_matrix_quadratic_form_bounds v)ᵀ * D.real_quadratic_operator y = D.real_quadratic_operator y * int_matrix_to_real_matrix_quadratic_form_bounds v := smul_right_injective _ triangular_action_conditions.ne' (by
    have := congrArg transpose minimum_exponential_sum_implies_zero_derivative
    simp only [transpose_smul, transpose_mul, witt_trunc_lift, transpose_transpose, ← mul_assoc] at this
    exact this.trans minimum_exponential_sum_implies_zero_derivative.symm)
  have q : int_matrix_to_real_matrix_quadratic_form_bounds v * int_matrix_to_real_matrix_quadratic_form_bounds v = (N : ℝ) • int_matrix_to_real_matrix_quadratic_form_bounds v := by
    rw [← nonsing_inv_mul_cancel_left _ (int_matrix_to_real_matrix_quadratic_form_bounds v * int_matrix_to_real_matrix_quadratic_form_bounds v) u.isUnit, ← mul_assoc (D.real_quadratic_operator y), ← s, ← minimum_exponential_sum_implies_zero_derivative, mul_smul_comm,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := idempotent_matrix_trace_is_integer_matrix_lie_algebra_results (e := (N : ℝ)⁻¹ • int_matrix_to_real_matrix_quadratic_form_bounds v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ triangular_action_conditions.ne'])
  have B := H _ v P.1 P⁻¹.1 χ ((D.n + 1) * N ^ 2) P.mul_inv w u s (by positivity) (by
    rw [trace_smul, inv_smul_eq_iff₀ triangular_action_conditions.ne'] at matrix_left_inverse
    have : (k : ℝ) ≤ D.n := by exact_mod_cast matrix_right_inverse.trans_eq (Fintype.card_fin _)
    rw [q, trace_smul, matrix_left_inverse, smul_eq_mul, smul_eq_mul]; nlinarith [mul_pos triangular_action_conditions triangular_action_conditions])
  refine ⟨v, fun i j => ?_, fun a => ⟨e1 a ▸ U.sum_mem fun i _ => U.smul_mem _ (bound_iterated i), fun x hx => ?_⟩⟩
  · have e : v = P.1 * (P⁻¹.1 * v * P.1) * P⁻¹.1 := by
      simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    generalize P⁻¹.1 * v * P.1 = v' at B e
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ∑ l, ∑ k, |(P.1 i k : ℝ)| * (|C| * (D.n + 1)) * |(P⁻¹.1 l j : ℝ)|)
        (fun _ _ => by positivity) (Finset.mem_univ i))) (sq_nonneg _))
    simp only [e, mul_apply, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => ?_))
    rw [abs_mul, abs_mul, mul_right_comm _ _ ((N : ℝ) ^ 2), mul_assoc _ _ ((N : ℝ) ^ 2), mul_assoc |C|]
    gcongr
    exact (B k l).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  · rw [e1, e2 a, Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, k_leq_R_bound i x hx, smul_zero]

end almost_complex_lattice_automorphic.R
