import Proofs.monotone_in_bound
import Proofs.ominimal_definability
import Proofs.hat_predicate_establishment
import Proofs.ackermann_growth_bounds_4
import Proofs.lie_algebra_transfer

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds p_adic_condition)

theorem integer_entry_bound_from_approximation {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ} (hR : growth_param_conditions R) (hn : D.n ≤ R) {U : nat_le_mul_class D.n} {y : vec_2 D.n ℝ} {N : ℕ} {v : sq_matrix D.n ℤ}
    {P : gl_int D.n} (hP : pure_shimura_bounds_composite_structure R P) (hr : D.approximable_by_witness P (1 / R) y) (o : D.compatible_tau_lie U y) (d : D.projection_structure_step_filtration_projection U N v) (i j : Fin D.n) :
    |(v i j : ℝ)| ≤ (D.n : ℝ) ^ 2 * ((R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R) := by
  obtain ⟨hy, χ, w⟩ := hr
  obtain ⟨b, rfl⟩ : ∃ b : Fin D.n → vec_2 D.n ℤ, v = (of b)ᵀ :=
    ⟨fun i => v *ᵥ Pi.single i 1, by ext k i; simp [mulVec_single_one]⟩
  have hb : ∀ i, (of b)ᵀ *ᵥ Pi.single i 1 = b i := fun i => by ext k; simp [mulVec_single_one]
  have bound_iterated : ∀ i, cast_vec_int_to_rat (b i) ∈ U := fun i => hb i ▸ (d.2 (Pi.single i 1)).1
  have k_leq_R_bound : ∀ i, ∀ x ∈ U, ((N : ℚ) • cast_vec_int_to_rat (Pi.single i 1) - cast_vec_int_to_rat (b i)) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0 := fun i =>
    hb i ▸ (d.2 (Pi.single i 1)).2
  set v : sq_matrix D.n ℤ := (of b)ᵀ with boolean_component_weight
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
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := almost_complex_lattice_automorphic.R.idempotent_matrix_trace_is_integer_matrix_lie_algebra_results (e := (N : ℝ)⁻¹ • int_matrix_to_real_matrix_quadratic_form_bounds v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ triangular_action_conditions.ne'])
  have B := hat_predicate_holds (Fin D.n) R hR (by simpa using hn) (D.real_quadratic_operator y) (int_matrix_to_real_matrix_quadratic_form_bounds v) (int_matrix_to_real_matrix_quadratic_form_bounds P.1) (int_matrix_to_real_matrix_quadratic_form_bounds P⁻¹.1) (P⁻¹.1 * v * P.1) χ
    ((D.n + 1) * N ^ 2) (by rw [← almost_complex_lattice_automorphic.R.map_preserves_matrix_multiplication, P.mul_inv]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
    (by simp only [almost_complex_lattice_automorphic.R.map_preserves_matrix_multiplication]) w u s (by positivity) (by
      rw [trace_smul, inv_smul_eq_iff₀ triangular_action_conditions.ne'] at matrix_left_inverse
      have : (k : ℝ) ≤ D.n := by exact_mod_cast matrix_right_inverse.trans_eq (Fintype.card_fin _)
      rw [q, trace_smul, matrix_left_inverse, smul_eq_mul, smul_eq_mul]; nlinarith [mul_pos triangular_action_conditions triangular_action_conditions])
  have e : v = P.1 * (P⁻¹.1 * v * P.1) * P⁻¹.1 := by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
  generalize P⁻¹.1 * v * P.1 = v' at B e
  have c : ∀ l k, |(P.1 i k : ℝ) * v' k l * P⁻¹.1 l j| ≤ (R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R := fun l k => by
    have p1 : |(P.1 i k : ℝ)| ≤ R := by exact_mod_cast (hP i k).1
    have p2 : |(P⁻¹.1 l j : ℝ)| ≤ R := by exact_mod_cast (hP l j).2
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul p1 (B k l) (abs_nonneg _) (Nat.cast_nonneg _)) p2 (abs_nonneg _) (by positivity)
  calc |(v i j : ℝ)| = |∑ l, ∑ k, (P.1 i k : ℝ) * v' k l * P⁻¹.1 l j| := by
        rw [e]; simp only [mul_apply, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
    _ ≤ ∑ l : Fin D.n, ∑ k : Fin D.n, (R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => c l k))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem polynomial_bound_le_A2 {R n : ℕ} (hn : n ≤ R) : n ^ 2 * (R * (A 1 R * (n + 1)) * R) ≤ A 2 R := by
  have x0 : R < A 1 R := lt_ack_right 6 R
  generalize hx : A 1 R = x at x0
  have h2 : A 2 R = ack 6 x := by rw [← hx]; rfl
  rw [h2]
  have a1 : n ^ 2 * (R * (x * (n + 1)) * R) ≤ x ^ 6 := by
    have : n + 1 ≤ x := by omega
    calc n ^ 2 * (R * (x * (n + 1)) * R) ≤ x ^ 2 * (x * (x * x) * x) := by gcongr <;> omega
      _ = x ^ 6 := by ring
  have a2 : x ^ 6 ≤ 2 ^ (6 * x) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := x)).le 6
  have a3 : 6 * x ≤ 2 ^ (x + 5) := by
    have := Nat.lt_two_pow_self (n := x)
    have bounded_height_and_index_main_implication : 2 ^ (x + 5) = 2 ^ x * 32 := by rw [pow_add]; norm_num
    omega
  exact a1.trans (a2.trans ((Nat.pow_le_pow_right two_pos a3).trans (fast_growing_bounds_algebraic.N.tower_one_lower_bound x)))

theorem growth_condition_preservation_diophantine_approximation_and_covering {G : ℕ → ℕ} (g : fast_growing_structure G) : finite_rel_sublattice G := fun D R b hs l U y N v ⟨P, hP, hr⟩ o d i j => by
  have c := integer_entry_bound_from_approximation hs.1 hs.2.1.1 hP hr o d i j
  have k : D.n ^ 2 * (R * (A 1 R * (D.n + 1)) * R) ≤ b :=
    (polynomial_bound_le_A2 hs.2.1.1).trans ((K.infl_bound_via_A g (n := 1) (by omega) R).trans l)
  have k' : (D.n : ℝ) ^ 2 * ((R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R) ≤ b * N ^ 2 := by
    have : ((D.n ^ 2 * (R * (A 1 R * (D.n + 1)) * R) : ℕ) : ℝ) ≤ b := by exact_mod_cast k
    push_cast at this
    nlinarith [sq_nonneg (N : ℝ)]
  exact_mod_cast c.trans k'

theorem growth_condition_preservation_composed {F : ℕ → ℕ} (g : fast_growing_structure F) : finite_rel_sublattice (iterate_99 F) := growth_condition_preservation_diophantine_approximation_and_covering (fast_growing_bounds_algebraic.N.g_implies_g_iterated g)

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering
