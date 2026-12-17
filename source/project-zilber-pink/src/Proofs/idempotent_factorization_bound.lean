import Proofs.rational_matrix_embedding
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.integral_symplectic_embedding
open Matrix Finset Polynomial

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {T T' B d : ℕ} {a π ψ e e' : Matrix n n ℚ} {Q j : Matrix n n ℝ}
theorem P_idempotent {p p' : Matrix n n ℝ} (h : subspace_data_structure Q) (s : adjoint_pair_integral_symplectic_embedding Q p p) (s' : adjoint_pair_integral_symplectic_embedding Q p' p') (i : p * p = p) (i' : p' * p' = p') :
    (p * p').trace ≤ Fintype.card n ∧ ((1 - p + p') * (1 - p + p')).trace ≤ 4 * Fintype.card n := by
  have a := (h.has_transition (adjoint_pair_integral_symplectic_embedding.one_2.sub_2 s)).1
  have b := (h.has_transition (adjoint_pair_integral_symplectic_embedding.one_2.sub_2 s')).1
  have c := (h.has_transition (s.sub_2 s')).1
  have d := (h.has_transition ((adjoint_pair_integral_symplectic_embedding.one_2.sub_2 s).sub_2 s')).1
  have f := (h.has_transition s).1
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, i, i', trace_sub, trace_add, trace_one, trace_mul_comm p' p] at *
  constructor <;> linarith
structure structure_idempotent_commutation (ψ a : Matrix n n ℚ) (Q j : Matrix n n ℝ) (B : ℕ) (e : Matrix n n ℚ) : Prop where
  i : e * e = e
  s : adjoint_pair_integral_symplectic_embedding ψ e e
  c : a * e = e * a
  d : data_structure_height_bounds_and_theta_series_approximation B e
  matrix_conjugate : j * R e = R e * j
  pair_element : j ^ 2 * R e = -R e
  q_form_on_scaled_imaginary_element : Q * R e = R ψ * j * R e
theorem structure_idempotent_commutation.e_is_idempotent (x : structure_idempotent_commutation ψ a Q j B e) (h : subspace_data_structure Q) (k : ψᵀ = -ψ) (s : adjoint_pair_integral_symplectic_embedding (R ψ) j (-j)) : adjoint_pair_integral_symplectic_embedding Q (R e) (R e) := by
  have := congrArg transpose x.q_form_on_scaled_imaginary_element
  rw [transpose_mul, h.1, transpose_mul, transpose_mul, ← R_transpose (A := ψ), k, rat_to_real_matrix_neg, mul_neg, s, mul_neg (R ψ), neg_neg, ← mul_assoc, x.s.R,
    mul_assoc, ← x.matrix_conjugate, ← mul_assoc, ← x.q_form_on_scaled_imaginary_element] at this
  exact this
theorem probability_x (h : subspace_data_structure Q) (k : ψᵀ = -ψ) (u : IsUnit ψ) (s : adjoint_pair_integral_symplectic_embedding (R ψ) j (-j)) (x : structure_idempotent_commutation ψ a Q j B e) (x' : structure_idempotent_commutation ψ a Q j B e') (T1 : 1 ≤ T)
    (l : 4 * Fintype.card n ≤ T) (l' : B * B ≤ T) : ∃ π s, structure_idempotent_commutation ψ a Q j ((T ^ 2 * 2) ^ Fintype.card n) π ∧ e * π = π ∧ π * e = π ∧ e' * π = 0 ∧
      π * e' = 0 ∧ s * (e' * e) = e - π ∧ e * e' * s = e - π ∧ π.rank + (e' * e).rank = e.rank ∧ π.rank + (e * e').rank = e.rank := by
  obtain ⟨q, q0, nonzero_label, d⟩ := ((bounded_by_one_identity.add x.d.neg_2).add x'.d).eval2_U_j_scaling
  rw [← sub_eq_add_neg] at d
  have i : R e * R e = R e := R_mul_integral_symplectic_embedding.symm.trans (congrArg R x.i)
  have i' : R e' * R e' = R e' := R_mul_integral_symplectic_embedding.symm.trans (congrArg R x'.i)
  have t := x.e_is_idempotent h k s
  have t' := x'.e_is_idempotent h k s
  obtain ⟨p, p1, p2⟩ := proj_onto_set (T := T ^ 2) h (by simpa using ((adjoint_pair_integral_symplectic_embedding.one_2.sub_2 t).add t').smul (q : ℝ)) d (one_le_pow₀ T1) (by
    have a : (q : ℝ) ≤ T := by exact_mod_cast nonzero_label.trans (by rwa [one_mul])
    have b : (4 * Fintype.card n : ℝ) ≤ T * T := by exact_mod_cast l.trans (Nat.le_mul_self T)
    simp only [R_smul, rat_to_real_matrix_add, rat_to_real_matrix_sub, R_one, smul_mul_smul_comm, trace_smul, smul_eq_mul, Rat.cast_natCast]
    calc _ ≤ (q * q : ℝ) * (T * T) := by gcongr; exact (P_idempotent h t t' i i').2.trans b
      _ ≤ T * T * (T * T) := by gcongr
      _ = _ := by push_cast; ring)
  have H1 := ((adjoint_pair_integral_symplectic_embedding.one_2.sub_2 x.s).add x'.s).smul (q : ℚ)
  have H2 : Commute a ((q : ℚ) • (1 - e + e')) := (((Commute.one_right a).sub_right x.c).add_right x'.c).smul_right _
  have ideal_generation_bounds : Commute j (R ((q : ℚ) • (1 - e + e'))) := by
    simpa using (((Commute.one_right j).sub_right x.matrix_conjugate).add_right x'.matrix_conjugate).smul_right (q : ℝ)
  have bounded_degree_and_evaluation_matrix : (q : ℚ) • (1 - e + e') * e = (q : ℚ) • (e' * e) := by simp [add_mul, sub_mul, x.i]
  have minimal_prime_bounds : e * (q : ℚ) • (1 - e + e') = (q : ℚ) • (e * e') := by simp [mul_add, mul_sub, x.i]
  have z : (1 - R e + R e') * R (1 - aeval ((q : ℚ) • (1 - e + e')) p * (q : ℚ) • (1 - e + e')) = 0 := by
    rw [smul_mul_assoc, smul_eq_zero_iff_right (by positivity)] at p1
    simpa only [rat_to_real_matrix_add, rat_to_real_matrix_sub, R_one, rat_to_real_matrix_zero, R_mul_integral_symplectic_embedding] using congrArg R p1
  generalize (q : ℚ) • (1 - e + e') = H at *
  have c : aeval H p * H = H * aeval H p := aeval_intertwining rfl p
  have c2 : Commute a (aeval H p) := (aeval_intertwining H2.symm p).symm
  have abs_le_one_cases : Commute j (R (aeval H p)) := by rw [R_commutes_with_aeval]; exact (aeval_intertwining ideal_generation_bounds.symm _).symm
  have s1 := adjoint_pair_integral_symplectic_embedding.one_2.sub_2 ((H1.to_mvpolynomial p).mul H1)
  rw [← c] at s1
  have main_result_step_three := (Commute.one_right a).sub_right (c2.mul_right H2)
  have linear_bound_coefficient : Commute j (R (1 - aeval H p * H)) := by simpa using (Commute.one_right j).sub_right (abs_le_one_cases.mul_right ideal_generation_bounds)
  have f1 : (q : ℚ) • aeval H p * (e' * e) = e - (1 - aeval H p * H) * e := by simp [sub_mul, mul_assoc, bounded_degree_and_evaluation_matrix]
  have f2 : e * e' * (q : ℚ) • aeval H p = e - e * (1 - aeval H p * H) := by simp [mul_sub, c, ← mul_assoc, minimal_prime_bounds]
  have ii : (1 - aeval H p * H) * (1 - aeval H p * H) = 1 - aeval H p * H := by rw [sub_mul, mul_assoc, p1]; simp
  generalize 1 - aeval H p * H = π, (q : ℚ) • aeval H p = σ at *
  have i0 : (1 - R e) * (1 - R e) = 1 - R e := by simp [mul_sub, sub_mul, i]
  have e1 : e * π = π := pair_to_lie_injective_fst (Eq.symm (by simpa [sub_mul, sub_eq_zero] using h.iterate_R_ge_two (adjoint_pair_integral_symplectic_embedding.one_2.sub_2 t) t' i0 i' z))
  have e2 : e' * π = 0 := pair_to_lie_injective_fst (by simpa using h.iterate_R_ge_two t' (adjoint_pair_integral_symplectic_embedding.one_2.sub_2 t) i' i0 (add_comm _ (R e') ▸ z))
  have g_inverse_lipschitz : π * e = π := u.mul_left_cancel ((Eq.symm (x.s.mul s1)).trans (e1.symm ▸ s1))
  have eventually_property_c_at_top : π * e' = 0 := u.mul_left_cancel ((Eq.symm (x'.s.mul s1)).trans (by simp [e2]))
  have r1 : R e * R π = R π := R_mul_integral_symplectic_embedding.symm.trans (congrArg R e1)
  rw [g_inverse_lipschitz] at f1
  rw [e1] at f2
  have r : π.rank + (e - π).rank = e.rank := by
    have := rank_in_subset (π := e - π) (by simp [mul_sub, sub_mul, x.i, e1, g_inverse_lipschitz, ii])
    rw [trace_sub, rank_in_subset ii, rank_in_subset x.i, sub_eq_iff_eq_add'] at this
    exact_mod_cast this.symm
  refine ⟨π, σ, ⟨ii, s1, main_result_step_three, p2, linear_bound_coefficient, by rw [← r1, ← mul_assoc, x.pair_element, neg_mul], by rw [← r1, ← mul_assoc, x.q_form_on_scaled_imaginary_element, mul_assoc]⟩, e1, g_inverse_lipschitz, e2, eventually_property_c_at_top,
    f1, f2, r ▸ congrArg _ (le_antisymm ?_ (f1 ▸ rank_mul_le_right _ _)), r ▸ congrArg _ (le_antisymm ?_ (f2 ▸ rank_mul_le_left _ _))⟩
  · simpa [mul_sub, e2] using rank_mul_le_right e' (e - π)
  · simpa [sub_mul, eventually_property_c_at_top] using rank_mul_le_left (e - π) e'

structure structure_factorization_bound (T : ℕ) (ψ π : Matrix n n ℚ) (K : Matrix n (Fin d) ℚ) (Y : Matrix (Fin d) n ℚ) : Prop where
  construct_vector_from_key : Y * K = 1
  period_domain_implies_product_expansion : K * Y = π
  seminorm_vanishes_on_j : data_structure_height_bounds_and_theta_series_approximation T K
  vanishing_on_invertible_R_matrices : data_structure_height_bounds_and_theta_series_approximation T Y
  g : ∀ i j, |(Kᵀ * ψ * K) i j| ≤ T
  g' : ∀ i j, |(Y * ψ⁻¹ * Yᵀ) i j| ≤ T
variable {K : Matrix n (Fin d) ℚ} {Y : Matrix (Fin d) n ℚ}
theorem structure_factorization_bound.mono (x : structure_factorization_bound T ψ π K Y) (l : T ≤ T') : structure_factorization_bound T' ψ π K Y :=
  ⟨x.construct_vector_from_key, x.period_domain_implies_product_expansion, x.seminorm_vanishes_on_j.mono l, x.vanishing_on_invertible_R_matrices.mono l, fun i j => (x.g i j).trans (Nat.cast_le.2 l), fun i j => (x.g' i j).trans (Nat.cast_le.2 l)⟩
theorem factorization_existence_integral_symplectic_embedding (u : IsUnit ψ) (s : adjoint_pair_integral_symplectic_embedding ψ π π) (construct_vector_from_key : Y * K = 1) (period_domain_implies_product_expansion : K * Y = π) (h_pderiv_analytic : data_structure_height_bounds_and_theta_series_approximation T ψ) (seminorm_vanishes_on_j : data_structure_height_bounds_and_theta_series_approximation T K) (g : ∀ i j, |(Kᵀ * ψ * K) i j| ≤ T)
    (f : d.factorial ≤ T) : structure_factorization_bound (T ^ (6 * d + 8)) ψ π K Y := by
  have T1 : 1 ≤ T := d.factorial_pos.trans_le f
  have l : T ≤ T * T * T := (Nat.le_mul_self T).trans (Nat.le_mul_of_pos_right _ T1)
  have a : Kᵀ * ψ * K * Y = Kᵀ * ψ := by
    rw [Matrix.mul_assoc, period_domain_implies_product_expansion, Matrix.mul_assoc, ← s, ← Matrix.mul_assoc, ← transpose_mul, ← period_domain_implies_product_expansion, Matrix.mul_assoc K, construct_vector_from_key, Matrix.mul_one]
  have b : Kᵀ * ψ * K * (Y * ψ⁻¹ * Yᵀ) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det ψ).1 u), ← transpose_mul, construct_vector_from_key, transpose_one]
  obtain ⟨c, c'⟩ := ((seminorm_vanishes_on_j.top_level_sigma_equals_base.mul h_pderiv_analytic).mul seminorm_vanishes_on_j).action_preserves_membership b (fun i j => (g i j).trans (Nat.cast_le.2 l)) (by simpa using f.trans l)
  have e : (T * T * T) ^ (2 * Fintype.card (Fin d) + 2) * (T * T) = T ^ (6 * d + 8) := by rw [Fintype.card_fin]; ring
  have l' : T ≤ T ^ (6 * d + 8) := Nat.le_self_pow (by omega) T
  refine ⟨construct_vector_from_key, period_domain_implies_product_expansion, seminorm_vanishes_on_j.mono l', ?_, fun i j => (g i j).trans (Nat.cast_le.2 l'), fun i j => (c' i j).trans (Nat.cast_le.2
    (e ▸ Nat.le_mul_of_pos_right _ (mul_pos T1 T1)))⟩
  have := c.mul (seminorm_vanishes_on_j.top_level_sigma_equals_base.mul h_pderiv_analytic)
  rwa [← a, ← Matrix.mul_assoc, mul_eq_one_comm.1 b, Matrix.one_mul, e] at this
theorem structure_factorization_bound.transformed_trace_formula {ψ' π' : Matrix n' n' ℚ} {K' : Matrix n' (Fin d) ℚ} {Y'} (x : structure_factorization_bound T ψ π K Y) (x' : structure_factorization_bound T ψ' π' K' Y') :
    (ψ⁻¹ * (K' * Y)ᵀ * ψ' * (K' * Y)).trace ≤ d * (d * (T * T)) := by
  rw [← Matrix.mul_assoc, trace_mul_comm, show Y * (ψ⁻¹ * (K' * Y)ᵀ * ψ' * K') = Y * ψ⁻¹ * Yᵀ * (K'ᵀ * ψ' * K') by
    simp only [transpose_mul, Matrix.mul_assoc]]
  simp only [trace, diag_apply, mul_apply (M := Y * ψ⁻¹ * Yᵀ)]
  refine le_trans (sum_le_card_nsmul _ _ (d * (T * T) : ℚ) fun i _ => le_trans (sum_le_card_nsmul _ _ (T * T : ℚ) fun l _ =>
    (le_abs_self _).trans ?_) (by simp)) (by simp)
  rw [abs_mul]
  exact mul_le_mul (x.g' _ _) (x'.g _ _) (abs_nonneg _) T.cast_nonneg
theorem structure_idempotent_commutation.lift_zmod_equidistribution_approximation (x : structure_idempotent_commutation ψ a Q j B π) {K : Matrix n n' ℚ} {Y : Matrix n' n ℚ} (construct_vector_from_key : Y * K = 1) (period_domain_implies_product_expansion : K * Y = π) :
    ∃ t : Matrix n' n' ℝ, t * t = -1 ∧ (R K)ᵀ * Q * R K = R (Kᵀ * ψ * K) * t ∧ j * R K = R K * t ∧ R Y * j = t * R Y := by
  obtain ⟨-, -, -, -, a, b, c⟩ := x
  replace construct_vector_from_key := congrArg R construct_vector_from_key
  simp only [← period_domain_implies_product_expansion, R_mul_integral_symplectic_embedding, R_one, R_transpose] at *
  generalize R K = K, R Y = Y at *
  have k : K * Y * K = K := by rw [Matrix.mul_assoc, construct_vector_from_key, Matrix.mul_one]
  have e : j * K = K * (Y * j * K) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc j, k]
  refine ⟨Y * j * K, ?_, ?_, e, ?_⟩
  · rw [Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc j, ← _root_.sq, ← k, ← Matrix.mul_assoc (j ^ 2), b, Matrix.neg_mul, k,
      Matrix.mul_neg, construct_vector_from_key]
  · rw [Matrix.mul_assoc _ K, ← e, Matrix.mul_assoc, Matrix.mul_assoc, ← k, ← Matrix.mul_assoc Q, c, k, Matrix.mul_assoc, k, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, a, ← Matrix.mul_assoc, ← Matrix.mul_assoc, construct_vector_from_key, Matrix.one_mul]
end almost_complex_lattice_automorphic.descent_approximation_framework.integral_symplectic_embedding
