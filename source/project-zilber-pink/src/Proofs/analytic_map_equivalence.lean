import Proofs.parametrized_independent_family
import Proofs.ackermann_growth_bounds_2
import Proofs.equiv_positive_definite

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_approximation_on_closed_ball
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure Matrix Metric
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ} {R : ℕ}

theorem p_adic_norm_formula (s : choice_admissibility D.L R) (r : 3 ≤ R) (hy : y ∈ D.X) (hx : x ∈ D.X) (b : ‖y‖ ≤ R) {κ : ℝ} (matrix_right_inverse : 1 ≤ κ) (e : H.Eqv D κ y x) :
    ‖x‖ ≤ κ * R ^ (10 * R + 15) := by
  have minimum_exponential_sum_implies_zero_derivative : (3 : ℝ) ≤ R := by exact_mod_cast r
  have r1 : (1 : ℝ) ≤ R := by linarith
  have dl : ∀ {u v : vec_2 D.n ℝ} {a b : ℕ}, (∀ i, |u i| ≤ R ^ a) → (∀ i, |v i| ≤ R ^ b) → |u ⬝ᵥ v| ≤ R ^ (a + b + 1) := fun h h' =>
    (dot_product_bound_derivation_property_equivalence h h').trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 s.1) (by positivity)).trans_eq (by ring))
  have c : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ R ^ 1 := fun i j k => by rw [pow_one]; exact_mod_cast s.2 i j k
  have one_le_y_x : ∀ i, |y i| ≤ R ^ 1 := fun i => (norm_le_pi_norm y i).trans (b.trans_eq (pow_one _).symm)
  have a1 : ∀ i j, |ad D.L ℝ y i j| ≤ R ^ 3 := fun i j => by
    simpa [ad, Matrix.sum_apply, dotProduct] using dl one_le_y_x fun l => c l i j
  have a2 : ∀ i j, |transpose_relation D.L ℝ i j| ≤ R ^ 4 := fun i j => by
    simpa [transpose_relation, trace, Matrix.mul_apply, dotProduct] using dl (u := 1) (a := 0) (fun _ => by simp) fun p => dl (c i p) fun l => c j l p
  have a3 : ∀ i j, |L.left_mult_conjugation D.L y i j| ≤ R ^ 8 := fun i j => by
    have h1 : |(ad D.L ℝ y ^ 2) i j| ≤ R ^ 7 := sq (ad D.L ℝ y) ▸ dl (a1 i) fun l => a1 l j
    have h2 : |(1 : sq_matrix D.n ℝ) i j| ≤ R ^ 7 := le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ r1)
    refine (abs_add_le ((1 : sq_matrix D.n ℝ) i j) (2 * (ad D.L ℝ y ^ 2) i j)).trans ?_
    rw [abs_mul, abs_two, pow_succ (R : ℝ) 7]
    nlinarith [(abs_nonneg _).trans h1]
  have q : ∀ {u : vec_2 D.n ℝ} {a : ℕ}, a ≤ 5 * R → (∀ i, |u i| ≤ R ^ a) → u ⬝ᵥ D.real_quadratic_operator y *ᵥ u ≤ R ^ (10 * R + 15) := fun l h =>
    (le_abs_self _).trans ((dl h fun i => dl (fun j => (abs_neg _).trans_le (dl (a2 i) fun l => a3 l j)) h).trans
      (pow_le_pow_right₀ r1 (by omega)))
  have a_le_t_minus_invR_times_J_with_Q : ∀ i j, |(transpose_relation D.L ℝ).adjugate i j| ≤ R ^ (5 * R) := fun i j => by
    rw [adjugate_apply]
    refine (det_le (abv := AbsoluteValue.abs) (x := (R : ℝ) ^ 4) fun k l => ?_).trans ?_
    · rw [updateRow_apply, Pi.single_apply]
      split_ifs
      exacts [abs_one.trans_le (one_le_pow₀ r1), abs_zero.trans_le (by positivity), a2 k l]
    · rw [Fintype.card_fin, nsmul_eq_mul, ← pow_mul]
      exact (mul_le_mul ((Nat.cast_le.2 ((Nat.factorial_le s.1).trans R.factorial_le_pow)).trans_eq (Nat.cast_pow _ _))
        (pow_le_pow_right₀ r1 (Nat.mul_le_mul_left 4 s.1)) (by positivity) (by positivity)).trans_eq (by ring)
  have ackermann_bound_by_A : 1 ≤ |(transpose_relation D.L ℝ).det| := by
    have n := L.M_nonsingular (R := ℝ) D.mem
    rw [show (transpose_relation D.L ℝ).det = ((transpose_relation D.L ℤ).det : ℤ) from ((Int.castRingHom ℝ).map_det _).symm] at n ⊢
    exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 n)
  have q0 : ∀ z ∈ D.X, z ⬝ᵥ D.real_quadratic_operator z *ᵥ z = D.y₀ ⬝ᵥ D.real_quadratic_operator D.y₀ *ᵥ D.y₀ := fun z u => by
    obtain ⟨a, h, rfl⟩ := transpose_2 u
    rw [diag_inv_congruence h.1, (inv_mul_cancel_action h.1 _).1]
  have q_bracket_bound := (e x).2.trans (mul_le_mul_of_nonneg_left (((q0 x hx).trans (q0 y hy).symm).trans_le (q (by omega) one_le_y_x)) (by linarith))
  have e1 : D.real_quadratic_operator y *ᵥ L.left_mult_conjugation D.L y *ᵥ x = -(transpose_relation D.L ℝ *ᵥ x) := by
    rw [mulVec_mulVec, show D.real_quadratic_operator y = -(_ * L.left_mult_conjugation D.L y) from rfl, neg_mul, mul_assoc, L.left_mult_involution (L.X_mem_domain_of_L hy).1, mul_one, neg_mulVec]
  have e2 : x ⬝ᵥ D.real_quadratic_operator y *ᵥ x = -((L.left_mult_conjugation D.L y *ᵥ x) ⬝ᵥ transpose_relation D.L ℝ *ᵥ x) := by
    rw [L.dot_product_symmetry, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (le_mul_of_one_le_left (abs_nonneg _) ackermann_bound_by_A).trans ?_
  have g_inverse_lipschitz : (transpose_relation D.L ℝ).det * x i = (transpose_relation D.L ℝ).adjugate i ⬝ᵥ transpose_relation D.L ℝ *ᵥ x :=
    congrFun (show (transpose_relation D.L ℝ).det • x = (transpose_relation D.L ℝ).adjugate *ᵥ transpose_relation D.L ℝ *ᵥ x by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]) i
  have pm_identity := q le_rfl (a_le_t_minus_invR_times_J_with_Q i)
  rw [← abs_mul, g_inverse_lipschitz]
  generalize (transpose_relation D.L ℝ).adjugate i = u at pm_identity
  generalize L.left_mult_conjugation D.L y *ᵥ x = w at e1 e2
  have eventually_property_c_at_top : w ⬝ᵥ D.real_quadratic_operator y *ᵥ u = u ⬝ᵥ D.real_quadratic_operator y *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show (D.real_quadratic_operator y)ᵀ = D.real_quadratic_operator y from (prime_span_is_prime hy).1, dotProduct_comm]
  have p1 := twisted_form_nonneg hy (u + w)
  have p2 := twisted_form_nonneg hy (u - w)
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, eventually_property_c_at_top, e1, dotProduct_neg] at p1 p2
  have := le_mul_of_one_le_left (show (0 : ℝ) ≤ R ^ (10 * R + 15) by positivity) matrix_right_inverse
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem rational_num_bound (r : 4 ≤ R) : (2 ^ R * 2 ^ R) ^ (R + 1) * R ^ (10 * R + 15) ≤ A 1 R := by
  have h : R ^ 2 ≤ 2 ^ R := Nat.le_induction le_rfl (fun n l h => by rw [pow_succ 2]; nlinarith) R r
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)).trans (le_trans ?_ (N.tower_one_lower_bound R))
  rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by rw [pow_add]; nlinarith)
theorem iterate_R_ge_two (G : main_structure_unitary_approximation_setup D R) {β : ℂ → vec_2 D.n ℝ} {z t t' : ℂ} {ρ : ℝ} (p : 0 < ρ) (m : Set.MapsTo β (ball z ρ) D.X)
    (a : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z ρ)) (h : ‖t - z‖ ≤ ρ / 2) (h' : ‖t' - z‖ ≤ ρ / 2) :
    H.Eqv D (2 ^ R * 2 ^ R) (β t) (β t') :=
  have k : ∀ t, ‖t - z‖ ≤ ρ / 2 → H.Eqv D (2 ^ R) (β z) (β t) := fun t h =>
    have u := mem_ball_iff_norm.2 (h.trans_lt (half_lt_self p))
    equiv_monotone_scale (m (mem_ball_self p)) (m u) (pow_le_pow_left₀ (div_nonneg p.le (by linarith)) ((div_le_iff₀ (by linarith)).2 (by linarith)) R)
      (G.scalar_form_under_central_commutation β z ρ m a t u)
  equiv_trans_mul (by positivity) (by positivity) (equiv_symm_derivation_property_equivalence (k t h)) (k t' h')
end fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_approximation_on_closed_ball
