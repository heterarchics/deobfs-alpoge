import Proofs.analytic_equiv_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)

theorem exists_nonvanishing_integer_point_number_theoretic_transfer {d : Type} [Fintype d] (D : MvPolynomial d ℂ) (hD : D ≠ 0) :
    ∃ o : d → ℕ, (∀ i, o i ≤ D.totalDegree) ∧ eval (fun i => (o i : ℂ)) D ≠ 0 := by
  classical
  by_contra hc
  refine hD (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset D
    (fun _ => (Finset.range (D.totalDegree + 1)).image (Nat.cast : ℕ → ℂ)) (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree D i)
  · choose o ho e using fun i => Finset.mem_image.1 (hx i)
    by_contra h0
    exact hc ⟨o, fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (ho i)), by rwa [funext e]⟩

theorem cubic_polynomial_inequalities (X Z : ℝ) (hX : 2 ≤ X) (one_point_weighted_sum_probabilistic_independence_bounds : Z = X ^ 3 + X + 8) :
    2 * X + 3 ≤ Z ∧ 2 * Z + 1 ≤ X ^ 14 ∧ X * (2 * Z + 2) + 3 ≤ X ^ 9 ∧ 2 * (X + 1) ^ 2 ≤ X ^ 5 ∧ X ^ 9 ≤ X ^ 14 := by
  have d : ∀ n : ℕ, 2 * X ^ n ≤ X ^ (n + 1) := fun n => by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_right hX (by positivity)
  have d1 := d 1; have d2 := d 2; have d3 := d 3; have D4_vec_mul_injective := d 4; have complex_sum_bounded_by := d 5; have derivation_six_is_zero := d 6
  have h_derivation_bound_2 := d 7; have h_d8 := d 8
  have e : X ^ 9 ≤ X ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
  norm_num at d1 d2 d3 D4_vec_mul_injective complex_sum_bounded_by derivation_six_is_zero h_derivation_bound_2 h_d8
  have h7 : 2 * Z + 2 ≤ X ^ 7 := by linarith
  have z_sub_x_ne_zero : X * (2 * Z + 2) ≤ X ^ 8 := by
    rw [pow_succ' X 7]; exact mul_le_mul_of_nonneg_left h7 (by linarith)
  refine ⟨by linarith, by linarith, by linarith, ?_, e⟩
  rw [add_sq]
  linarith

theorem uniform_algebraic_conditions_hold : fiber_structure_implication_number_theoretic_transfer_2 := by
  classical
  intro p_adic_norm_bound sep res nonvanishing_near_integer_point
  refine ⟨14, fun d _ h X hX hS h0 hz => ?_⟩
  obtain ⟨a, ε, hε, ha, kernel_nonzero⟩ := nonvanishing_near_integer_point d h X hX hS h0
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z, Z = X ^ 3 + X + 8 := ⟨_, rfl⟩
  obtain ⟨n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := cubic_polynomial_inequalities X Z hX one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ : ∃ q : ℕ, Real.exp (X ^ 3 + 7) ≤ q ∧ (q : ℝ) ≤ Real.exp (X ^ 3 + 8) := by
    refine ⟨⌈Real.exp (X ^ 3 + 7)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_⟩
    have h1 : 1 ≤ Real.exp (X ^ 3 + 7) := Real.one_le_exp (by positivity)
    rw [show X ^ 3 + 8 = X ^ 3 + 7 + 1 by ring, Real.exp_add _ 1]
    nlinarith [Real.add_one_le_exp 1]
  have zero_character_bounded_denominator : (0 : ℝ) < q := (Real.exp_pos _).trans_le integral_valued_implies_bounded_denominator
  have ext_implies_cohomological_dimension_growth_bound : 0 < q := by exact_mod_cast zero_character_bounded_denominator
  have h_smooth_bound : (q : ℂ) ≠ 0 := by exact_mod_cast ext_implies_cohomological_dimension_growth_bound.ne'
  have q_le_exp_z : (q : ℝ) ≤ Real.exp Z := norm_inv_two_rat_le_one.trans (Real.exp_le_exp.2 (by linarith))
  have jac_det_field : 1 ≤ Real.exp Z := Real.one_le_exp (by linarith)
  have hr : 0 < Real.exp (2 * Real.pi) / q := by positivity
  have ball_bounded_prop : ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical,
      eval (zero_t (Real.exp (2 * Real.pi) / q) y u) (int_to_complex_polynomial h) ≠ 0 := by
    intro y hy u hu
    refine kernel_nonzero y hy _ (mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)) ?_
    have hu' : 0 < u.im := hu
    have e1 : ‖ex u‖ ≤ 1 := by
      unfold ex
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp
      positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine (mul_le_of_le_one_right hr.le e1).trans ?_
    rw [div_le_iff₀ zero_character_bounded_denominator]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left integral_valued_implies_bounded_denominator (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [Real.pi_lt_d2])
  let A : Option d → ℤ := fun i => i.elim 1 fun j => a j * q
  have hb : zero_t (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I = fun i => (A i : ℂ) / q := by
    funext i
    rcases i with _ | i
    · change ((Real.exp (2 * Real.pi) / q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * I) = ((1 : ℤ) : ℂ) / q
      rw [mul_assoc, I_mul_I]
      push_cast
      rw [div_mul_eq_mul_div, ← Complex.exp_add]
      simp
    · change (a i : ℂ) = ((a i * q : ℤ) : ℂ) / q
      push_cast
      rw [mul_div_cancel_right₀ _ h_smooth_bound]
  have hA : ∀ i, |(A i : ℝ)| ≤ Real.exp Z := by
    rintro (_ | i)
    · simpa [A] using jac_det_field
    · change |((a i * q : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_pos zero_character_bounded_denominator, one_point_weighted_sum_probabilistic_independence_bounds, show X ^ 3 + X + 8 = X + (X ^ 3 + 8) by ring, Real.exp_add]
      exact mul_le_mul ((ha i).trans (by linarith [Real.add_one_le_exp X])) norm_inv_two_rat_le_one zero_character_bounded_denominator.le (Real.exp_pos _).le
  have corollary_Q := ball_bounded_prop _ (mem_ball_self hε) I (by simp [bounded_coefficient_condition_bounded_growth_radical])
  obtain ⟨hfin, D, hD0, h_norm_bound_14, hD⟩ := p_adic_norm_bound _ _ _ corollary_Q
  have total_coeff_degree : ((int_to_complex_polynomial h).totalDegree : ℝ) ≤ X :=
    le_trans (Nat.cast_le.2 (Finset.sup_mono (MvPolynomial.support_map_subset _ _))) hS.1
  obtain ⟨o, ho, nonvanishing_integer_point_2⟩ := exists_nonvanishing_integer_point_number_theoretic_transfer D hD0
  have h_o_bounded_by_exp : ∀ i, (o i : ℝ) ≤ Real.exp Z := by
    intro i
    have a1 : (o i : ℝ) ≤ 4 * (((int_to_complex_polynomial h).totalDegree : ℝ) + 1) ^ 2 := by exact_mod_cast (ho i).trans h_norm_bound_14
    refine a1.trans (le_trans ?_ (Real.exp_le_exp.2 n1))
    rw [add_comm (2 * X), Real.exp_add, two_mul, Real.exp_add, ← sq]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 3])
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp X]) 2) (by positivity) (by positivity)
  refine ⟨_, ε, _, fun i => (o i : ℂ), D, hr, hε, ball_bounded_prop, hD, nonvanishing_integer_point_2, (hfin _).1, ?_,
    le_trans (Nat.cast_le.2 (hfin _).2) total_coeff_degree, ?_, fun m Q hQ hm => ?_⟩
  · refine Set.nonempty_of_ncard_ne_zero (lt_of_lt_of_le ?_ (hD _ nonvanishing_integer_point_2 (Pi.single none 1))).ne'
    refine (Set.ncard_pos (hfin _).1).2 ⟨-zero_t (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I none, ?_⟩
    obtain ⟨h', rfl⟩ := hz
    simp [weight_ker_subgroup, int_to_complex_polynomial]
  · obtain ⟨f, hf1, hf2, degree_bound_result⟩ := res _ h X Z q A (fun i => o i) hS ext_implies_cohomological_dimension_growth_bound q_le_exp_z fun i => ⟨hA i, by simpa using h_o_bounded_by_exp i⟩
    simp only [Int.cast_natCast, ← hb] at degree_bound_result
    have rational_in_zmultiples_implies_zero : f ≠ 0 := by
      rintro rfl
      have := degree_bound_result 0
      rw [map_zero, zero_smul, add_zero] at this
      exact mul_ne_zero (pow_ne_zero _ h_smooth_bound) corollary_Q this.symm
    have hs := sep (Polynomial.X * f) (f.natDegree + 1) _ (mul_ne_zero Polynomial.X_ne_zero rational_in_zmultiples_implies_zero)
      (Polynomial.natDegree_X_mul rational_in_zmultiples_implies_zero).le (fun i => by
        rcases i with _ | i
        · simpa using (Real.exp_pos (X * (2 * Z + 2))).le
        · rw [Polynomial.coeff_X_mul]; exact hf2 i)
    have hH : 1 ≤ Real.exp (X * (2 * Z + 2)) := Real.one_le_exp (by nlinarith)
    have h4 : 4 * Real.exp (X * (2 * Z + 2)) ≤ Real.exp (X ^ 9) := by
      refine le_trans ?_ (Real.exp_le_exp.2 degree_triple)
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    have h5 : (4 * Real.exp (X * (2 * Z + 2))) ^ (2 * (f.natDegree + 1) ^ 2) ≤ Real.exp (X ^ 14) := by
      refine (pow_le_pow_left₀ (by positivity) h4 _).trans ?_
      rw [← Real.exp_nat_mul, show X ^ 14 = X ^ 5 * X ^ 9 by ring]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_trans ?_ square_cubic_bound) (by positivity))
      push_cast
      gcongr
    have reduction_coordinate_height_dichotomy : ∀ α β : ℂ, Polynomial.aeval α (Polynomial.X * f) = 0 → Polynomial.aeval β (Polynomial.X * f) = 0 →
        α ≠ β → Real.exp (-X ^ 14) ≤ ‖α - β‖ := by
      intro α β h1 h2 h3
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact ((hs α h1).2 β h2 h3).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
    have h7 : ∀ p ∈ weight_ker_subgroup (int_to_complex_polynomial h) (zero_t (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I) (fun i => (o i : ℂ)),
        Polynomial.aeval p (Polynomial.X * f) = 0 := by
      intro p hp
      rw [map_mul, degree_bound_result, show eval _ (int_to_complex_polynomial h) = 0 from hp, mul_zero, mul_zero]
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)), fun p hp => ⟨?_, ?_⟩,
      fun p hp p' hp' => reduction_coordinate_height_dichotomy p p' (h7 p hp) (h7 p' hp')⟩
    · have := reduction_coordinate_height_dichotomy p 0 (h7 p hp) (by simp) (by
        rintro rfl
        exact corollary_Q (by simpa [weight_ker_subgroup] using hp))
      rwa [sub_zero] at this
    · rw [Real.exp_neg, one_div, inv_inv]
      exact (hs p (h7 p hp)).1.trans (le_trans (by linarith) (h4.trans (Real.exp_le_exp.2 triple_product_cubic_bound)))
  · have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast hQ
    have h_coeff_zero_eq : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have h_m_ne_zero_2 : (m : ℝ) ≤ Q := by exact_mod_cast hm
    have h2 : Real.exp Z * Real.exp   Z * 2 ≤ Real.exp (X ^ 14) := by
      refine le_trans ?_ (Real.exp_le_exp.2 shift_two)
      rw [Real.exp_add, two_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)
    have h3 : Real.exp Z ≤ Real.exp   Z * Real.exp Z := le_mul_of_one_le_right (by positivity) jac_det_field
    refine ⟨q * Q, fun i => A i *     Q + q * o i * m, by positivity, ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [Real.exp_add, Real.exp_log  h_log_height_nonneg_2]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) h_log_height_nonneg_2.le
    · rw [Real.exp_add, Real.exp_log  h_log_height_nonneg_2]
      push_cast
      refine (abs_add_le _ _).trans   ?_
      rw [abs_mul, abs_of_pos h_log_height_nonneg_2, abs_of_nonneg (a := (q : ℝ) * o i * m) (by positivity)]
      have a1 := mul_le_mul_of_nonneg_right ((hA i).trans h3) h_log_height_nonneg_2.le
      have a2 : (q : ℝ) * o i * m     ≤ Real.exp Z * Real.exp Z * Q :=
        mul_le_mul (mul_le_mul q_le_exp_z (h_o_bounded_by_exp i) (by positivity) (by positivity)) h_m_ne_zero_2 (by positivity) (by positivity)
      have a3 := mul_le_mul_of_nonneg_right h2 h_log_height_nonneg_2.le
      linarith
    · rw [hb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp

end matrix_quadratic_form_bounds.number_theoretic_transfer
