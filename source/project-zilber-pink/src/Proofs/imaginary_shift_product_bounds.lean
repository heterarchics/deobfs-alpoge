import Proofs.matrix_exp_norm_bounds

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.abs_val_le_pow
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a R : ℕ} {z : V a}

def reindexed_product_function (z : V a) : ℝ := ∑ j, ((z j).im + 1)
def diophantine_approximation_structure_galois_descent_iterated_bounds (R : ℕ) (z : V a) : ℝ := Real.exp (2 * π * R * ∑ j, (z j).im)
theorem exp_imaginary_product_positive : 0 < diophantine_approximation_structure_galois_descent_iterated_bounds R z := Real.exp_pos _
theorem imag_shift_sum_nonneg (c : z ∈ U a) : 0 ≤ reindexed_product_function z := sum_nonneg fun j _ => by linarith [c j]
theorem exp_product_upper_bound_bounded_analytic_matrix_approximation (b : growth_param_conditions R) (h : a ≤ R) {X : ℕ} (x : 3 ^ (8 * R ^ 2) ≤ X) (c : z ∈ U a) :
    Real.exp (R * reindexed_product_function z) * Real.exp (2 * reindexed_product_function z) * Real.exp (2 * reindexed_product_function z) ≤ X * diophantine_approximation_structure_galois_descent_iterated_bounds R z := by
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have r' : (a : ℝ) ≤ R := by exact_mod_cast h
  have e : ∑ j, (z j).im = reindexed_product_function z - a := by simp [reindexed_product_function, sum_add_distrib]
  have y : Real.exp ((8 * R ^ 2 : ℕ) * 1) ≤ X := by
    rw [Real.exp_nat_mul]; exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _).trans (by exact_mod_cast x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right y exp_imaginary_product_positive.le)
  rw [diophantine_approximation_structure_galois_descent_iterated_bounds, e, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have p1 : π * (R * a) ≤ 4 * (R * R) := by gcongr; exact Real.pi_le_four
  have s := imag_shift_sum_nonneg c
  have p2 : 3 * (R * reindexed_product_function z) ≤ π * (R * reindexed_product_function z) := by gcongr; exact Real.pi_gt_three.le
  push_cast
  nlinarith
theorem norm_inverse_product : ‖∏ j, (exp_decay_factor z j)⁻¹ ^ R‖ = diophantine_approximation_structure_galois_descent_iterated_bounds R z := by
  simp only [norm_prod, norm_pow, exp_decay_factor, ← Complex.exp_neg, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_sum, diophantine_approximation_structure_galois_descent_iterated_bounds, mul_sum]
  congr 1; exact sum_congr rfl fun j _ => by simp; ring
theorem product_inverse_cancellation : (∏ j, exp_decay_factor z j ^ R) * ∏ j, (exp_decay_factor z j)⁻¹ ^ R = 1 := by
  rw [← prod_mul_distrib]; exact prod_eq_one fun j _ => by rw [← mul_pow, exp_decay_factor, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_pow]
theorem invariant_under_unit_shift (j : Fin a) : exp_decay_factor (z + Pi.single j 1) = exp_decay_factor z := funext fun l => by
  rw [exp_decay_factor, exp_decay_factor, Pi.add_apply, mul_add, Complex.exp_add, Pi.single_apply]; split_ifs <;> simp
theorem of_symm_c {n : ℕ} {Θ : V a → algebraic_structure_data_centralizer_adjoin_approximation n} {N : Fin a → algebraic_structure_data_centralizer_adjoin_approximation n} (h1 : ∀ z w, Θ (z + w) = Θ z * Θ w) (h2 : ∀ j ξ, Θ (Pi.single j ξ) = root_system_parameters (N j) ξ)
    (k i : Fin n) (z : V a) (j : Fin a) : ∃ u : Polynomial ℂ, u.natDegree < 3 ∧ fiber_set_bounded_dependence_structure (Θ · i k) z j = u.eval := by
  refine ⟨.C (Θ (update z j 0) i k) + .C ((N j * Θ (update z j 0)) i k) * .X + .C (2⁻¹ * (N j * N j * Θ (update z j 0)) i k) * (.X * (.X - 1)),
    Nat.lt_succ_of_le (by compute_degree), funext fun ξ => ?_⟩
  have : Θ (update z j ξ) = root_system_parameters (N j) ξ * Θ (update z j 0) := by rw [← h2, ← h1, add_comm, ← update_add_decomposition, zero_add]
  simp only [fiber_set_bounded_dependence_structure, this, root_system_parameters, add_mul, one_mul, smul_mul_assoc]
  simp; ring
theorem wt_eq : wt (2 * R) ∅ z = diophantine_approximation_structure_galois_descent_iterated_bounds R z * diophantine_approximation_structure_galois_descent_iterated_bounds R z := by rw [diophantine_approximation_structure_galois_descent_iterated_bounds, ← Real.exp_add, wt, compl_empty]; congr 1; push_cast; ring
theorem product_norm_division_bound {u v : ℂ} {δ : ℝ} (h : ‖(∏ j, exp_decay_factor z j ^ R) * u - v‖ ≤ δ) : ‖v * ∏ j, (exp_decay_factor z j)⁻¹ ^ R - u‖ ≤ δ * diophantine_approximation_structure_galois_descent_iterated_bounds R z := by
  rw [← norm_inverse_product, ← one_mul u, ← product_inverse_cancellation (R := R) (z := z), mul_right_comm, ← sub_mul, norm_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
theorem small {n X L κ : ℕ} (n1 : 0 < n) (x0 : n ≤ X) (x : 2 ≤ X) (x1 : κ ≤ X) (delta_le_v0_times_two_pow_T : X ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L) :
    (κ : ℝ) ^ a * (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) ≤ 1 / (2 * n) ∧ (1 : ℝ) / (2 * n) ≤ A 1 R := by
  have y0_in_domain_X : (2 : ℝ) ≤ X := by exact_mod_cast x
  have h_zero_set_cover : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have def_delta_weighted_term : (X : ℝ) ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L := by exact_mod_cast delta_le_v0_times_two_pow_T
  refine ⟨?_, ((div_le_one (by positivity)).2 (by linarith)).trans (Nat.one_le_cast.2 (ack_pos 6 R))⟩
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ (X : ℝ) ^ a * (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) * (X * X) := by gcongr
    _ = X ^ (a + 13) * (9 * (L + 1)) ^ a / 2 ^ L := by ring
    _ ≤ 1 := (div_le_one (by positivity)).2 def_delta_weighted_term

theorem property_C_monotone (one : column_operation_step) (norm_bound_via_real_span : heat_kernel_expansion) : twist_bound_statement := by
  intro R a n q m f G G' T b M twisted_coeval_term witt_trunc_lift co
  obtain ⟨p, dp, proj_omega_action, ideal_O_mul_vec_closed⟩ := one 3 (2 * R)
  obtain ⟨ha, hn, hq⟩ := M.dim
  obtain ⟨X, L, x0, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T, n_is_positive_choice_cardinality_bounds⟩ := rational_num_bound b ha
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have tower_hom_on_variables : (R : ℝ) ≤ X := by exact_mod_cast x0
  obtain ⟨Θ, h1, h2, -, h4, h5, reduction_coordinate_height_dichotomy⟩ := scaled_length b hn (N := fun j => T j - 1) (fun j => ⟨(M.teichm_ller_lift j).1, fun l =>
    (((M.teichm_ller_lift j).2.1 l).sub_right (.one_right _)).sub_left (.one_left _), fun i k => (norm_sub_le _ _).trans (by
      linarith [(M.teichm_ller_lift j).2.2 i k, norm_bound_identity i k])⟩) univ
  simp only [mem_univ, if_true, card_univ, Fintype.card_fin] at h2 reduction_coordinate_height_dichotomy
  have hT : ∀ j, Θ (Pi.single j 1) = T j := fun j => by simp [h2, root_system_parameters]
  have hp : ∀ z j, Θ (z + Pi.single j 1) = T j * Θ z := fun z j => by rw [add_comm, h1, hT]
  have tb : ∀ z ∈ U a, (∀ j, |(z j).re| ≤ 5) → ∀ w, (∀ j, ‖w j‖ = ‖z j‖) → shift_le_out (X * Real.exp (2 * reindexed_product_function z)) (Θ w) := fun z c y w e =>
    (reduction_coordinate_height_dichotomy w (fun j => (z j).im + 1) fun j => ⟨by linarith [c j], (e j).trans_le ((norm_le_abs_re_add_abs_im _).trans (by
      linarith [y j, (abs_le.2 ⟨by linarith [c j], by linarith⟩ : |(z j).im| ≤ (z j).im + 2)]))⟩).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast c0_prime_bound) (Real.exp_pos _).le)
  have s1 : ∀ z ∈ U a, 1 ≤ Real.exp (2 * reindexed_product_function z) := fun z c => Real.one_le_exp (by linarith [imag_shift_sum_nonneg c])
  have mp : ∀ z ∈ U a, ∀ j, G' (z + Pi.single j 1) * Θ (z + Pi.single j 1) = G' z * Θ z := fun z c j => by
    rw [hp, ← Matrix.mul_assoc, ((M.affine_transform z c).2 j).2]
  have bracket_c_a_zero : ∀ {w : V a}, (∀ j, |(w j).re| ≤ 1) → ∀ j, |(w j).re| ≤ 5 := fun y j => (y j).trans (by norm_num)
  have graded_alg_hom_iterated : ∀ z ∈ U a, shift_le_out (X ^ 4 * diophantine_approximation_structure_galois_descent_iterated_bounds R z) (G' z * Θ z) := fun z c => by
    obtain ⟨w, u, e, y, t⟩ := truncated_composition_in_kernel (H := fun z => G' z * Θ z) mp c
    rw [← show G' w * Θ w = G' z * Θ z from t, show diophantine_approximation_structure_galois_descent_iterated_bounds R z = diophantine_approximation_structure_galois_descent_iterated_bounds R w by simp only [diophantine_approximation_structure_galois_descent_iterated_bounds, e]]
    refine (shift_le_out.mul (c := R * Real.exp (R * reindexed_product_function w)) (fun k i => (M.to_onnf_abbrev w u y i k).2) (tb w u (bracket_c_a_zero y) w fun _ => rfl) hn (by positivity) (by positivity)).mono ?_
    calc _ = R * R * X * (Real.exp (R * reindexed_product_function w) * Real.exp (2 * reindexed_product_function w) * 1) := by ring
      _ ≤ X * X * X * (Real.exp (R * reindexed_product_function w) * Real.exp (2 * reindexed_product_function w) * Real.exp (2 * reindexed_product_function w)) := by gcongr; exact s1 w u
      _ ≤ X * X * X * (X * diophantine_approximation_structure_galois_descent_iterated_bounds R w) := mul_le_mul_of_nonneg_left (exp_product_upper_bound_bounded_analytic_matrix_approximation b ha n0_times_c0_cubed_bound u) (by positivity)
      _ = _ := by ring
  have gb : ∀ z ∈ U a, (∀ j, |(z j).re| ≤ 5) → shift_le_out (X ^ 6 * diophantine_approximation_structure_galois_descent_iterated_bounds R z) (G z) := fun z c v => by
    obtain ⟨w, u, e, y, t⟩ := truncated_composition_in_kernel (H := fun z => Θ (-z) * G z) (fun z c j => by
      rw [((M.affine_transform z c).2 j).1, ← Matrix.mul_assoc, ← hT, ← h1, neg_add, neg_add_cancel_right]) c
    have e' : reindexed_product_function w = reindexed_product_function z := by simp only [reindexed_product_function, e]
    rw [show G z = Θ z * (Θ (-w) * G w) by rw [show Θ (-w) * G w = Θ (-z) * G z from t, ← Matrix.mul_assoc, ← h1, add_neg_cancel, h5, Matrix.one_mul]]
    refine ((tb z c v z fun _ => rfl).mul ((tb w u (bracket_c_a_zero y) (-w) fun _ => norm_neg _).mul (c' := R * Real.exp (R * reindexed_product_function w)) (fun i k => (M.to_onnf_abbrev w u y i k).1) hn
      (by positivity) (by positivity)) hn (by positivity) (by positivity)).mono ?_
    rw [e']
    calc _ = R * R * R * X ^ 2 * (Real.exp (R * reindexed_product_function z) * Real.exp (2 * reindexed_product_function z) * Real.exp (2 * reindexed_product_function z)) := by ring
      _ ≤ X * X * X * X ^ 2 * (X * diophantine_approximation_structure_galois_descent_iterated_bounds R z) := mul_le_mul (by gcongr) (exp_product_upper_bound_bounded_analytic_matrix_approximation b ha n0_times_c0_cubed_bound c) (by positivity) (by   positivity)
      _ = _ := by ring
  have xa : ∀ z ∈ U a, AnalyticAt ℂ (fun z => ∏ j, exp_decay_factor z j ^ R) z := (transcendental_witness.height_prod_le univ fun j _ => (co j).2.1.pow R).analytic set_is_open_analytic_quotient_lift twisted_coeval_term.1
  choose P weight_condition_commute_frobenius eisenstein_e2 using fun (t : Fin q) (k : Fin n) => norm_bound_via_real_span a L (fun z => (∏ j, exp_decay_factor z j ^ R) * (G' z * Θ z) t k) (X ^ 4)
    (fun z c => (xa z c).mul (analytic_on_matrix_multiplication (fun k i => (M.analytic i k).2 z c) (h4 z) t k)) fun z c => ⟨by
      refine le_of_mul_le_mul_right ?_ (exp_imaginary_product_positive (R := R) (z := z))
      rw [norm_mul, mul_right_comm]
      nth_rw 1 [← norm_inverse_product]
      rw [← norm_mul, product_inverse_cancellation, norm_one, one_mul]; exact graded_alg_hom_iterated z c t k, fun j => by simp only [invariant_under_unit_shift, mp z c]⟩
  obtain ⟨B, hB, positive_dot_set⟩ : ∃ B : V a → complex_matrix_analytic_diophantine_approximation q n, (∀ z t k, B z t k = MvPolynomial.eval (exp_decay_factor z) (P t k) * ∏ j, (exp_decay_factor z j)⁻¹ ^ R) ∧
      ∀ z j, B (z + Pi.single j 1) = B z := ⟨fun z => .of fun t k => MvPolynomial.eval (exp_decay_factor z) (P t k) * ∏ j, (exp_decay_factor z j)⁻¹ ^ R, fun _ _ _ => rfl, fun z j => by simp only [invariant_under_unit_shift]⟩
  have pB : ∀ t k, transcendental_witness (a * L * R + a * (R * R)) (U a) f (B · t k) := fun t k =>
    ((transcendental_witness.mv_polynomial_eval (weight_condition_commute_frobenius t k) fun j => (co j).2.1).mul ((transcendental_witness.height_prod_le univ fun j _ => (co j).2.2.pow R).mono (by simp))).congr fun z _ => hB z t k
  have ga := fun i k => (M.analytic i k).1
  have combined_gauge_map : ∀ k, field_data f G (a * L * R + a * (R * R)) fun i z => (G z * B z) i k := fun k => ⟨_, fun t => pB t k, fun _ _ _ => Matrix.mul_apply⟩
  have wp : ∀ j, ∀ z ∈ U a, G (z + Pi.single j 1) * B (z + Pi.single j 1) - Θ (z + Pi.single j 1) = T j * (G z * B z - Θ z) := fun j z c => by
    rw [positive_dot_set, hp, ((M.affine_transform z c).2 j).1, Matrix.mul_assoc, Matrix.mul_sub]
  have i0 : ∀ k i, structure_involution_properties (2 * R) ∅ (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) fun z => (G z * B z) i k - Θ z i k := fun k i => by
    refine ⟨fun z c => ((combined_gauge_map k).analytic ga twisted_coeval_term i z c).sub (h4 z i k), fun j _ z c ξ x => (iterated_fwd_diff_formula (W := fun z => G z * B z - Θ z) (wp j) c i k 3 x).trans
      (by rw [(M.teichm_ller_lift j).1, zero_mul]; rfl), fun z c => ?_, fun j x => absurd x (notMem_empty j)⟩
    have u := restricted_strip_subset_U c
    have y := exp_imaginary_product_positive (R := R) (z := z)
    have := (gb z u fun j => (c j).1.2).mul (M' := B z - G' z * Θ z) (c' := (9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L * diophantine_approximation_structure_galois_descent_iterated_bounds R z) (fun t k => by
      rw [Matrix.sub_apply, hB]; exact product_norm_division_bound (eisenstein_e2 t k z fun j => (c j).1.1)) hq (by positivity) (by positivity) i k
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, (M.affine_transform z u).1, Matrix.one_mul] at this
    refine this.trans ((mul_le_mul_of_nonneg_right tower_hom_on_variables (by positivity)).trans_eq ?_)
    rw [wt_eq]; ring
  choose v e2_product_positive inv_apply_2 using fun k => subpolynomial_counting_bound ga twisted_coeval_term witt_trunc_lift (κ := iterated_power_tower_bounded_height_finiteness 3 (3 + 2 * R + 9)) (fun g B one_le_y_x y2 h_zero_set_cover => ideal_O_mul_vec_closed g B one_le_y_x y2 fun z x y => h_zero_set_cover z x (y.trans (by norm_num)))
    dp proj_omega_action (fun j => (co j).1) (combined_gauge_map k) (of_symm_c h1 h2 k) (i0 k) univ
  choose A iterate_bound_by_next_a eA using e2_product_positive
  rw [card_univ, Fintype.card_fin] at iterate_bound_by_next_a inv_apply_2
  refine ⟨fun z => .of fun t k => A k t z, fun t k => (iterate_bound_by_next_a k t).mono n_is_positive_choice_cardinality_bounds, fun z c i k => ?_⟩
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := ((inv_apply_2 k i).congr (e' := fun z => (G z * (Matrix.of fun t k => A k t z) : algebraic_structure_data_centralizer_adjoin_approximation n) i k - (1 : algebraic_structure_data_centralizer_adjoin_approximation n) i k) fun z c => by
    simp only [piecewise_univ, h5, eA k i z c, Matrix.mul_apply, Matrix.of_apply]).fin c
  obtain ⟨w, w'⟩ := small (R := R) i.pos (hn.trans x0) (le_trans (by norm_num) (le_trans b x0)) x1 delta_le_v0_times_two_pow_T
  refine ⟨matrix_right_inverse.trans w, fun j => le_trans (le_of_eq ?_) ((matrix_left_inverse j).trans (mul_le_mul_of_nonneg_right (w.trans w') (Real.exp_pos _).le))⟩
  rw [degree_bound_with_growth, fderiv_sub_const]

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.abs_val_le_pow
