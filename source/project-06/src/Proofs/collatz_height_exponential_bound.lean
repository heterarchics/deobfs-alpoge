import Proofs.tower_exponent_height
import Proofs.iterated_quadratic_form_bounds
import Proofs.power_bound_threshold_existence

namespace bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
open E E.hydra_growth_complexity_bounds height_bound_monomial_system height_bound_framework height_bound_framework.witt_approximation_core NumberField
open diophantine_approximation_height_bounds (sub_fin_succ)

open eventually_rat_approximation_pow4 (monotone_in_y_growth_bounds_diophantine from_power_bound)
open tower_data_probabilistic_independence_bounds (power_closure)

theorem bound_on_prime_function {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : tower_exponent_bound_main_estimates_and_descent n ≤ 2 ^ (3 * x + 56) :=
  calc tower_exponent_bound_main_estimates_and_descent n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((power_of_two_bounds_2.power_bound_inequality_natural h₀).trans (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem collatz_like_bound {x n a k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x) (ha : a ≤ 2 ^ x)
    (hk : equiv_structure 0 (2 * x + 100) 0 k) : equiv_structure 0 (36 * x + 460) 0 (auxiliary_sequence_bound_tower_exponent_height_bounds n a k) := by
  have c := @tower_bound_large_y 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  have a₁ : 6 * (3 * a) ^ 2 ≤ 2 ^ (2 * x + 6) :=
    calc _ = 54 * a ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ x) ^ 2 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ha 2)
      _ = _ := by ring
  unfold auxiliary_sequence_bound_tower_exponent_height_bounds explicit_growth_bound tower_data_probabilistic_independence_bounds.aux_func_b aux_bound_F auxiliary_bound_n_a_k tower_height_bound_main_estimates_and_descent
  generalize 6 * (3 * a) ^ 2 = b at a₁
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have k' : equiv_structure 0 (2 * x + 100) 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : equiv_structure 0 (9 * x + 145) 0 (adelic_transcendence_setup.tower_exponent_fn b b n (1000 * (8 * k ^ 2) ^ 8)) :=
    monotone_in_y_growth_bounds_diophantine (power_closure
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize adelic_transcendence_setup.tower_exponent_fn b b n (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @tower_bound_large_y 0 (9 * x + 145) (by omega)
  have h2 : equiv_structure 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega) (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := eventually_rat_approximation_pow4.composite_step (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (monotone_in_y_growth_bounds_diophantine (power_closure h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).shift_y
  have m := ((monotone_in_y_growth_bounds_diophantine (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((monotone_in_y_growth_bounds_diophantine (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := monotone_in_y_growth_bounds_diophantine (power_closure Q (bound_on_prime_function h₀ hn)) (show _ ≤ 36 * x + 420 by omega)
  have u := @tower_bound_large_y 0 (36 * x + 420) (by omega) 1
  have A := monotone_in_y_growth_bounds_diophantine (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide)) (show _ ≤ 36 * x + 420 by omega)
  have A' := monotone_in_y_growth_bounds_diophantine (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide)) (show _ ≤ 36 * x + 420 by omega)
  exact monotone_in_y_growth_bounds_diophantine ((A'.mul (((A.mul (((M.add u).mul (monotone_in_y_growth_bounds_diophantine T (by omega))).add u)).pow 2).add u)).mono
    (c' := 20) (by decide)) (by omega)

theorem total_height_bound_tower_exponent_height_bounds {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    specialized_threshold_t t ≤ 2 ^ (3 * l + 83) ∧ equiv_structure 0 (36 * l + 784) 10 (specialized_bound_t t) := by
  have e_image_finset : shifted_composite_expr 3 = 61 := rfl
  have el : s_q_t_bound 61 3 (t + 1) = l := by rw [s_q_t_bound, ← hl]; ring
  have hr₂ : 2 * q_t_bound 3 (t + 1) ≤ l := by rw [q_t_bound]; omega
  have hy : 20 ≤ l := by omega
  rw [specialized_threshold_t, specialized_bound_t, aux_composite_bound, aux_max_bound, aux_threshold, monic_homogeneous_degree_condition.parametrized_bound_via_composite_expressions, monic_homogeneous_degree_condition.auxiliary_polynomial_bound_expression, monic_homogeneous_degree_condition.auxiliary_index_function_composition, composite_bound_height_bound_framework_4, e_image_finset, el]
  clear hl el
  generalize q_t_bound 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @tower_bound_large_y 0 l hy
  have n₁ := @tower_bound_large_y 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, equiv_structure 0 l c x → c ≤ 60 → equiv_structure 0 (2 * l + 60) 0 x := fun h hc => monotone_in_y_growth_bounds_diophantine h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : equiv_structure 0 l 0 l := tower_bound_of_single_exp Nat.lt_two_pow_self.le
  have R : equiv_structure 0 l 0 r := L.weight_dominate hr
  have m0 : 2 * half_power_of_two 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [half_power_of_two, offset_q_plus_four, pow_succ]
    omega
  have M : equiv_structure 0 l 11 (half_power_of_two 3 l + 1) := (tower_bound_of_single_exp (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * half_power_of_two 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : equiv_structure 0 (2 * l + 60) 0 (bound_l 3 l) := monotone_in_y_growth_bounds_diophantine (power_closure
    ((((n₀ 2).mul (T.mul (L.add (n₀ (composite_expr_plus_2linear 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30) (by decide)) S)
    (by omega)
  have P : equiv_structure 0 l 13 (bound_q_m 3 (half_power_of_two 3 l)) := (n₀ (4 * 3)).mul M
  have A : equiv_structure 0 l 20 (bound_q_s_l_m 3 61 l (half_power_of_two 3 l)) := (P.mul (T.mul (L.weight_dominate (Nat.sub_le _ _)))).mono (by decide)
  have C : equiv_structure 0 l 22 (bound_m_times_base 61 l (half_power_of_two 3 l)) := (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : equiv_structure 0 (2 * l + 60) 20 (global_bound_constant 1 3 r 61 l (half_power_of_two 3 l) (bound_l 3 l)) :=
    ((up ((n₀ (100 * 1 * 3)).mul (R.pow 4)) (by decide)).mul ((up ((P.add C).add A) (by decide)).add
      ((n₁ ((8 * 1) ^ (1 + 1))).mul (((up A (by decide)).add κ).add (n₁ 1))))).mono (by decide)
  have order : half_power_of_two 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : max (r ^ 2 + 11) (half_power_of_two 3 l + 1) ≤ 2 ^ (l + 9) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    exact max_le (by rw [pow_add]; omega) order
  have lift : ∀ {c x : ℕ}, equiv_structure 0 l c x → c ≤ 60 → equiv_structure 0 (36 * l + 784) 0 x := fun h hc => monotone_in_y_growth_bounds_diophantine h (by omega)
  have B := monotone_in_y_growth_bounds_diophantine (collatz_like_bound (x := l + 9) (by omega) (Nat.succ_pos _) order shape
    (monotone_in_y_growth_bounds_diophantine Z (by omega))) (show _ ≤ 36 * l + 784 by omega)
  exact ⟨(bound_on_prime_function (Nat.succ_pos _) order).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((lift ((n₀ 100).mul (((n₀ 3).add R).pow 5)) (by decide)).mul
      ((lift (((n₀ 3).mul A).add (n₀ 9)) (by decide)).add B)).add B).mono (by decide)⟩

theorem height_exponential_bound (t : ℕ) : specialized_threshold_t t ≤ 2 ^ (2 ^ 13 * (t + 2)) :=
  le_trans (total_height_bound_tower_exponent_height_bounds rfl).1 (Nat.pow_le_pow_right two_pos (by omega))

theorem collatz_iterate_bound (t : ℕ) : specialized_bound_t t ≤ sub_fin_succ 2 (2 ^ 16 * (t + 2)) :=
  le_trans (total_height_bound_tower_exponent_height_bounds rfl).2 (f_h_monotone 2 (by omega))

theorem bound_by_power_of_two (t : ℕ) : final_bound_with_factorial t ≤ sub_fin_succ 2 (2 ^ 16 * (t + 2)) := by
  obtain ⟨E, C⟩ := total_height_bound_tower_exponent_height_bounds (t := t) rfl
  have E' : equiv_structure 0 (36 * (1488 * (t + 2)) + 784) 0 (specialized_threshold_t t).factorial := monotone_in_y_growth_bounds_diophantine
    ((power_closure (from_power_bound E le_rfl) E).weight_dominate (Nat.factorial_le_pow _)) (by omega)
  exact le_trans ((((tower_bound_large_y (by omega) 9).mul C).mul E').mono (c' := 20) (by decide)) (f_h_monotone 2 (by omega))

theorem inverse_factorial_superexponential_bound (slope : bounded_estimate_prop) (t : ℕ) :
    height_upper_bound_with_error_term (1 / (t + 1)) (2 ^ (2 ^ 13 * (t + 2))) (sub_fin_succ 2 (2 ^ 16 * (t + 2))) := by
  intro F _ _ x h0 h1
  refine (degree1_exists slope t F x h0 h1).trans (add_le_add le_rfl
    (((error_term_basic_properties _ F).2.1 _ _ (collatz_iterate_bound t)).trans ?_))
  exact (error_term_basic_properties _ F).2.2.2.1 _ _ (height_exponential_bound t)

theorem of_power_bound (slope : bounded_estimate_prop) :
    computable_height_bound_for_all_degrees fun t => sub_fin_succ 2 (2 ^ 16 * (t + 2)) := fun t d F _ _ hd x h0 h1 =>
  (computable_height_bound_for_nine_times_n_factorial slope t d F hd x h0 h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (bound_by_power_of_two t)) (add_nonneg zero_le_one (Real.log_nonneg (by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))))))

end bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
