import Proofs.tower_exponent_bound
import Proofs.diophantine_approximation_3
import Proofs.tower_exponent_height
import Proofs.number_field_valuation_polynomial
import Proofs.minkowski_lattice_bound
import Proofs.quadratic_form_growth
import Proofs.growth_bound_transfer

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
open NumberField Module MvPolynomial height_bound_framework height_bound_framework.witt_approximation_core

private lemma mv_poly_x0x1_x0_minus_x1_expansion (R : Type) [CommRing R] :
    (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 -
        monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
  have e1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 0 1 =
      Finsupp.single 0 2 + Finsupp.single 1 1 := by
    ext j; fin_cases j <;> simp
  have e2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 1 1 =
      Finsupp.single 0 1 + Finsupp.single 1 2 := by
    ext j; fin_cases j <;> simp
  simp only [X, monomial_mul_monomial, one_mul, mul_sub, e1, e2]

private lemma mv_poly_coefficient_house_bound {F : Type} [Field F] [NumberField F] (i : Fin 2 →₀ ℕ) :
    house (((X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).coeff i : 𝓞 F) : F) ≤
        Real.exp 0 := by
  have h1 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  have hn : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
  rw [mv_poly_x0x1_x0_minus_x1_expansion, coeff_sub, coeff_monomial, coeff_monomial, Real.exp_zero]
  split_ifs <;> simp [h0, h1, hn]

theorem height_bound_reduction {e₀ n B : ℕ} (group_convolution_form : homogeneous_polynomial_height_bound_tower_exponent_height_bounds_3 3 (1 / ((n + 1 : ℕ) + 1)) e₀ B) :
    height_approximation_property_statement (1 / (n + 1)) e₀ B := by
  intro F _ _ x hx0 hx1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  simp only [← RingOfIntegers.coe_eq_algebraMap] at hx0 hx1 ⊢
  have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast corollary_Q
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx0
  have hab : a ≠ b := by rintro rfl; exact hx1 (div_self hbF)
  have hT := (error_bound_basic_properties e₀ F).2.2.2.2 B
  have hN := nonneg_of_real_valuation ((a : F) / b)
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  by_cases hlt : diophantine_approximation_height_bounds.ht ((a : F) / b) < step_three e₀ B F
  · nlinarith
  push Not at hlt
  have hhom : (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).IsHomogeneous 3 :=
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul
        ((isHomogeneous_X _ 0).sub (isHomogeneous_X _ 1))
  have hsq : Squarefree (map (algebraMap (𝓞 F) F)
      (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F))) := by
    simpa only [map_mul, map_sub, map_X] using x0_x1_x0_minus_x1_squarefree F
  have homogeneous_form_eval_diophantine_approximation_main_2 : eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) ≠ 0 := by
    simp [ha0, corollary_Q, sub_eq_zero, hab]
  have key := group_convolution_form F _ 0 hhom hsq le_rfl mv_poly_coefficient_house_bound a b corollary_Q homogeneous_form_eval_diophantine_approximation_main_2 (by simpa using hlt)
  have delta_bound_hypothesis := product_inequality_versus_opaque_function a b ha0 corollary_Q hab
  push_cast at key
  have e : (1 + 1 / ((n : ℝ) + 1)) * ((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) = 1 := by
    field_simp; ring
  have log_bound : diophantine_approximation_height_bounds.ht ((a : F) / b) ≤ (1 + 1 / ((n : ℝ) + 1)) * diophantine_approximation_height_bounds.normalized_varying_places_height ((a : F) / b) := calc
    diophantine_approximation_height_bounds.ht ((a : F) / b) = (1 + 1 / ((n : ℝ) + 1)) * (((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) *
        diophantine_approximation_height_bounds.ht ((a : F) / b)) := by rw [← mul_assoc, e, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (key.trans delta_bound_hypothesis) (by positivity)
  linarith

private lemma log_bound_by_factorial_exp (B : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    (1 + Real.log d) ^ B ≤ B.factorial * (Real.exp 1 * d) := by
  have hy : 0 ≤ 1 + Real.log d := by linarith [Real.log_nonneg hd]
  have h := Real.pow_div_factorial_le_exp _ hy B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by positivity)] at h
  linarith

theorem power_bound_U_sixty (e₀ B : ℕ) (F : Type) [Field F] [NumberField F] :
    step_three e₀ B F ≤ (9 * B * e₀.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  set d : ℝ := (finrank ℚ F : ℝ) with d_finrank
  set L : ℝ := Real.log |(discr F : ℝ)| with l_def
  have moller_column_decomposition : (1 : ℝ) ≤ d := by
    rw [d_finrank]; exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have h0 : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
    have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by exact_mod_cast h0)
    exact this
  have tower_degree_lower_bound : d ≤ 2 * (1 + L) := degree_bound_by_log_discriminant F
  have house_pow_le_pow_house := log_bound_by_factorial_exp e₀ moller_column_decomposition
  have he := Real.exp_one_lt_d9
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hf : (0 : ℝ) ≤ e₀.factorial := Nat.cast_nonneg _
  have hr : 0 ≤ 1 + L / d := by positivity
  have key : (1 + L / d) * d = d + L := by field_simp
  unfold step_three normalized_log_discriminant_algebraic_number_theory_minkowski
  rw [← d_finrank, ← l_def]
  push_cast
  have one : 1 ≤ (1 + Real.log d) ^ e₀ := one_le_pow₀ (by linarith [Real.log_nonneg moller_column_decomposition])
  have hq : 0 ≤ L / d := by positivity
  calc (B : ℝ) * ((1 + Real.log d) ^ e₀ + L / d) ≤ B * (1 + Real.log d) ^ e₀ * (1 + L / d) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hB
    _ ≤ B * (e₀.factorial * (Real.exp 1 * d)) * (1 + L / d) := by gcongr
    _ = B * e₀.factorial * Real.exp 1 * (d + L) := by rw [← key]; ring
    _ ≤ B * e₀.factorial * 3 * (3 * (1 + L)) := by
        have hBf : 0 ≤ (B : ℝ) * e₀.factorial := mul_nonneg hB hf
        gcongr
        · linarith
        · linarith
    _ = 9 * B * e₀.factorial * (1 + L) := by ring

theorem tower_exponent_bound_at_least_one {n : ℕ} (hn : 0 < n) : 1 ≤ tower_exponent_bound_main_estimates_and_descent n :=
  Nat.mul_pos (by omega) (pow_pos (by unfold E.main_result_estimates.exponent_bound_formula_main_result_estimates; omega) 2)

variable (slope : number_field_bound_prop)
include slope

theorem property_holds_tower_exponent_height_bounds {n a : ℕ} (hn : 0 < n) (hna : n ≤ a) :
    parametric_property_universal (fun F _ _ ι κ _ _ => nonzero_element_reduction_property F ι κ) (tower_exponent_bound_main_estimates_and_descent n) n a (auxiliary_nat_function_param_n_a n a) :=
  have sq : ∀ {b c : ℕ}, n ≤ b → n ≤ (c + 1) * b ^ 2 := fun h =>
    h.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have h₃ : n ≤ 3 * a := by omega
  bound_transfer_3a_to_a (tower_exponent_bound_at_least_one hn) bounded_approximation_secondary_result hn hna
    (bound_transfer_6a2_to_a (tower_exponent_bound_at_least_one hn) division_approximation_property_holds hn h₃
      (hilbert_nullstellensatz_core.transcendence_size_parameter.Over.diophantine_approximation_bound_number_field_main_result hn (sq h₃) (tower_exponent_bound_result slope (sq (sq h₃)))))

theorem height_bound_for_q_ge_3 {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    homogeneous_polynomial_height_bound_tower_exponent_height_bounds_3 q (1 / (t + 1)) (tower_exponent_bound_main_estimates_and_descent (aux_threshold q t)) (composed_nat_value_q_t q t) :=
  main_conclusion_from_hypotheses_tower_exponent_height_bounds (tower_exponent_bound_at_least_one (Nat.succ_pos _))
      (witt_vector_height_bounds.matrix_step_function_data_structure.theorem_main_result_4 bounded_approximation_secondary_result division_approximation_property_holds)
    _ _ _ _ q t hq (theorem_applied q)
    (property_holds_tower_exponent_height_bounds slope (Nat.succ_pos _) (le_max_right _ _))

theorem degree1_exists (t : ℕ) : height_approximation_property_statement (1 / (t + 1)) (specialized_threshold_t t) (specialized_nat_value t) :=
  height_bound_reduction (height_bound_for_q_ge_3 slope le_rfl (t + 1))

theorem computable_height_bound_main : computable_height_bound_for_all_degrees nine_times_n_times_factorial_bound :=
  fun t _ F _ _ _ x h0 h1 =>
  (degree1_exists slope t F x h0 h1).trans (add_le_add le_rfl (power_bound_U_sixty _ _ F))

end bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality

end

end

namespace bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
open E E.hydra_growth_complexity_bounds height_bound_monomial_system height_bound_framework height_bound_framework.witt_approximation_core NumberField
open diophantine_approximation_height_bounds (dense_subring_structure_construction)

open eventually_rat_approximation_pow4 (monotone_in_y_growth_bounds_diophantine from_power_bound)
open tower_data_probabilistic_independence_bounds (power_relation_preservation)

theorem exponential_bound_tower_exponent_height_bounds {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : tower_exponent_bound_main_estimates_and_descent n ≤ 2 ^ (3 * x + 56) :=
  calc tower_exponent_bound_main_estimates_and_descent n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((power_of_two_bounds_2.power_bound_inequality_natural h₀).trans
              (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem complexity_bound_growth {x n a k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x)
    (ha : a ≤ 2 ^ x)
    (hk : equiv_structure 0 (2 * x + 100) 0 k) : equiv_structure 0 (36 * x + 460) 0 (auxiliary_nat_function_param_n_a n a k) := by
  have c := @tower_bound_large_y 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  have a₁ : 6 * (3 * a) ^ 2 ≤ 2 ^ (2 * x + 6) :=
    calc _ = 54 * a ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ x) ^ 2 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ha 2)
      _ = _ := by ring
  unfold auxiliary_nat_function_param_n_a growth_bound_formula_algebraic_number_theory_minkowski tower_data_probabilistic_independence_bounds.diophantine_expression aux_bound_F auxiliary_bound_n_a_k tower_height_bound_main_estimates_and_descent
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
  have T : equiv_structure 0 (9 * x + 145) 0 (adelic_transcendence_setup.exponent_bound_formula_diophantine_complexity_bounds b b n (1000 * (8 * k ^ 2) ^ 8)) :=
    monotone_in_y_growth_bounds_diophantine (power_relation_preservation
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize adelic_transcendence_setup.exponent_bound_formula_diophantine_complexity_bounds b b n (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @tower_bound_large_y 0 (9 * x + 145) (by omega)
  have h2 : equiv_structure 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega)
        (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := eventually_rat_approximation_pow4.growth_bound_growth_bounds_diophantine (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (monotone_in_y_growth_bounds_diophantine (power_relation_preservation h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).relation_shift
  have m := ((monotone_in_y_growth_bounds_diophantine (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono
      (c' := 2) (by decide)
  have Q := ((monotone_in_y_growth_bounds_diophantine (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := monotone_in_y_growth_bounds_diophantine (power_relation_preservation Q (exponential_bound_tower_exponent_height_bounds h₀ hn))
      (show _ ≤ 36 * x + 420 by omega)
  have u := @tower_bound_large_y 0 (36 * x + 420) (by omega) 1
  have A := monotone_in_y_growth_bounds_diophantine (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide))
      (show _ ≤ 36 * x + 420 by omega)
  have A' := monotone_in_y_growth_bounds_diophantine (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide))
      (show _ ≤ 36 * x + 420 by omega)
  exact monotone_in_y_growth_bounds_diophantine ((A'.mul (((A.mul (((M.add u).mul (monotone_in_y_growth_bounds_diophantine T (by omega))).add u)).pow 2).add
      u)).mono
    (c' := 20) (by decide)) (by omega)

theorem joint_bound_for_l {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    specialized_threshold_t t ≤ 2 ^ (3 * l + 83) ∧ equiv_structure 0 (36 * l + 784) 10 (specialized_nat_value t) := by
  have e_image_finset : shifted_composite_expr 3 = 61 := rfl
  have el : s_q_t_bound 61 3 (t + 1) = l := by rw [s_q_t_bound, ← hl]; ring
  have hr₂ : 2 * q_t_bound 3 (t + 1) ≤ l := by rw [q_t_bound]; omega
  have hy : 20 ≤ l := by omega
  rw [specialized_threshold_t, specialized_nat_value, composed_nat_value_q_t, aux_max_bound, aux_threshold, witt_vector_height_bounds.def_witt_vector_height_bounds_3, witt_vector_height_bounds.effective_degree_bound,
      witt_vector_height_bounds.auxiliary_index_function_composition, composite_natural_number_function, e_image_finset, el]
  clear hl el
  generalize q_t_bound 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @tower_bound_large_y 0 l hy
  have n₁ := @tower_bound_large_y 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, equiv_structure 0 l c x → c ≤ 60 → equiv_structure 0 (2 * l + 60) 0 x :=
      fun h hc => monotone_in_y_growth_bounds_diophantine h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : equiv_structure 0 l 0 l := tower_bound_of_single_exp Nat.lt_two_pow_self.le
  have R : equiv_structure 0 l 0 r := L.weight_dominate hr
  have m0 : 2 * power_of_4_minus_one 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl,
          ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [power_of_4_minus_one, offset_q_plus_four, pow_succ]
    omega
  have M : equiv_structure 0 l 11 (power_of_4_minus_one 3 l + 1) := (tower_bound_of_single_exp (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * power_of_4_minus_one 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : equiv_structure 0 (2 * l + 60) 0 (exponent_bound_formula_witt_approximation_core 3 l) := monotone_in_y_growth_bounds_diophantine (power_relation_preservation
    ((((n₀ 2).mul (T.mul (L.add (n₀ (composite_expr_plus_2linear 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30)
        (by decide)) S)
    (by omega)
  have P : equiv_structure 0 l 13 (bound_q_m 3 (power_of_4_minus_one 3 l)) := (n₀ (4 * 3)).mul M
  have A : equiv_structure 0 l 20 (bound_q_s_l_m 3 61 l (power_of_4_minus_one 3 l)) :=
      (P.mul (T.mul (L.weight_dominate (Nat.sub_le _ _)))).mono (by decide)
  have C : equiv_structure 0 l 22 (bound_m_times_base 61 l (power_of_4_minus_one 3 l)) :=
      (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : equiv_structure 0 (2 * l + 60) 20 (global_bound_constant 1 3 r 61 l (power_of_4_minus_one 3 l) (exponent_bound_formula_witt_approximation_core 3 l)) :=
    ((up ((n₀ (100 * 1 * 3)).mul (R.pow 4)) (by decide)).mul ((up ((P.add C).add A) (by decide)).add
      ((n₁ ((8 * 1) ^ (1 + 1))).mul (((up A (by decide)).add κ).add (n₁ 1))))).mono (by decide)
  have order : power_of_4_minus_one 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : max (r ^ 2 + 11) (power_of_4_minus_one 3 l + 1) ≤ 2 ^ (l + 9) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    exact max_le (by rw [pow_add]; omega) order
  have lift : ∀ {c x : ℕ}, equiv_structure 0 l c x → c ≤ 60 → equiv_structure 0 (36 * l + 784) 0 x :=
      fun h hc => monotone_in_y_growth_bounds_diophantine h (by omega)
  have B := monotone_in_y_growth_bounds_diophantine (complexity_bound_growth (x := l + 9) (by omega) (Nat.succ_pos _) order shape
    (monotone_in_y_growth_bounds_diophantine Z (by omega))) (show _ ≤ 36 * l + 784 by omega)
  exact ⟨(exponential_bound_tower_exponent_height_bounds (Nat.succ_pos _) order).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((lift ((n₀ 100).mul (((n₀ 3).add R).pow 5)) (by decide)).mul
      ((lift (((n₀ 3).mul A).add (n₀ 9)) (by decide)).add B)).add B).mono (by decide)⟩

theorem height_exponential_bound (t : ℕ) : specialized_threshold_t t ≤ 2 ^ (2 ^ 13 * (t + 2)) :=
  le_trans (joint_bound_for_l rfl).1 (Nat.pow_le_pow_right two_pos (by omega))

theorem collatz_iterate_bound (t : ℕ) : specialized_nat_value t ≤ dense_subring_structure_construction 2 (2 ^ 16 * (t + 2)) :=
  le_trans (joint_bound_for_l rfl).2 (tower_two_monotone 2 (by omega))

theorem upper_bound_tower_exponent_height_bounds (t : ℕ) : nine_times_n_times_factorial_bound t ≤ dense_subring_structure_construction 2 (2 ^ 16 * (t + 2)) := by
  obtain ⟨E, C⟩ := joint_bound_for_l (t := t) rfl
  have E' : equiv_structure 0 (36 * (1488 * (t + 2)) + 784) 0 (specialized_threshold_t t).factorial := monotone_in_y_growth_bounds_diophantine
    ((power_relation_preservation (from_power_bound E le_rfl) E).weight_dominate (Nat.factorial_le_pow _))
        (by omega)
  exact le_trans ((((tower_bound_large_y (by omega) 9).mul C).mul E').mono (c' := 20) (by decide))
      (tower_two_monotone 2 (by omega))

theorem inverse_factorial_superexponential_bound (slope : number_field_bound_prop) (t : ℕ) :
    height_approximation_property_statement (1 / (t + 1)) (2 ^ (2 ^ 13 * (t + 2))) (dense_subring_structure_construction 2 (2 ^ 16 * (t + 2))) := by
  intro F _ _ x h0 h1
  refine (degree1_exists slope t F x h0 h1).trans (add_le_add le_rfl
    (((error_bound_basic_properties _ F).2.1 _ _ (collatz_iterate_bound t)).trans ?_))
  exact (error_bound_basic_properties _ F).2.2.2.1 _ _ (height_exponential_bound t)

theorem slope_special_power_bound (slope : number_field_bound_prop) :
    computable_height_bound_for_all_degrees fun t => dense_subring_structure_construction 2 (2 ^ 16 * (t + 2)) := fun t d F _ _ hd x h0 h1 =>
  (computable_height_bound_main slope t d F hd x h0 h1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (upper_bound_tower_exponent_height_bounds t)) (add_nonneg zero_le_one (Real.log_nonneg (by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))))))

end bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
