import Proofs.tower_exponent_bound
import Proofs.norm_degree_sieve_bound
import Proofs.height_transfer_inequalities
import Proofs.tower_height_bounds_transfer
import Proofs.piecewise_bound_heights
import Proofs.degree_log_discriminant
import Proofs.height_valuation_number_field
import Proofs.bivariate_poly_irreducible
import Proofs.bounded_approximation_positive
import Proofs.division_approximation_transfer

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.paired_relation_structure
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

private lemma coeff_house_bound_exp_zero {F : Type} [Field F] [NumberField F] (i : Fin 2 →₀ ℕ) :
    house (((X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).coeff i : 𝓞 F) : F) ≤ Real.exp 0 := by
  have h1 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  have hn : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
  rw [mv_poly_x0x1_x0_minus_x1_expansion, coeff_sub, coeff_monomial, coeff_monomial, Real.exp_zero]
  split_ifs <;> simp [h0, h1, hn]

theorem degree3_to_degree1_reduction {e₀ n B : ℕ} (group_convolution_form : diophantine_approximation_bound_algebraic_number_theory_minkowski 3 (1 / ((n + 1 : ℕ) + 1)) e₀ B) :
    height_upper_bound_with_error_term (1 / (n + 1)) e₀ B := by
  intro F _ _ x hx0 hx1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  simp only [← RingOfIntegers.coe_eq_algebraMap] at hx0 hx1 ⊢
  have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast corollary_Q
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx0
  have hab : a ≠ b := by rintro rfl; exact hx1 (div_self hbF)
  have hT := (error_term_basic_properties e₀ F).2.2.2.2 B
  have hN := nonneg_bounded_height_framework ((a : F) / b)
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  by_cases hlt : diophantine_approximation_height_bounds.ht ((a : F) / b) < threshold_time e₀ B F
  · nlinarith
  push Not at hlt
  have hhom : (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).IsHomogeneous 3 :=
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul ((isHomogeneous_X _ 0).sub (isHomogeneous_X _ 1))
  have hsq : Squarefree (map (algebraMap (𝓞 F) F) (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F))) := by
    simpa only [map_mul, map_sub, map_X] using x0_x1_x0_minus_x1_squarefree F
  have homogeneous_form_eval_diophantine_approximation_main_2 : eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) ≠ 0 := by
    simp [ha0, corollary_Q, sub_eq_zero, hab]
  have key := group_convolution_form F _ 0 hhom hsq le_rfl coeff_house_bound_exp_zero a b corollary_Q homogeneous_form_eval_diophantine_approximation_main_2 (by simpa using hlt)
  have delta_bound_hypothesis := height_bound_for_distinct_ratio a b ha0 corollary_Q hab
  push_cast at key
  have e : (1 + 1 / ((n : ℝ) + 1)) * ((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) = 1 := by
    field_simp; ring
  have log_bound_2 : diophantine_approximation_height_bounds.ht ((a : F) / b) ≤ (1 + 1 / ((n : ℝ) + 1)) * diophantine_approximation_height_bounds.normalized_varying_places_height ((a : F) / b) := calc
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
    threshold_time e₀ B F ≤ (9 * B * e₀.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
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
  unfold threshold_time normalized_log_discriminant_algebraic_number_theory_minkowski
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

variable (slope : bounded_estimate_prop)
include slope

theorem property_holds_tower_exponent_height_bounds {n a : ℕ} (hn : 0 < n) (hna : n ≤ a) :
    parametric_property_implication (fun F _ _ ι κ _ _ => nonzero_element_reduction_property F ι κ) (tower_exponent_bound_main_estimates_and_descent n) n a (auxiliary_sequence_bound_tower_exponent_height_bounds n a) :=
  have sq : ∀ {b c : ℕ}, n ≤ b → n ≤ (c + 1) * b ^ 2 := fun h =>
    h.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have h₃ : n ≤ 3 * a := by omega
  transfer_tower_exponent_height_bounds (tower_exponent_bound_at_least_one hn) bounded_approximation_secondary_result hn hna
    (transfer_height_bound (tower_exponent_bound_at_least_one hn) division_approximation_from_opaque hn h₃
      (hilbert_nullstellensatz_core.transcendence_size_parameter.Over.browning_sieve_bound_conclusion hn (sq h₃) (tower_exponent_bound_result slope (sq (sq h₃)))))

theorem degree_q_exists {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    diophantine_approximation_bound_algebraic_number_theory_minkowski q (1 / (t + 1)) (tower_exponent_bound_main_estimates_and_descent (aux_threshold q t)) (aux_composite_bound q t) :=
  main_approximation_result_tower_exponent_height_bounds (tower_exponent_bound_at_least_one (Nat.succ_pos _)) (complex_structure_matrix.matrix_step_function_data_structure.bounded_and_division_approximation_imply_main_proposal bounded_approximation_secondary_result division_approximation_from_opaque)
    _ _ _ _ q t hq (computable_approximation_triple q)
    (property_holds_tower_exponent_height_bounds slope (Nat.succ_pos _) (le_max_right _ _))

theorem degree1_exists (t : ℕ) : height_upper_bound_with_error_term (1 / (t + 1)) (specialized_threshold_t t) (specialized_bound_t t) :=
  degree3_to_degree1_reduction (degree_q_exists slope le_rfl (t + 1))

theorem computable_height_bound_for_nine_times_n_factorial : computable_height_bound_for_all_degrees final_bound_with_factorial := fun t _ F _ _ _ x h0 h1 =>
  (degree1_exists slope t F x h0 h1).trans (add_le_add le_rfl (power_bound_U_sixty _ _ F))

end bounded_height_framework.algebraic_number_theory_minkowski.paired_relation_structure
