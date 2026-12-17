import Proofs.empty_module_10

open MvPolynomial

namespace multivariate_polynomial_homogeneous.gaussian_degree_bounds.multivariable_degree_bounds
open bounded_height_framework

private lemma bounded_integer_negation_vector_at_most_two {x : ℤ} (hx : |x| ≤ 3) : bounded_height_framework.negation_vector x ≤ 2 := by
  have h1 : (0 : ℝ) < max 1 |(x : ℝ)| := lt_max_of_lt_left one_pos
  have h2 : max 1 |(x : ℝ)| ≤ 3 := by
    refine max_le (by norm_num) ?_
    have h : ((|x| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast hx
    simpa [Int.cast_abs] using h
  have h3 := Real.log_le_sub_one_of_pos h1
  unfold bounded_height_framework.negation_vector
  linarith

private lemma multivariable_poly_coefficient_bound {ι : Type} {k Q : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hQ : 2 * (Q : ℝ) ≤ J)
    (hd : F.totalDegree ≤ k) (hc : ∀ a, |F.coeff a| ≤ 3) : height_bound_algebraic_independence k Q J F := by
  refine ⟨hd, fun a => ?_⟩
  have h := mul_le_mul_of_nonneg_left (bounded_integer_negation_vector_at_most_two (hc a)) (Nat.cast_nonneg (α := ℝ) Q)
  linarith

private lemma mv_polynomial_X_coeff_le_one {ι : Type} (i : ι) (a : ι →₀ ℕ)
    : |(X i : MvPolynomial ι ℤ).coeff a| ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

private lemma coeff_le_two (r : ℕ) (v : Fin 3)
    (a : variable_type_a r →₀ ℕ) : |(submodule_x r v).coeff a| ≤ 2 := by
  fin_cases v
  · exact (mv_polynomial_X_coeff_le_one _ a).trans (by norm_num)
  · exact (mv_polynomial_X_coeff_le_one _ a).trans (by norm_num)
  · show |(X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (variable_type_a r) ℤ).coeff a| ≤ 2
    rw [show (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (variable_type_a r) ℤ).coeff a =
      (X (Sum.inl 0) : MvPolynomial (variable_type_a r) ℤ).coeff a +
          (X (Sum.inl 1) : MvPolynomial (variable_type_a r) ℤ).coeff a by
        simp]
    exact (abs_add_le _ _).trans (by linarith [mv_polynomial_X_coeff_le_one (Sum.inl 0 : variable_type_a r) a,
                                       mv_polynomial_X_coeff_le_one (Sum.inl 1 : variable_type_a r) a])

private lemma poly_v_total_degree_bound (r : ℕ) (v : Fin 3) : (submodule_x r v).totalDegree ≤ 1 := by
  fin_cases v
  · simp [submodule_x, totalDegree_X]
  · simp [submodule_x, totalDegree_X]
  · simp only [submodule_x, Fin.reduceFinMk, Matrix.cons_val]
    exact (totalDegree_add _ _).trans (by simp [totalDegree_X])

private lemma product_is_monomial (r : ℕ) (v : Fin 3) : ∃ s, (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (variable_type_a r) ℤ) =
        monomial s 1 := by
  obtain ⟨s, hs⟩ : ∃ s, (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (variable_type_a r) ℤ) =
      monomial s 1 := by
    refine Finset.prod_induction _ (fun F => ∃ s, F = monomial s 1) ?_ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, by rw [monomial_mul_monomial, one_mul]⟩
    · exact ⟨0, by simp⟩
    · intro e _
      exact ⟨_, X_pow_eq_monomial⟩
  exact ⟨Finsupp.single _ 1 + s, by rw [hs, X, monomial_mul_monomial, one_mul]⟩

private lemma product_total_degree_bound_multivariable_degree_bounds (r : ℕ) (v : Fin 3) : (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (variable_type_a r) ℤ).totalDegree ≤
        r ^ 2 + 1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  have h : (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (variable_type_a r) ℤ).totalDegree ≤
      r * r := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X_pow]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun e : Fin r => (e : ℕ) + 1) r
      (fun e _ => e.isLt)
  nlinarith

theorem valuation_divisibility_condition_holds_diophantine_complexity_bounds : valuation_divisibility_condition_diophantine_complexity_bounds := by
  intro r k Q J hk hQ
  have hQ' : 2 * (Q : ℝ) ≤ J := hQ
  have from_membership : 1 ≤ k := le_of_add_le_right hk
  refine ⟨fun v => multivariable_poly_coefficient_bound hQ' ?_ fun a => ?_, fun j f => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ((poly_v_total_degree_bound r v).trans from_membership) ?_)
    exact (product_total_degree_bound_multivariable_degree_bounds r v).trans hk
  · obtain ⟨s, hs⟩ := product_is_monomial r v
    classical
    rw [corrected_polynomials, coeff_sub, hs, coeff_monomial]
    refine (abs_sub _ _).trans ?_
    have := coeff_le_two r v a
    split_ifs <;> simp <;> linarith
  · rcases j with _ | j <;> rcases f with x | i
    · exact multivariable_poly_coefficient_bound hQ' (by simpa [choose_witness, totalDegree_X] using from_membership)
        fun a => (mv_polynomial_X_coeff_le_one _ a).trans (by norm_num)
    · exact multivariable_poly_coefficient_bound hQ' (by simp [choose_witness]) fun a => by
        classical
        simp only [choose_witness, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact multivariable_poly_coefficient_bound hQ' (by simp [choose_witness]) fun a => by
        classical
        simp only [choose_witness, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact multivariable_poly_coefficient_bound hQ' ((poly_v_total_degree_bound r _).trans from_membership)
        fun a => (coeff_le_two r _ a).trans (by norm_num)

end multivariate_polynomial_homogeneous.gaussian_degree_bounds.multivariable_degree_bounds
