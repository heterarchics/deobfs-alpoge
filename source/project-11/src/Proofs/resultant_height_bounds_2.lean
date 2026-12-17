import Proofs.dual_number_product_coeff
import Proofs.successor_growth_iterate
import Proofs.integral_unit_valuation

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
namespace vandermonde_main_results
open bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results
namespace resultant_height_bounds
open _root_.NumberField MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

section Algebra
variable {F : Type} [Field F] [CharZero F]

theorem aeval_int_to_field_commutes_resultant_height_bounds_2 {ι : Type} (e : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aeval (fun i => (e i : F)) f = ((aeval e f : ℚ) : F) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem chain_indicator_commutes_with_coe {ι : Type} [Fintype ι] (e v : ι → ℚ) (f : MvPolynomial ι ℤ) :
    edge_point (fun i => (e i : F)) (fun i => (v i : F)) f = ((edge_point e v f : ℚ) : F) := by
  simp only [edge_point, aeval_int_to_field_commutes_resultant_height_bounds_2, Rat.cast_sum, Rat.cast_mul]

theorem absolute_value_bound_via_padic_norm (w : AbsoluteValue F ℝ) {p n : ℕ}
    (complex_sign_to_zmod2 : ∀ t : ℚ, w (t : F) = ((padicNorm p t : ℚ) : ℝ) ^ n) {ι : Type} [Fintype ι] (e v : ι → ℚ)
    (f : MvPolynomial ι ℤ) {c : ℚ} (hc : 0 ≤ c)
        (h : padicNorm p (edge_point e v f) ≤ padicNorm p (aeval e f) * c) :
    w (edge_point (fun i => (e i : F)) (fun i => (v i : F)) f) ≤ (c : ℝ) ^ n * w
        (aeval (fun i => (e i : F)) f) := by
  rw [chain_indicator_commutes_with_coe, aeval_int_to_field_commutes_resultant_height_bounds_2, complex_sign_to_zmod2, complex_sign_to_zmod2, ← mul_pow]
  refine pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) ?_ n
  rw [mul_comm]
  exact_mod_cast h

end Algebra

theorem bilinear_form_X_eval {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (a : ι) : edge_point y u
    (X a) = u a := by
  classical
  simp [edge_point, pderiv_X, Pi.single_apply]

theorem resultant_of_difference_of_variables {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (a b : ι) :
    edge_point y u (X a - X b) = u a - u b := by
  rw [← bilinear_form_X_eval y u a, ← bilinear_form_X_eval y u b]
  simp only [edge_point, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem resultant_of_one_plus_variable {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (i : ι) :
    edge_point y u (C 1 + X i) = u i := by
  rw [← bilinear_form_X_eval y u i]
  simp only [edge_point, map_add, pderiv_C, zero_add]

theorem height_bound_monotonicity_resultant_height_bounds_2 (f_is_additive : polynomial_l1_norm_height) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  (f_is_additive σ σ g g' P P).1 h hP

theorem of_X_variable (f_is_additive : polynomial_l1_norm_height) {σ : Type} (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) :=
  (f_is_additive σ σ 0 0 0 0).2.2.1 i

theorem difference_of_variables_degree_bound (f_is_additive : polynomial_l1_norm_height) {σ : Type} (i j : σ) : main_estimates_and_descent 2
    (X i - X j : MvPolynomial σ ℤ) := by
  rw [sub_eq_add_neg]
  exact (f_is_additive σ σ 1 1 (X i) (-X j)).2.2.2.2.2.1 (of_X_variable f_is_additive i)
      ((f_is_additive σ σ 1 1 (X j) 0).2.2.2.2.1 (of_X_variable f_is_additive j))

theorem one_plus_variable_degree_bound (f_is_additive : polynomial_l1_norm_height) {σ : Type} (i : σ) : main_estimates_and_descent 2
    (C 1 + X i : MvPolynomial σ ℤ) :=
  (f_is_additive σ σ 1 1 (C 1) (X i)).2.2.2.2.2.1 ((f_is_additive σ σ 1 1 0 0).2.2.2.1 1 (by norm_num))
      (of_X_variable f_is_additive i)

theorem sequence_selector_def {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) : G (g + 2) ≤ G' g ∧ G (g + 2) * G
    (g + 2) ≤ G' g := by
  have h1 : g + 2 ≤ G^[1] g := by simpa using h.1.g_lower_bound_linear g
  have h2 : G (g + 2) ≤ G^[2] g := h.1.lift_one_step h1
  exact ⟨h.le h2 (by norm_num), h.le (h.1.entropy_subadditive h2 h2) (by norm_num)⟩

theorem factorial_power_dvd_factorial_mul (B : ℕ) : ∀ k : ℕ, B.factorial ^ k ∣ (k * B).factorial
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, add_one_mul]
    exact (mul_dvd_mul_right (factorial_power_dvd_factorial_mul B k) _).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem elementary_symmetric_polynomial_integrality {F : Type} [Field F] {d : ℕ} (z : Fin d → F)
    (hz : ∀ b, IsIntegral ℤ (z b)) (i : Fin d) :
    IsIntegral ℤ (vandermonde_main_results.fst_divisor_height z i) := by
  have h : (∏ a, (Polynomial.X - Polynomial.C (z a))) =
      (∏ a, (Polynomial.X - Polynomial.C (⟨z a, hz a⟩ : integralClosure ℤ F))).map
        (algebraMap (integralClosure ℤ F) F) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] <;> rfl
  rw [vandermonde_main_results.fst_divisor_height, h, Polynomial.coeff_map]
  exact (Polynomial.coeff _ _ : integralClosure ℤ F).2

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.vandermonde_main_results.resultant_height_bounds

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
namespace vandermonde_main_results
open bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results
open _root_.NumberField MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
    multivariate_polynomial_homogeneous.minimal_poly_height_bounds.vandermonde_main_results.resultant_height_bounds

theorem main_result_assembled_vandermonde_main_results : vandermonde_main_results.resultant_height_bounds := by
  intro f_is_additive card_fin_option_le_nq radical chain_from_atTop_convergence strict G G' hG speed g d m F _ _ τ z R e v a main_theorem_assembly_3 hinj hint
      delta_bound_hypothesis he boolean_component_weight i_eq_map
  generalize hβ : (fun b => Polynomial.aeval (z b) R) = β at boolean_component_weight
  have inductive_bound : β a = Polynomial.aeval (z a) R := by rw [← hβ]
  rw [← inductive_bound]
  obtain ⟨b_le_g_sub_u, h_lin_form_bound⟩ := sequence_selector_def hG g
  have integrality_adjoint_kernel_2 : g + 2 + 2 ≤ G (g + 2) := hG.1.g_lower_bound_linear _
  have hB0 : 0 < G (g + 2) := by omega
  obtain ⟨h_perturbation, perturbation_weight, hw, -⟩ := card_fin_option_le_nq F
  apply valuation_radical_condition.padic_norm_integrality.unit_valuation_implies_integral
  intro w
  obtain ⟨hn, complex_sign_to_zmod2, -, -⟩ := hw w
  obtain ⟨p, h_submodule_pow_le⟩ : ∃ p, h_perturbation w = p := ⟨_, rfl⟩
  rw [h_submodule_pow_le] at complex_sign_to_zmod2
  have := Fact.mk p.2
  have h_factorial_bound : ∀ k : ℕ, w (k : F) ≤ 1 := fun k => by
    simpa using valuation_radical_condition.padic_norm_integrality.padic_norm_pow_le_one (F := F) complex_sign_to_zmod2 (padicNorm.of_nat (p := (p
        : ℕ)) k)
  by_cases hA : (p : ℕ) ∣ m * (G' g).factorial
  ·
    have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT := (chain_from_atTop_convergence _ hB0).2 F w.1 hw1
    have h_det_bound_2 : ∀ t : ℚ, w.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ perturbation_weight w := complex_sign_to_zmod2
    have hΛ : ∀ f, main_estimates_and_descent (G (g + 2)) f →
        w.1 (edge_point (vandermonde_main_results.fst_divisor_height z) (vandermonde_main_results.dual_product_coeff z β) f) ≤ ((1 : ℚ) : ℝ) ^ perturbation_weight w * w.1
            (aeval (vandermonde_main_results.fst_divisor_height z) f) := by
      intro f hf
      rw [he, boolean_component_weight]
      have h := i_eq_map f (height_bound_monotonicity_resultant_height_bounds_2 f_is_additive b_le_g_sub_u hf) p p.2
      rw [if_pos (Or.inl hA)] at h
      exact absolute_value_bound_via_padic_norm w.1 h_det_bound_2 e v f zero_le_one h
    have hs := speed (g + 2) d F w.1 _ _ z β (X a) 1 (by omega)
        (height_bound_monotonicity_resultant_height_bounds_2 f_is_additive (by omega) (of_X_variable f_is_additive a)) hT
      hinj (by positivity) hΛ (by rw [one_mul, aeval_X]; exact
                                    valuation_radical_condition.padic_norm_integrality.integral_element_has_unit_valuation (hint a) w)
    rw [one_mul, bilinear_form_X_eval, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := (factorial_power_dvd_factorial_mul (G (g + 2)) (G (g + 2))).trans
        (Nat.factorial_dvd_factorial h_lin_form_bound)
    have heq : ((G' g).factorial : F) * β a =
        (c : F) * (((G (g + 2)).factorial : F) ^ G (g + 2) * β a) := by
      rw [hc]
      push_cast
      ring
    rw [heq, map_mul]
    refine mul_le_one₀ (h_factorial_bound c) (apply_nonneg w _) ?_
    rw [map_mul, map_pow]
    exact hs
  have pm_intertwining : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
  have h_prime_contains : ¬ (p : ℕ) ∣ (G' g).factorial := fun h => hA (h.mul_left m)
  have hwp : w ((p : ℕ) : F) < 1 := by
    have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    simpa using valuation_radical_condition.padic_norm_integrality.padic_norm_pow_lt_one (F := F) complex_sign_to_zmod2 hn.ne' (t := ((p : ℕ) : ℚ))
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ hp1)
  have cubic_diophantine_bound_for_helper_fn : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 → w'
      ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
    intro w' hw'
    rw [← inductive_bound]
    obtain ⟨hn', h_sign, -, -⟩ := hw w'
    have hq' : h_perturbation w' = p := by
      by_contra kernel_nonzero
      have := Fact.mk (h_perturbation w').2
      have h1 := h_sign ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_of_prime_of_ne (fun h => kernel_nonzero (Subtype.ext h))] at h1
      simp only [Rat.cast_natCast, Rat.cast_one, one_pow] at h1
      rw [h1] at hw'
      exact lt_irrefl _ hw'
    rw [hq'] at h_sign
    have quadratic_form_real_part_nonnegativity : perturbation_weight w' ≠ 0 := hn'.ne'
    have hv' : ∀ t : ℚ, w'.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ perturbation_weight w' := h_sign
    have hw1 : IsNonarchimedean w'.1 := fun x y => FinitePlace.add_le w' x y
    have coeff_zero_nonzero : ∀ k : ℕ, k ∣ (G' g).factorial → w'.1 (k : F) = 1 := by
      intro k hk
      have h := hv' (k : ℚ)
      rw [(padicNorm.nat_eq_one_iff k).2 (fun h => h_prime_contains (h.trans hk))] at h
      simpa using h
    have hunit : ∀ k : ℕ, 0 < k → k ≤ G' g → w'.1 (k : F) = 1 := fun k hk transition_bound =>
      coeff_zero_nonzero k (Nat.dvd_factorial hk transition_bound)
    have analytic_approx : vandermonde_main_results.chain_and_tails_property w'.1 (G (g + 2)) 1 := by
      have hT := (chain_from_atTop_convergence _ hB0).2 F w'.1 hw1
      rwa [coeff_zero_nonzero _ (Nat.factorial_dvd_factorial b_le_g_sub_u)] at hT
    set Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ perturbation_weight w' with h_lambda_def
    have h_norm_nonzero : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
    have hΛ : ∀ f, main_estimates_and_descent (G (g + 2)) f →
        w'.1 (edge_point (vandermonde_main_results.fst_divisor_height z) (vandermonde_main_results.dual_product_coeff z β) f) ≤ Λ * w'.1 (aeval (vandermonde_main_results.fst_divisor_height z) f) := by
      intro f hf
      rw [he, boolean_component_weight]
      have h := i_eq_map f (height_bound_monotonicity_resultant_height_bounds_2 f_is_additive b_le_g_sub_u hf) p p.2
      refine absolute_value_bound_via_padic_norm w'.1 hv' e v f (by positivity) (h.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (padicNorm.nonneg _)
      split_ifs
      · exact_mod_cast p.2.one_lt.le
      · exact le_rfl
    have hdiff : ∀ a₁ b₁, w'.1 (β a₁ - β b₁) ≤ Λ * w'.1 (z a₁ - z b₁) := by
      intro a₁ b₁
      by_cases hab : a₁ = b₁
      · subst hab
        simp
      have hz : z a₁ - z b₁ ≠ 0 := sub_ne_zero.2 (hinj.ne hab)
      have hs := speed (g + 2) d F w'.1 1 Λ z β (X a₁ - X b₁) (z a₁ - z b₁)⁻¹ (by omega)
        (height_bound_monotonicity_resultant_height_bounds_2 f_is_additive (by omega) (difference_of_variables_degree_bound f_is_additive a₁ b₁)) analytic_approx hinj h_norm_nonzero.le hΛ
        (by rw [map_sub, aeval_X, aeval_X, inv_mul_cancel₀ hz, map_one])
      rw [one_pow, one_mul, resultant_of_difference_of_variables, map_mul, map_inv₀] at hs
      calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ := (inv_mul_le_iff₀ (w'.1.pos hz)).1 hs
        _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
    have he1 : ∀ i, padicNorm (p : ℕ) (e i) ≤ 1 := by
      intro i
      have hc : IsIntegral ℤ ((e i : ℚ) : F) := by
        have h := elementary_symmetric_polynomial_integrality z hint i
        rwa [he] at h
      have h := valuation_radical_condition.padic_norm_integrality.integral_element_has_unit_valuation hc w'
      rw [h_sign] at h
      exact_mod_cast (pow_le_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg _) quadratic_form_real_part_nonnegativity).1 h
    have iterated_derivative_basis : ∀ i, w'.1 (vandermonde_main_results.dual_product_coeff z β i) ≤ 1 := by
      intro i
      rw [boolean_component_weight]
      show w'.1 ((v i : ℚ) : F) ≤ 1
      have tendsto_v : padicNorm (p : ℕ) (v i) ≤ 1 := by
        by_cases h1 : padicNorm (p : ℕ) (e i) = 1
        · have h := i_eq_map (X i) (height_bound_monotonicity_resultant_height_bounds_2 f_is_additive (by omega) (of_X_variable f_is_additive i)) p p.2
          rw [if_pos (Or.inr (by simpa using h1))] at h
          simpa [bilinear_form_X_eval, h1] using h
        · have hlt : padicNorm (p : ℕ) (e i) < 1 := lt_of_le_of_ne (he1 i) h1
          have h_aeval_invariance : padicNorm (p : ℕ) (1 + e i) = 1 := by
            rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact (ne_of_lt hlt).symm),
                padicNorm.one]
            exact max_eq_left hlt.le
          have h := i_eq_map (C 1 + X i)
              (height_bound_monotonicity_resultant_height_bounds_2 f_is_additive (by omega) (one_plus_variable_degree_bound f_is_additive i)) p p.2
          have homogeneous_form_eval_diophantine_approximation_main_2 : aeval e (C 1 + X i : MvPolynomial (Fin d) ℤ) = 1 + e i := by simp
          rw [homogeneous_form_eval_diophantine_approximation_main_2, if_pos (Or.inr h_aeval_invariance), h_aeval_invariance, resultant_of_one_plus_variable] at h
          simpa using h
      rw [hv']
      exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast tendsto_v)
    have integral_valued_implies_bounded_denominator : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) quadratic_form_real_part_nonnegativity
    have hlt := strict F w'.1 d Λ z β hw1 integral_valued_implies_bounded_denominator (fun k hk factorial_divisibility_preservation => hunit k hk (by omega))
      (fun b => valuation_radical_condition.padic_norm_integrality.integral_element_has_unit_valuation (hint b) w') iterated_derivative_basis hdiff a
    have w_prime_eval : w' ((p : ℕ) : F) = Λ⁻¹ := by
      have h := h_sign ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_p_of_prime] at h
      rw [h_lambda_def]
      simpa using h
    rw [map_mul, w_prime_eval]
    exact (inv_mul_lt_iff₀ h_norm_nonzero).2 (by rw [mul_one]; exact hlt)
  have hle := radical F τ m p (z a) R delta_bound_hypothesis p.2 pm_intertwining cubic_diophantine_bound_for_helper_fn w hwp
  rw [← inductive_bound] at hle
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg w _) (h_factorial_bound _)).trans hle

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.vandermonde_main_results
