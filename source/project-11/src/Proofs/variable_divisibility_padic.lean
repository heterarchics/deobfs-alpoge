import Proofs.separation_variable_elimination
import Proofs.integral_unit_valuation
import Proofs.resultant_height_bounds_2

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.integral_implication_chain
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy MvPolynomial bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results

theorem single_as_variable {d : ℕ} (a : Fin d) :
    (∑ b, C ((Pi.single a (1 : ℤ) : Fin d → ℤ) b) * X b : MvPolynomial (Fin d) ℤ) = X a := by
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, map_one, one_mul]

theorem variable_divisibility {B d : ℕ} {Φ : Type} {ξ : Φ → MvPolynomial (Fin d) ℤ} (h : variable_covering_condition B 1 ξ)
    (a : Fin d) :
    bounded_evaluation_condition_variable_elimination_step_group B ξ (X a) := by
  have hd := h.2 (Pi.single a 1) fun b => by
    rcases eq_or_ne b a with rfl | hb
    · simp
    · simp [Pi.single_eq_of_ne hb]
  rwa [single_as_variable] at hd

theorem difference_divisibility_variable_divisibility_padic {B d : ℕ} {Φ : Type} {ξ : Φ → MvPolynomial (Fin d) ℤ}
    (h : variable_covering_condition B 1 ξ)
    {a b : Fin d} (hab : a ≠ b) : bounded_evaluation_condition_variable_elimination_step_group B ξ (X a - X b) := by
  have hd := h.2 (Pi.single a 1 - Pi.single b 1) fun c => by
    simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hab
    · norm_num
    · norm_num
    · norm_num
  simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, single_as_variable] at hd
  exact hd

theorem padic_norm_times_p_bound {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (h : padicNorm p x < 1) :
    padicNorm p x * p ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx] at h ⊢
  have boolean_component_weight : -padicValRat p x < 0 := (zpow_lt_one_iff_right₀ hp1).1 h
  calc (p : ℚ) ^ (-padicValRat p x) * p = (p : ℚ) ^ (-padicValRat p x + 1) :=
        (zpow_add_one₀ (by positivity) _).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le (by omega)

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.integral_implication_chain

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy _root_.NumberField MvPolynomial bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results
  minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.integral_implication_chain

theorem integral_implication : integral_implication_chain := by
  intro card_fin_option_le_nq radical chain_from_atTop_convergence strict B d m F Φ _ _ τ z R e v a ξ d_le_b hDL hinj hint delta_bound_hypothesis he boolean_component_weight i_eq_map
  generalize hβ : (fun b => Polynomial.aeval (z b) R) = β at boolean_component_weight
  have inductive_bound : β a = Polynomial.aeval (z a) R := by rw [← hβ]
  rw [← inductive_bound]
  have hB0 : 0 < B := lt_of_lt_of_le a.pos d_le_b
  have h_lin_form_bound : B ≤ B * B := Nat.le_mul_self B
  obtain ⟨h_perturbation, perturbation_weight, hw, -⟩ := card_fin_option_le_nq F
  apply valuation_radical_condition.padic_norm_integrality.unit_valuation_implies_integral
  intro w
  obtain ⟨hn, complex_sign_to_zmod2, -, -⟩ := hw w
  obtain ⟨p, h_submodule_pow_le⟩ : ∃ p, h_perturbation w = p := ⟨_, rfl⟩
  rw [h_submodule_pow_le] at complex_sign_to_zmod2
  have := Fact.mk p.2
  have h_factorial_bound : ∀ k : ℕ, w (k : F) ≤ 1 := fun k =>
    by simpa using valuation_radical_condition.padic_norm_integrality.padic_norm_pow_le_one (F := F) complex_sign_to_zmod2
         (padicNorm.of_nat (p := (p : ℕ)) k)
  by_cases hA : (p : ℕ) ∣ m * (B * B).factorial
  ·
    have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT := (chain_from_atTop_convergence B hB0).2 F w.1 hw1
    have h_det_bound_2 : ∀ t : ℚ, w.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ perturbation_weight w := complex_sign_to_zmod2
    have hΛ : ∀ i, w.1 (edge_point (fst_divisor_height z) (dual_product_coeff z β) (ξ i)) ≤
        ((1 : ℚ) : ℝ) ^ perturbation_weight w * w.1 (aeval (fst_divisor_height z) (ξ i)) := by
      intro i
      rw [he, boolean_component_weight]
      have h := i_eq_map i p p.2
      rw [if_pos (Or.inl hA)] at h
      exact minimal_poly_height_bounds.vandermonde_main_results.resultant_height_bounds.absolute_value_bound_via_padic_norm w.1 h_det_bound_2 e v (ξ i) zero_le_one h
    have hs := integral_implication_chain.variable_divisibility hDL a F w.1 _ _ z β 1 hT hinj (by positivity) hΛ
      (by rw [one_mul, aeval_X]; exact valuation_radical_condition.padic_norm_integrality.integral_element_has_unit_valuation (hint a) w)
    rw [one_mul, minimal_poly_height_bounds.vandermonde_main_results.resultant_height_bounds.bilinear_form_X_eval, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := minimal_poly_height_bounds.vandermonde_main_results.resultant_height_bounds.factorial_power_dvd_factorial_mul B B
    have heq : ((B * B).factorial : F) * β a = (c : F) * ((B.factorial : F) ^ B * β a) := by
      rw [hc]
      push_cast
      ring
    rw [heq, map_mul]
    refine mul_le_one₀ (h_factorial_bound c) (apply_nonneg w _) ?_
    rw [map_mul, map_pow]
    exact hs
  have pm_intertwining : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
  have h_prime_contains : ¬ (p : ℕ) ∣ (B * B).factorial := fun h => hA (h.mul_left m)
  have hwp : w ((p : ℕ) : F) < 1 := by
    have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    simpa using valuation_radical_condition.padic_norm_integrality.padic_norm_pow_lt_one (F := F) complex_sign_to_zmod2 hn.ne' (t := ((p : ℕ) : ℚ))
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ hp1)
  have cubic_diophantine_bound_for_helper_fn : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 →
      w' ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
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
    have coeff_zero_nonzero : ∀ k : ℕ, k ∣ (B * B).factorial → w'.1 (k : F) = 1 := by
      intro k hk
      have h := hv' (k : ℚ)
      rw [(padicNorm.nat_eq_one_iff k).2 (fun h => h_prime_contains (h.trans hk))] at h
      simpa using h
    have hunit : ∀ k : ℕ, 0 < k → k ≤ B * B → w'.1 (k : F) = 1 := fun k hk transition_bound =>
      coeff_zero_nonzero k (Nat.dvd_factorial hk transition_bound)
    have analytic_approx : chain_and_tails_property w'.1 B 1 := by
      have hT := (chain_from_atTop_convergence B hB0).2 F w'.1 hw1
      rwa [coeff_zero_nonzero _ (Nat.factorial_dvd_factorial h_lin_form_bound)] at hT
    set Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ perturbation_weight w' with h_lambda_def
    have h_norm_nonzero : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
    have hΛ : ∀ i, w'.1 (edge_point (fst_divisor_height z) (dual_product_coeff z β) (ξ i)) ≤
        Λ * w'.1 (aeval (fst_divisor_height z) (ξ i)) := by
      intro i
      rw [he, boolean_component_weight]
      have h := i_eq_map i p p.2
      refine minimal_poly_height_bounds.vandermonde_main_results.resultant_height_bounds.absolute_value_bound_via_padic_norm w'.1 hv' e v (ξ i)
          (by positivity) (h.trans ?_)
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
      have hs := integral_implication_chain.difference_divisibility_variable_divisibility_padic hDL hab F w'.1 1 Λ z β (z a₁ - z b₁)⁻¹ analytic_approx hinj
          h_norm_nonzero.le hΛ
        (by rw [map_sub, aeval_X, aeval_X, inv_mul_cancel₀ hz, map_one])
      rw [one_pow, one_mul, minimal_poly_height_bounds.vandermonde_main_results.resultant_height_bounds.resultant_of_difference_of_variables, map_mul, map_inv₀] at hs
      calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ := (inv_mul_le_iff₀ (w'.1.pos hz)).1 hs
        _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
    have he1 : ∀ i, padicNorm (p : ℕ) (e i) ≤ 1 := by
      intro i
      have hc : IsIntegral ℤ ((e i : ℚ) : F) := by
        have h := minimal_poly_height_bounds.vandermonde_main_results.resultant_height_bounds.elementary_symmetric_polynomial_integrality z hint i
        rwa [he] at h
      have h := valuation_radical_condition.padic_norm_integrality.integral_element_has_unit_valuation hc w'
      rw [h_sign] at h
      exact_mod_cast (pow_le_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg _) quadratic_form_real_part_nonnegativity).1 h
    have iterated_derivative_basis : ∀ i, w'.1 (dual_product_coeff z β i) ≤ 1 := by
      intro i
      rw [boolean_component_weight]
      show w'.1 ((v i : ℚ) : F) ≤ 1
      have tendsto_v : padicNorm (p : ℕ) (v i) ≤ 1 := by
        obtain ⟨j, hj⟩ := hDL.1 i
        have h := i_eq_map j p p.2
        rw [hj, minimal_poly_height_bounds.vandermonde_main_results.resultant_height_bounds.bilinear_form_X_eval, aeval_X] at h
        by_cases h1 : padicNorm (p : ℕ) (e i) = 1
        · rw [if_pos (Or.inr h1), h1] at h
          simpa using h
        · rw [if_neg (fun h2 => h2.elim hA h1)] at h
          exact h.trans (integral_implication_chain.padic_norm_times_p_bound (lt_of_le_of_ne (he1 i) h1))
      rw [hv']
      exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast tendsto_v)
    have integral_valued_implies_bounded_denominator : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) quadratic_form_real_part_nonnegativity
    have hlt := strict F w'.1 d Λ z β hw1 integral_valued_implies_bounded_denominator
        (fun k hk factorial_divisibility_preservation => hunit k hk ((factorial_divisibility_preservation.trans d_le_b).trans h_lin_form_bound))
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

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
